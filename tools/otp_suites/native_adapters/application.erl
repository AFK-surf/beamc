%% Standalone closed-world adapter for beamc executables (never loaded on stock OTP).
%% beamc_ct_inventory omits OTP's kernel application_controller boot tree; suites whose
%% init_per_suite starts sasl (as an optional logger prereq for os_mon, e.g. file_SUITE
%% which only matches ok | {error, {already_started, sasl}}) proceed cleanly while
%% crypto uses its linked BEAM and pinned application defaults. Runtime env mutations
%% via set_env/3,4 and unset_env/2,3 are persisted in persistent_term so OTP services
%% such as global can configure and query kernel parameters honestly.
%%
%% Applications whose resource spec was registered with load({application, App, Props})
%% (e.g. by a generated closed-world entry that embeds the `.app` terms it was built with)
%% are started like OTP does: `applications` first (`optional_applications` only when
%% they are known), `env` defaults applied at load, then `Mod:start(normal, Args)` run
%% from a dedicated master process that traps exits; stop/1 shuts the tree down through
%% that master. A small registered controller process (`beamc_app_ctl`, spawned on
%% demand, no gen_* dependency) serialises every state change, so concurrent starts of
%% one application run its callback once. Starting never loads code. kernel, stdlib and
%% sasl are always running. Any other application without a registered spec reports
%% {error, {closed_world, App}}.
-module(application).
-export([start/1, start/2, stop/1, load/1, load/2, unload/1,
         ensure_started/1, ensure_started/2,
         ensure_all_started/1, ensure_all_started/2, ensure_all_started/3,
         get_env/1, get_env/2, get_env/3, get_all_env/0, get_all_env/1,
         set_env/1, set_env/2, set_env/3, set_env/4, unset_env/2, unset_env/3,
         get_key/1, get_key/2, get_all_key/0, get_all_key/1,
         get_application/0, get_application/1,
         which_applications/0, which_applications/1, loaded_applications/0]).

-define(SPEC(App), {beamc_app_spec, App}).
-define(SPECS, beamc_app_specs).
-define(STARTED, beamc_app_started).
-define(MASTER(Pid), {beamc_app_master, Pid}).
-define(ALWAYS_STARTED, [kernel, stdlib, sasl]).
-define(CTL, beamc_app_ctl).
-define(STOP_TIMEOUT, 5000).

%% ---------------------------------------------------------------- controller

%% Serialises loads, start claims, start results, stops and master deaths. Readers use
%% the persistent_term copies directly; only the controller writes them.
ctl() ->
    case whereis(?CTL) of
        undefined ->
            Self = self(),
            Ref = make_ref(),
            spawn(fun() ->
                          Ok = try register(?CTL, self())
                               catch error:badarg -> false
                               end,
                          Self ! {Ref, ctl_ready},
                          case Ok of
                              true -> ctl_loop(#{});
                              false -> ok
                          end
                  end),
            receive {Ref, ctl_ready} -> ok end,
            case whereis(?CTL) of
                undefined -> ctl();
                Pid -> Pid
            end;
        Pid -> Pid
    end.

call(Req) ->
    Ctl = ctl(),
    MRef = erlang:monitor(process, Ctl),
    Ctl ! {beamc_app_call, self(), MRef, Req},
    receive
        {MRef, Reply} ->
            erlang:demonitor(MRef, [flush]),
            Reply;
        {'DOWN', MRef, process, _, Reason} ->
            {error, {application_controller_down, Reason}}
    end.

%% Starting: #{App => {Starter, StarterMRef, [{From, Ref}]}}: the caller running the
%% start callback (monitored) and the callers waiting for its result.
ctl_loop(Starting) ->
    receive
        {beamc_app_call, From, Ref, Req} ->
            ctl_loop(ctl_handle(Req, From, Ref, Starting));
        {'DOWN', MRef, process, Pid, Reason} ->
            case [A || {A, {P, M, _}} <- maps:to_list(Starting), P =:= Pid, M =:= MRef] of
                [App] ->
                    %% The starter died before reporting: fail its waiters, free the claim.
                    {_, _, Waiters} = maps:get(App, Starting),
                    Err = {error, {starter_died, Reason}},
                    [W ! {WRef, Err} || {W, WRef} <- Waiters],
                    ctl_loop(maps:remove(App, Starting));
                [] ->
                    master_gone(Pid),
                    ctl_loop(Starting)
            end;
        _ ->
            ctl_loop(Starting)
    end.

ctl_handle({load, App, Props}, From, Ref, Starting) ->
    Reply = case spec(App) of
                undefined ->
                    persistent_term:put(?SPEC(App), Props),
                    persistent_term:put(?SPECS, [App | persistent_term:get(?SPECS, [])]),
                    apply_env_defaults(App, proplists:get_value(env, Props, [])),
                    ok;
                _ -> {error, {already_loaded, App}}
            end,
    From ! {Ref, Reply},
    Starting;
ctl_handle({claim, App}, From, Ref, Starting) ->
    case is_started(App) of
        true -> From ! {Ref, started}, Starting;
        false ->
            case maps:find(App, Starting) of
                {ok, {Starter, SMRef, Waiters}} ->
                    Starting#{App := {Starter, SMRef, [{From, Ref} | Waiters]}};
                error ->
                    From ! {Ref, go},
                    Starting#{App => {From, erlang:monitor(process, From), []}}
            end
    end;
ctl_handle({done, App, Result, Master}, From, Ref, Starting) ->
    case Result of
        ok ->
            case is_pid(Master) of
                true -> erlang:monitor(process, Master);
                false -> ok
            end,
            persistent_term:put(?STARTED, started() ++ [{App, Master}]);
        _ -> ok
    end,
    Reply = case Result of ok -> started; _ -> Result end,
    Waiters = case maps:find(App, Starting) of
                  {ok, {_Starter, SMRef, Ws}} -> erlang:demonitor(SMRef, [flush]), Ws;
                  error -> []
              end,
    [W ! {WRef, Reply} || {W, WRef} <- Waiters],
    From ! {Ref, ok},
    maps:remove(App, Starting);
ctl_handle({stop, App}, From, Ref, Starting) ->
    Reply = case lists:keyfind(App, 1, started()) of
                false ->
                    case lists:member(App, ?ALWAYS_STARTED) orelse spec(App) =:= undefined of
                        true -> ok;  % unregistered apps keep the old stop/1 contract
                        false -> {error, {not_started, App}}
                    end;
                {App, Master} ->
                    stop_master(Master),
                    persistent_term:put(?STARTED, lists:keydelete(App, 1, started())),
                    ok
            end,
    From ! {Ref, Reply},
    Starting.

stop_master(Master) when is_pid(Master) ->
    MRef = erlang:monitor(process, Master),
    Master ! {beamc_app_stop, self(), MRef},
    receive
        {MRef, stopped} -> erlang:demonitor(MRef, [flush]);
        {'DOWN', MRef, process, Master, _} -> ok
    after ?STOP_TIMEOUT + 2000 ->
        exit(Master, kill),
        erlang:demonitor(MRef, [flush])
    end,
    persistent_term:erase(?MASTER(Master)),
    ok;
stop_master(_) -> ok.

master_gone(Master) ->
    persistent_term:erase(?MASTER(Master)),
    persistent_term:put(?STARTED, [E || {_, M} = E <- started(), M =/= Master]).

%% ---------------------------------------------------------------- loading

load(App) -> load(App, []).

load({application, App, Props}, _Distributed) when is_atom(App), is_list(Props) ->
    call({load, App, Props});
load(crypto, _Distributed) ->
    case code:is_loaded(crypto) of
        false -> {error, {closed_world, crypto}};
        _ -> {error, {already_loaded, crypto}}
    end;
load(App, _Distributed) when is_atom(App) ->
    case spec(App) of
        undefined -> {error, {closed_world, App}};
        _ -> {error, {already_loaded, App}}
    end.

unload(_App) -> ok.

spec(App) -> persistent_term:get(?SPEC(App), undefined).

%% ---------------------------------------------------------------- starting

start(App) -> start(App, temporary).

start(sasl, _Type) -> {error, {already_started, sasl}};
start(App, Type) when is_atom(App) ->
    case is_started(App) of
        true -> {error, {already_started, App}};
        false ->
            case spec(App) of
                undefined -> start_unregistered(App);
                Props ->
                    Optional = proplists:get_value(optional_applications, Props, []),
                    Missing = [A || A <- proplists:get_value(applications, Props, []),
                                    not is_started(A),
                                    not (lists:member(A, Optional) andalso spec(A) =:= undefined)],
                    case Missing of
                        [] -> claim_and_start(App, Props, Type);
                        [A | _] -> {error, {not_started, A}}
                    end
            end
    end.

start_unregistered(crypto) ->
    case code:is_loaded(crypto) of
        false -> {error, {closed_world, crypto}};
        _ -> ok
    end;
start_unregistered(App) -> {error, {closed_world, App}}.

%% The controller hands the start to exactly one caller; concurrent callers wait for its
%% result. The callback itself runs outside the controller, so a start callback may call
%% back into this module (e.g. start its own dependencies) without deadlocking.
claim_and_start(App, Props, Type) ->
    case call({claim, App}) of
        started -> {error, {already_started, App}};
        go ->
            {Result, Master} = start_registered(App, Props, Type),
            ok = call({done, App, Result, Master}),
            Result;
        {error, _} = Err -> Err
    end.

start_registered(App, Props, _Type) ->
    case proplists:get_value(mod, Props) of
        undefined -> {ok, undefined};
        {Mod, Args} ->
            Parent = self(),
            Ref = make_ref(),
            Master = spawn(fun() -> master(Parent, Ref, App, Mod, Args) end),
            MRef = erlang:monitor(process, Master),
            receive
                {Ref, ok} ->
                    erlang:demonitor(MRef, [flush]),
                    {ok, Master};
                {Ref, {error, Reason}} ->
                    erlang:demonitor(MRef, [flush]),
                    {{error, {Reason, {Mod, start, [normal, Args]}}}, undefined};
                {'DOWN', MRef, process, Master, Reason} ->
                    {{error, {Reason, {Mod, start, [normal, Args]}}}, undefined}
            end
    end.

%% Plays application_master: owns the top supervisor link so a crashing application
%% never takes the caller down, keeps the started tree alive, and shuts it down on stop.
master(Parent, Ref, App, Mod, Args) ->
    process_flag(trap_exit, true),
    persistent_term:put(?MASTER(self()), App),
    PRef = erlang:monitor(process, Parent),
    Result = try Mod:start(normal, Args) of
                 {ok, Pid} when is_pid(Pid) -> {ok, Pid};
                 {ok, Pid, _State} when is_pid(Pid) -> {ok, Pid};
                 {error, Reason} -> {error, Reason};
                 Other -> {error, {bad_return, Other}}
             catch
                 Class:Reason:Stack -> {error, {Class, Reason, Stack}}
             end,
    %% A starter that died while Mod:start ran will never record this application:
    %% tear the tree down instead of leaving an orphan master.
    StarterDead = receive {'DOWN', PRef, process, Parent, _} -> true after 0 -> false end,
    erlang:demonitor(PRef, [flush]),
    case Result of
        {ok, Top} when StarterDead ->
            exit(Top, shutdown),
            receive {'EXIT', Top, _} -> ok after ?STOP_TIMEOUT -> exit(Top, kill) end,
            persistent_term:erase(?MASTER(self()));
        {ok, Top} ->
            Parent ! {Ref, ok},
            master_loop(Top);
        {error, _} = Err ->
            persistent_term:erase(?MASTER(self())),
            Parent ! {Ref, Err}
    end.

%% Only the top supervisor's death ends the application (the master then exits and the
%% controller's monitor drops it); EXITs from other processes the start callback happened
%% to link are absorbed.
master_loop(Top) ->
    receive
        {'EXIT', Top, _Reason} -> ok;
        {beamc_app_stop, From, Ref} ->
            exit(Top, shutdown),
            receive
                {'EXIT', Top, _} -> ok
            after ?STOP_TIMEOUT ->
                exit(Top, kill),
                receive {'EXIT', Top, _} -> ok after 1000 -> ok end
            end,
            From ! {Ref, stopped};
        _ -> master_loop(Top)
    end.

started() -> persistent_term:get(?STARTED, []).

is_started(App) ->
    lists:member(App, ?ALWAYS_STARTED) orelse lists:keymember(App, 1, started()).

apply_env_defaults(App, Env) ->
    lists:foreach(
      fun({Key, Val}) ->
              case persistent_term:get({beamc_app_env, App, Key}, '$beamc_env_missing') of
                  '$beamc_env_missing' -> set_env(App, Key, Val);
                  _ -> ok
              end;
         (_) -> ok
      end, Env).

stop(App) -> call({stop, App}).

ensure_started(App) -> ensure_started(App, temporary).
ensure_started(sasl, _Type) -> ok;
ensure_started(App, Type) ->
    case start(App, Type) of
        ok -> ok;
        {error, {already_started, App}} -> ok;
        Err -> Err
    end.

ensure_all_started(App) -> ensure_all_started(App, temporary).
ensure_all_started(App, Type) -> ensure_all_started(App, Type, serial).

ensure_all_started(sasl, _Type, _Mode) -> {ok, []};
ensure_all_started(Apps, Type, _Mode) when is_list(Apps) ->
    ensure_all_list(Apps, Type, []);
ensure_all_started(App, Type, _Mode) when is_atom(App) ->
    ensure_all_list([App], Type, []).

ensure_all_list([], _Type, Acc) -> {ok, lists:reverse(Acc)};
ensure_all_list([App | Rest], Type, Acc) ->
    case ensure_one(App, Type, [], Acc) of
        {ok, Acc1} -> ensure_all_list(Rest, Type, Acc1);
        {error, _} = Err -> Err
    end.

%% Depth-first over `applications`; Visiting guards cycles.
ensure_one(App, Type, Visiting, Acc) ->
    case is_started(App) of
        true -> {ok, Acc};
        false ->
            case lists:member(App, Visiting) of
                true -> {error, {App, {circular_dependencies, Visiting}}};
                false ->
                    Deps = case spec(App) of
                               undefined -> [];
                               Props -> proplists:get_value(applications, Props, [])
                           end,
                    case ensure_deps(Deps, optional(App), Type, [App | Visiting], Acc) of
                        {ok, Acc1} ->
                            case start(App, Type) of
                                ok -> {ok, [App | Acc1]};
                                {error, {already_started, App}} -> {ok, Acc1};
                                {error, Reason} -> {error, {App, Reason}}
                            end;
                        Err -> Err
                    end
            end
    end.

ensure_deps([], _Optional, _Type, _Visiting, Acc) -> {ok, Acc};
ensure_deps([Dep | Rest], Optional, Type, Visiting, Acc) ->
    Skip = lists:member(Dep, Optional) andalso spec(Dep) =:= undefined
        andalso not is_started(Dep),
    case Skip of
        true -> ensure_deps(Rest, Optional, Type, Visiting, Acc);
        false ->
            case ensure_one(Dep, Type, Visiting, Acc) of
                {ok, Acc1} -> ensure_deps(Rest, Optional, Type, Visiting, Acc1);
                Err -> Err
            end
    end.

optional(App) ->
    case spec(App) of
        undefined -> [];
        Props -> proplists:get_value(optional_applications, Props, [])
    end.

%% ---------------------------------------------------------------- environment

%% Env of the caller's application (gproc_sup:init/1 reads its config this way).
get_env(Key) ->
    case get_application() of
        {ok, App} -> get_env(App, Key);
        undefined -> undefined
    end.

get_env(App, Key) ->
    case persistent_term:get({beamc_app_env, App, Key}, '$beamc_env_missing') of
        '$beamc_env_missing' -> default_env(App, Key);
        '$beamc_env_unset' -> undefined;
        Val -> {ok, Val}
    end.

get_env(App, Key, Default) ->
    case get_env(App, Key) of
        {ok, Val} -> Val;
        undefined -> Default
    end.

get_all_env() ->
    case get_application() of
        {ok, App} -> get_all_env(App);
        undefined -> []
    end.

get_all_env(App) ->
    Defaults = maps:from_list(default_all_env(App)),
    Keys = persistent_term:get({beamc_app_env_keys, App}, []),
    Merged = lists:foldl(fun(Key, Acc) ->
        case persistent_term:get({beamc_app_env, App, Key}, '$beamc_env_missing') of
            '$beamc_env_missing' -> Acc;
            '$beamc_env_unset' -> maps:remove(Key, Acc);
            Val -> Acc#{Key => Val}
        end
    end, Defaults, Keys),
    maps:to_list(Merged).

set_env(Config) -> set_env(Config, []).

set_env(Config, Opts) when is_list(Config) ->
    lists:foreach(fun({App, Env}) ->
                          [set_env(App, K, V, Opts) || {K, V} <- Env]
                  end, Config),
    ok.

set_env(App, Key, Val) ->
    set_env(App, Key, Val, []).

set_env(App, Key, Val, _Opts) ->
    persistent_term:put({beamc_app_env, App, Key}, Val),
    Keys = persistent_term:get({beamc_app_env_keys, App}, []),
    case lists:member(Key, Keys) of
        true -> ok;
        false -> persistent_term:put({beamc_app_env_keys, App}, [Key | Keys])
    end,
    ok.

unset_env(App, Key) ->
    unset_env(App, Key, []).

unset_env(App, Key, _Opts) ->
    persistent_term:put({beamc_app_env, App, Key}, '$beamc_env_unset'),
    Keys = persistent_term:get({beamc_app_env_keys, App}, []),
    case lists:member(Key, Keys) of
        true -> ok;
        false -> persistent_term:put({beamc_app_env_keys, App}, [Key | Keys])
    end,
    ok.

%% ---------------------------------------------------------------- keys / introspection

get_key(Key) ->
    case get_application() of
        {ok, App} -> get_key(App, Key);
        undefined -> undefined
    end.

get_key(App, Key) ->
    case spec(App) of
        undefined -> undefined;
        Props ->
            case lists:keyfind(Key, 1, Props) of
                {Key, Val} -> {ok, Val};
                false -> key_default(Key)
            end
    end.

%% OTP's defaults for the standard resource keys; any other key is undefined.
key_default(description) -> {ok, ""};
key_default(id) -> {ok, ""};
key_default(vsn) -> {ok, ""};
key_default(modules) -> {ok, []};
key_default(maxP) -> {ok, infinity};
key_default(maxT) -> {ok, infinity};
key_default(registered) -> {ok, []};
key_default(included_applications) -> {ok, []};
key_default(optional_applications) -> {ok, []};
key_default(applications) -> {ok, []};
key_default(env) -> {ok, []};
key_default(mod) -> {ok, []};
key_default(start_phases) -> {ok, undefined};
key_default(_) -> undefined.

get_all_key() ->
    case get_application() of
        {ok, App} -> get_all_key(App);
        undefined -> []
    end.

get_all_key(App) ->
    case spec(App) of
        undefined -> undefined;
        Props -> {ok, Props}
    end.

%% The caller's application, found the way OTP does it: the master process of the
%% application tree it runs under (we use the spawning ancestry, not group leaders).
get_application() ->
    Ancestors = case get('$ancestors') of
                    L when is_list(L) -> L;
                    _ -> []
                end,
    find_master([self() | Ancestors]).

find_master([]) -> undefined;
find_master([P | Rest]) when is_pid(P) ->
    case persistent_term:get(?MASTER(P), undefined) of
        undefined -> find_master(Rest);
        App -> {ok, App}
    end;
find_master([Name | Rest]) when is_atom(Name) ->
    case whereis(Name) of
        undefined -> find_master(Rest);
        P -> find_master([P | Rest])
    end;
find_master([_ | Rest]) -> find_master(Rest).

get_application(Pid) when is_pid(Pid) ->
    case Pid =:= self() of
        true -> get_application();
        false ->
            case persistent_term:get(?MASTER(Pid), undefined) of
                undefined -> undefined;
                App -> {ok, App}
            end
    end;
get_application(Module) when is_atom(Module) ->
    Hit = [App || App <- persistent_term:get(?SPECS, []),
                  lists:member(Module, proplists:get_value(modules, spec(App), []))],
    case Hit of
        [App | _] -> {ok, App};
        [] -> undefined
    end.

which_applications() ->
    [{App, desc(App), vsn(App)} || App <- [kernel, stdlib] ++ [A || {A, _} <- started()]].

which_applications(_Timeout) -> which_applications().

loaded_applications() ->
    Registered = persistent_term:get(?SPECS, []),
    [{App, desc(App), vsn(App)} || App <- lists:usort([kernel, stdlib] ++ Registered)].

desc(App) ->
    case spec(App) of
        undefined -> atom_to_list(App);
        Props -> proplists:get_value(description, Props, "")
    end.

vsn(App) ->
    case spec(App) of
        undefined -> "";
        Props -> proplists:get_value(vsn, Props, "")
    end.

default_env(crypto, fips_mode) -> {ok, false};
default_env(crypto, rand_cache_size) -> {ok, 896};
default_env(_App, _Key) -> undefined.

default_all_env(crypto) -> [{fips_mode, false}, {rand_cache_size, 896}];
default_all_env(_App) -> [].
