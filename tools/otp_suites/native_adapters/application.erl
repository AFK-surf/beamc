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
%% are started like OTP does: `applications` and `included_applications` first, `env`
%% defaults applied, then `Mod:start(normal, Args)` run from a dedicated master process
%% that traps exits. Starting is idempotent and never loads code. kernel and stdlib are
%% always running (beamrt boots them). Any other application without a registered spec
%% reports {error, {closed_world, App}}.
-module(application).
-export([start/1, start/2, stop/1, load/1, load/2, unload/1,
         ensure_started/1, ensure_started/2,
         ensure_all_started/1, ensure_all_started/2, ensure_all_started/3,
         get_env/2, get_env/3, get_all_env/0, get_all_env/1,
         set_env/1, set_env/2, set_env/3, set_env/4, unset_env/2, unset_env/3,
         get_key/1, get_key/2, get_all_key/0, get_all_key/1,
         get_application/0, get_application/1,
         which_applications/0, which_applications/1, loaded_applications/0]).

-define(SPEC(App), {beamc_app_spec, App}).
-define(SPECS, beamc_app_specs).
-define(STARTED, beamc_app_started).
-define(BOOT_APPS, [kernel, stdlib]).

%% ---------------------------------------------------------------- loading

load(App) -> load(App, []).

load({application, App, Props}, _Distributed) when is_atom(App), is_list(Props) ->
    case persistent_term:get(?SPEC(App), undefined) of
        undefined ->
            persistent_term:put(?SPEC(App), Props),
            persistent_term:put(?SPECS, [App | persistent_term:get(?SPECS, [])]),
            apply_env_defaults(App, proplists:get_value(env, Props, [])),
            ok;
        _ ->
            {error, {already_loaded, App}}
    end;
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
                        [] -> start_registered(App, Props, Type);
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

start_registered(App, Props, _Type) ->
    case proplists:get_value(mod, Props) of
        undefined ->
            mark_started(App, undefined),
            ok;
        {Mod, Args} ->
            Parent = self(),
            Ref = make_ref(),
            Master = spawn(fun() -> master(Parent, Ref, App, Mod, Args) end),
            MRef = erlang:monitor(process, Master),
            receive
                {Ref, ok} ->
                    erlang:demonitor(MRef, [flush]),
                    mark_started(App, Master),
                    ok;
                {Ref, {error, Reason}} ->
                    erlang:demonitor(MRef, [flush]),
                    {error, {Reason, {Mod, start, [normal, Args]}}};
                {'DOWN', MRef, process, Master, Reason} ->
                    {error, {Reason, {Mod, start, [normal, Args]}}}
            end
    end.

%% Plays application_master: owns the top supervisor link so a crashing application
%% never takes the caller down, and keeps the started tree alive.
master(Parent, Ref, App, Mod, Args) ->
    process_flag(trap_exit, true),
    persistent_term:put({beamc_app_master, self()}, App),
    Result = try Mod:start(normal, Args) of
                 {ok, Pid} when is_pid(Pid) -> {ok, Pid};
                 {ok, Pid, _State} when is_pid(Pid) -> {ok, Pid};
                 {error, Reason} -> {error, Reason};
                 Other -> {error, {bad_return, Other}}
             catch
                 Class:Reason:Stack -> {error, {Class, Reason, Stack}}
             end,
    case Result of
        {ok, Top} ->
            Parent ! {Ref, ok},
            master_loop(App, Top);
        {error, _} = Err ->
            Parent ! {Ref, Err}
    end.

%% Only the top supervisor's death ends the application; EXITs from other processes the
%% start callback happened to link (helpers, tasks) are absorbed, so the master never
%% exits and takes the supervision tree down with it.
master_loop(App, Top) ->
    receive
        {'EXIT', Top, _Reason} ->
            persistent_term:put(?STARTED, lists:keydelete(App, 1, started())),
            master_idle();
        _ -> master_loop(App, Top)
    end.

master_idle() ->
    receive _ -> master_idle() end.

started() -> persistent_term:get(?STARTED, []).

is_started(App) ->
    lists:member(App, ?BOOT_APPS) orelse lists:keymember(App, 1, started()).

mark_started(App, Master) ->
    persistent_term:put(?STARTED, started() ++ [{App, Master}]).

apply_env_defaults(App, Env) ->
    lists:foreach(
      fun({Key, Val}) ->
              case persistent_term:get({beamc_app_env, App, Key}, '$beamc_env_missing') of
                  '$beamc_env_missing' -> set_env(App, Key, Val);
                  _ -> ok
              end;
         (_) -> ok
      end, Env).

stop(App) ->
    persistent_term:put(?STARTED, lists:keydelete(App, 1, started())),
    ok.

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

%% Depth-first over `applications` + `included_applications`; Visiting guards cycles.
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
                false -> {ok, key_default(Key)}
            end
    end.

key_default(description) -> "";
key_default(vsn) -> "";
key_default(id) -> [];
key_default(env) -> [];
key_default(mod) -> [];
key_default(start_phases) -> undefined;
key_default(_) -> [].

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
    case persistent_term:get({beamc_app_master, P}, undefined) of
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
            case persistent_term:get({beamc_app_master, Pid}, undefined) of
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
    [{App, desc(App), vsn(App)} || App <- ?BOOT_APPS ++ [A || {A, _} <- started()]].

which_applications(_Timeout) -> which_applications().

loaded_applications() ->
    Registered = persistent_term:get(?SPECS, []),
    [{App, desc(App), vsn(App)} || App <- lists:usort(?BOOT_APPS ++ Registered)].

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
