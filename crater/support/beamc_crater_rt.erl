%% Shared runtime for the generated `beamc_crater_entry` closed-world test entry.
%% Runs the same deterministic test list on stock OTP and in a beamc executable and
%% prints exactly one `CRATER_RESULT {json}` line followed by `CRATER_DONE`.
%% Also hosts `index/1`, used on the host to discover test modules from .beam exports.
-module(beamc_crater_rt).
-export([run/1, index/1]).

run(#{kind := Kind} = Cfg) ->
    register(beamc_crater_main, self()),
    %% Same resource specs on both engines: stock OTP already knows them from the code
    %% path (already_loaded is fine); a beamc executable has the applications' modules
    %% but no code path to find the resource files on, so the application controller is
    %% given them here.
    kernel_services(),
    [application:load(Spec) || Spec <- maps:get(app_specs, Cfg, [])],
    Apps = maps:get(apps, Cfg, []),
    Started = [{App, start_app(App)} || App <- Apps],
    Result = try run_kind(Kind, Cfg)
             catch C:R:S -> #{crash => fmt({C, R, lists:sublist(S, 6)})}
             end,
    emit(Result#{kind => Kind, apps => [{A, ok_or(S)} || {A, S} <- Started]}),
    erlang:halt(0).

%% Start the kernel services that ordinary library code reaches through registered names
%% when they are not running (as tools/otp_suites/beamc_ct_runner.erl does). On stock OTP,
%% and in a beamc executable, which boots OTP, they already run: no-op.
kernel_services() ->
    case persistent_term:get(kernel_os_cmd_shell, undefined) of
        undefined -> quiet(fun() -> os:internal_init_cmd_shell() end);
        _ -> ok
    end,
    [start_service(Name) || Name <- [file_server_2, inet_db, erl_signal_server, standard_error]],
    ok.

start_service(file_server_2) ->
    case whereis(file_server_2) of
        undefined -> quiet(fun() -> file_server:start() end);
        _ -> ok
    end;
start_service(erl_signal_server) ->
    %% System.trap_signal/3 (ExUnit traps SIGQUIT) adds handlers to kernel's
    %% erl_signal_server gen_event; without it elixir_config's serial call crashes.
    case whereis(erl_signal_server) of
        undefined ->
            quiet(fun() ->
                          case gen_event:start({local, erl_signal_server}) of
                              {ok, _} -> ok;
                              {error, {already_started, _}} -> ok
                          end,
                          gen_event:add_handler(erl_signal_server, erl_signal_handler, [])
                  end);
        _ -> ok
    end;
start_service(standard_error) ->
    %% ExUnit.CaptureIO and io:put_chars(standard_error, ...) need a registered
    %% `standard_error` IO device, which kernel starts. Without kernel's,
    %% a minimal IO server forwards every io_request to this process's group leader.
    case whereis(standard_error) of
        undefined ->
            GL = group_leader(),
            Pid = spawn(fun() -> stderr_loop(GL) end),
            try register(standard_error, Pid) of
                true -> ok
            catch error:badarg -> exit(Pid, kill), ok
            end;
        _ -> ok
    end;
start_service(inet_db) ->
    case whereis(inet_db) of
        undefined -> quiet(fun() -> inet_db:start() end);
        _ -> ok
    end.

stderr_loop(GL) ->
    receive
        {io_request, From, ReplyAs, Request} ->
            Reply = try io:request(GL, Request)
                    catch C:R -> {error, {C, R}}
                    end,
            From ! {io_reply, ReplyAs, Reply},
            stderr_loop(GL);
        _ ->
            stderr_loop(GL)
    end.

quiet(F) ->
    try F() of _ -> ok
    catch _:_ -> ok
    end.

start_app(App) ->
    try application:ensure_all_started(App) of
        {ok, _} -> ok;
        Other -> Other
    catch C:R -> {C, R}
    end.

ok_or(ok) -> ok;
ok_or(Other) -> fmt(Other).

run_kind(eunit, #{modules := Mods} = Cfg) ->
    Opts = [no_tty, {report, {beamc_crater_eunit_listener, []}} | maps:get(eunit_opts, Cfg, [])],
    Ret = try eunit:test(Mods, Opts)
          catch C:R -> {C, R}
          end,
    receive
        {beamc_crater_eunit, Counts} ->
            Counts#{eunit_return => fmt(Ret)}
    after 5000 ->
        #{crash => fmt({no_listener_result, Ret})}
    end;
run_kind(exunit, #{modules := Mods} = Cfg) ->
    Base = maps:get(exunit_config, Cfg, []),
    %% Manifest skip_tests for ExUnit: exclude tests by full name on both engines.
    Skip = [{test, binary_to_atom(T)} || T <- maps:get(skip_tests, Cfg, [])],
    Exclude = as_list(proplists:get_value(exclude, Base, [])) ++ Skip,
    Config = [{autorun, false}, {seed, 0},
              {formatters, ['Elixir.BeamcCraterExUnitFormatter']},
              {exclude, Exclude}
              | proplists:delete(exclude, Base)],
    Helper = run_test_helper(maps:get(test_helper_module, Cfg, nil), Exclude),
    'Elixir.ExUnit':start(Config),
    Ret = 'Elixir.ExUnit':run(Mods),
    receive
        {beamc_crater_exunit, Counts} -> maps:merge(Counts#{exunit_return => Ret}, Helper)
    after 10000 ->
        #{crash => fmt({no_formatter_result, Ret})}
    end.

%% Side effects of test/test_helper.exs (compiled by prep_exunit.exs). Its own
%% ExUnit.start/1 must not arm autorun. Exclusions must be visible to setup code
%% that checks ExUnit.configuration/0 before it starts fixtures.
run_test_helper(nil, _) -> #{};
run_test_helper(Mod, Exclude) ->
    _ = application:load(ex_unit),
    ok = application:set_env(ex_unit, autorun, false),
    ok = application:set_env(ex_unit, exclude, Exclude),
    try Mod:run() of
        _ -> #{test_helper => ok}
    catch C:R:St -> #{test_helper => fmt({C, R, St})}
    end.

%% ExUnit accepts `exclude: :slow` as well as a list.
as_list(L) when is_list(L) -> L;
as_list(X) -> [X].

emit(Map) ->
    io:put_chars(["CRATER_RESULT ", json(Map), "\n", "CRATER_DONE\n"]).

fmt(T) -> unicode:characters_to_binary(io_lib:format("~0P", [T, 20])).

%% Minimal JSON encoder (keeps the entry independent of the OTP `json` module).
json(M) when is_map(M) ->
    Pairs = [[json(key(K)), ":", json(V)] || {K, V} <- lists:sort(maps:to_list(M))],
    ["{", join(Pairs), "}"];
json(L) when is_list(L) ->
    case io_lib:printable_unicode_list(L) andalso L =/= [] of
        true -> json(unicode:characters_to_binary(L));
        false -> ["[", join([json(E) || E <- L]), "]"]
    end;
json({K, V}) -> json(#{K => V});
json(true) -> "true";
json(false) -> "false";
json(nil) -> "null";
json(undefined) -> "null";
json(I) when is_integer(I) -> integer_to_list(I);
json(A) when is_atom(A) -> json(atom_to_binary(A));
json(B) when is_binary(B) -> [$", escape(B), $"];
json(T) -> json(fmt(T)).

key(K) when is_atom(K) -> atom_to_binary(K);
key(K) when is_binary(K) -> K;
key(K) -> fmt(K).

join([]) -> [];
join([H | T]) -> [H | [[",", E] || E <- T]].

escape(B) ->
    [case C of
         $" -> "\\\"";
         $\\ -> "\\\\";
         C when C < 32 -> io_lib:format("\\u~4.16.0b", [C]);
         C -> <<C/utf8>>
     end || <<C/utf8>> <= B].

%% Host-only: index([Beam paths...]) prints `M\tF1,F2` for every module exporting
%% EUnit test functions (`*_test/0` or `*_test_/0`).
index(Paths) ->
    lists:foreach(
      fun(P) ->
              case beam_lib:chunks(P, [exports]) of
                  {ok, {M, [{exports, Ex}]}} ->
                      Tests = [atom_to_list(F) || {F, 0} <- Ex, is_test(atom_to_list(F))],
                      case Tests of
                          [] -> ok;
                          _ -> io:format("~s\t~s~n", [M, lists:join(",", Tests)])
                      end;
                  _ -> ok
              end
      end, Paths),
    io:format("CRATER_INDEX_DONE~n").

is_test(Name) ->
    lists:suffix("_test", Name) orelse lists:suffix("_test_", Name).
