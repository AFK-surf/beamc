%% Stock-only inspection of BEAM imports. The native program does not include this module.
-module(beamc_ct_inventory).
-export([dependencies/1, list_imports/1]).

dependencies([AdapterDir, NativeAdapterDir | Paths]) ->
    %% These applications supply dependencies of the OTP test suites. Common Test is
    %% supplied by the local adapters. Preloaded modules are supplied by the VM.
    Apps = [stdlib, kernel, eunit],
    %% VM boot and code-loading modules require an OTP system. Pulling them
    %% in transitively also installs OTP on_load hooks in every executable.
    Boot = [application, application_controller, application_master, code,
            error_logger, kernel, logger, peer, user, user_drv],
    AdapterDirs = [D || D <- string:split(NativeAdapterDir, ":", all), D =/= ""],
    NativeBeams = lists:append([
        filelib:wildcard(filename:join(D, "*.beam")) || D <- AdapterDirs
    ]),
    NativeMap = maps:from_list(
        [{list_to_atom(filename:basename(P, ".beam")), P} || P <- NativeBeams]),
    Available = maps:from_list(
        [{list_to_atom(filename:basename(P, ".beam")), P} ||
            App <- Apps,
            P <- filelib:wildcard(filename:join(code:lib_dir(App, ebin), "*.beam")),
            not lists:member(list_to_atom(filename:basename(P, ".beam")), Boot)] ++
        [{list_to_atom(filename:basename(P, ".beam")), P} ||
            P <- filelib:wildcard(filename:join(AdapterDir, "*.beam")) ++ NativeBeams ++ Paths]),
    visit(Paths, Available, NativeMap, #{}).

visit([], _, _, _) -> ok;
visit([Path | Rest], Available, NativeMap, Seen) ->
    case maps:is_key(Path, Seen) of
        true -> visit(Rest, Available, NativeMap, Seen);
        false ->
            io:format("~s~n", [Path]),
            Dependencies = [Dep || {M, F, A} <- imports(Path),
                                   maps:is_key(M, NativeMap) orelse not erlang:is_builtin(M, F, A),
                                   {ok, Dep} <- [maps:find(M, Available)]],
            visit(Dependencies ++ Rest, Available, NativeMap, Seen#{Path => true})
    end.

imports(Path) ->
    {ok, {_, [{imports, Imports}]}} = beam_lib:chunks(Path, [imports]),
    Imports.

list_imports(Paths) ->
    [io:format("beamc-import\t~s\t~s\t~B~n", [M, F, A]) ||
        Path <- Paths, {M, F, A} <- imports(Path)],
    ok.
