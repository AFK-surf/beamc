%% Stock-only inspection of BEAM imports. The native program does not include this module.
-module(beamc_ct_inventory).
-export([dependencies/1, list_imports/1]).

dependencies([AdapterDir, NativeAdapterDir | Paths]) ->
    %% These applications supply dependencies of the OTP test suites. Common Test is
    %% supplied by the local adapters. Preloaded modules backed by beamrt NIFs/entries
    %% are pulled from erts/ebin; VM BIF modules (erlang, erts_internal, init, ...)
    %% stay supplied by beamrt.
    Apps = [stdlib, kernel, compiler, eunit, crypto],
    Preloaded = [prim_file, prim_buffer, zlib, prim_net, prim_socket,
                 prim_inet, socket_registry, prim_zip],
    %% VM boot and code-loading modules require an OTP system. Pulling them
    %% in transitively also installs OTP on_load hooks in every executable.
    %% zstd is omitted because stdlib/zstd.beam has an -on_load hook calling
    %% erlang:load_nif("zstd", zstd) for a static ERTS NIF not yet in beamrt;
    %% linking it aborts boot_entry before unrelated cases (e.g. 90/91 file_SUITE
    %% cases) can run, while omitting it leaves zstd calls failing honestly with undef.
    Omit = [application, application_controller, application_master, code,
            error_logger, kernel, logger, peer, user, user_drv, zstd],
    AdapterDirs = [D || D <- string:split(NativeAdapterDir, ":", all), D =/= ""],
    NativeBeams = lists:append([
        filelib:wildcard(filename:join(D, "*.beam")) || D <- AdapterDirs
    ]),
    NativeMap = maps:from_list(
        [{list_to_atom(filename:basename(P, ".beam")), P} || P <- NativeBeams]),
    ErtsEbin = code:lib_dir(erts, ebin),
    PreloadedBeams = [
        {Mod, filename:join(ErtsEbin, atom_to_list(Mod) ++ ".beam")} ||
            Mod <- Preloaded,
            filelib:is_file(filename:join(ErtsEbin, atom_to_list(Mod) ++ ".beam"))
    ],
    Available = maps:from_list(
        PreloadedBeams ++
        [{list_to_atom(filename:basename(P, ".beam")), P} ||
            App <- Apps,
            P <- filelib:wildcard(filename:join(code:lib_dir(App, ebin), "*.beam")),
            not lists:member(list_to_atom(filename:basename(P, ".beam")), Omit)] ++
        [{list_to_atom(filename:basename(P, ".beam")), P} ||
            P <- filelib:wildcard(filename:join(AdapterDir, "*.beam")) ++ NativeBeams ++ Paths]),
    visit(Paths, Available, NativeMap, #{}).

%% OTP modules invoked dynamically by registered name or apply/3 rather than static imports.
implicit_deps(file) ->
    [file_server, raw_file_io, raw_file_io_list, raw_file_io_delayed,
     raw_file_io_compressed, raw_file_io_deflate, raw_file_io_inflate];
implicit_deps(raw_file_io) ->
    [raw_file_io_list, raw_file_io_delayed, raw_file_io_compressed,
     raw_file_io_deflate, raw_file_io_inflate];
implicit_deps(inet) ->
    [inet_db, inet_tcp, inet_udp, inet6_tcp, inet6_udp, local_tcp, local_udp, prim_inet];
implicit_deps(gen_tcp) ->
    [inet_tcp, inet6_tcp, local_tcp, gen_tcp_socket, inet_db, prim_inet];
implicit_deps(gen_udp) ->
    [inet_udp, inet6_udp, local_udp, gen_udp_socket, inet_db, prim_inet];
implicit_deps(socket) -> [prim_socket, socket_registry];
implicit_deps(net) -> [prim_net];
implicit_deps(_) -> [].

visit([], _, _, _) -> ok;
visit([Path | Rest], Available, NativeMap, Seen) ->
    case maps:is_key(Path, Seen) of
        true -> visit(Rest, Available, NativeMap, Seen);
        false ->
            io:format("~s~n", [Path]),
            Mod = list_to_atom(filename:basename(Path, ".beam")),
            StaticDeps = [Dep || {M, F, A} <- imports(Path),
                                 maps:is_key(M, NativeMap) orelse not erlang:is_builtin(M, F, A),
                                 {ok, Dep} <- [maps:find(M, Available)]],
            DynamicDeps = [Dep || M <- implicit_deps(Mod),
                                  {ok, Dep} <- [maps:find(M, Available)]],
            visit(StaticDeps ++ DynamicDeps ++ Rest, Available, NativeMap, Seen#{Path => true})
    end.

imports(Path) ->
    {ok, {_, [{imports, Imports}]}} = beam_lib:chunks(Path, [imports]),
    Imports.

list_imports(Paths) ->
    [io:format("beamc-import\t~s\t~s\t~B~n", [M, F, A]) ||
        Path <- Paths, {M, F, A} <- imports(Path)],
    ok.
