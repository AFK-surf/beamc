%% Reads an application's priv directory that exists only inside the executable
%% (`beamc --embed beamc_files_app/priv=DIR`), through the prim_file module every OTP file
%% operation ends in. Compiled with OTP 29.1.2 `erlc +deterministic`.
-module(beamc_embedded_files).
-export([main/0, virtual/0]).
-include_lib("kernel/include/file.hrl").

main() ->
    virtual(),
    %% Leaving the tree is the host's file system again.
    erlang:display({host,
                    prim_file:read_file("/__beamrt__/../__beamrt_not_there__"),
                    element(1, prim_file:read_file_info("/__beamrt__/.."))}).

virtual() ->
    Priv = code:priv_dir(beamc_files_app),
    erlang:display({priv, Priv, code:lib_dir(beamc_files_app), init:get_argument(root)}),
    Big = filename:join(Priv, "static/big.bin"),

    %% Whole files: a large one is shared with the executable, not copied.
    {ok, Hello} = prim_file:read_file(filename:join(Priv, "hello.txt")),
    {ok, Data} = prim_file:read_file(Big),
    {ok, <<>>} = prim_file:read_file(filename:join(Priv, "static/empty")),
    erlang:display({read_file, Hello, byte_size(Data), erlang:crc32(Data),
                    binary:referenced_byte_size(Data)}),

    %% Directories exist where files are below them.
    {ok, Top} = prim_file:list_dir(Priv),
    {ok, Static} = prim_file:list_dir(filename:join(Priv, "static")),
    {ok, Root} = prim_file:list_dir("/__beamrt__"),
    erlang:display({list_dir, lists:sort(Top), lists:sort(Static), Root}),

    {ok, #file_info{type = regular, size = Size, access = read, mode = FileMode}} =
        prim_file:read_file_info(Big),
    {ok, #file_info{type = directory, access = read}} =
        prim_file:read_file_info(filename:join(Priv, "static/deep")),
    {ok, #file_info{type = directory}} = prim_file:read_link_info(Priv ++ "/./static/../static//"),
    erlang:display({file_info, Size, FileMode band 8#777}),

    %% An open file: sequential reads, positioned reads, seeking.
    {ok, Fd} = prim_file:open(Big, [read, binary, raw]),
    {ok, <<0, 1, 2, 3>>} = prim_file:read(Fd, 4),
    {ok, <<4, 5>>} = prim_file:read(Fd, 2),
    {ok, <<250, 251>>} = prim_file:pread(Fd, 250, 2),
    {ok, 6} = prim_file:position(Fd, cur),
    {ok, 1000} = prim_file:position(Fd, {bof, 1000}),
    {ok, Chunk} = prim_file:read(Fd, 3000),
    {ok, Size} = prim_file:position(Fd, eof),
    eof = prim_file:read(Fd, 1),
    eof = prim_file:pread(Fd, Size + 10, 1),
    {error, einval} = prim_file:position(Fd, {bof, -1}),
    {ok, #file_info{size = Size}} = prim_file:read_handle_info(Fd),
    {error, ebadf} = prim_file:write(Fd, <<"x">>),
    ok = prim_file:close(Fd),
    erlang:display({open, byte_size(Chunk), Chunk =:= binary:part(Data, 1000, 3000)}),

    %% Nothing there can change, and what is not there does not exist.
    Missing = filename:join(Priv, "missing"),
    erlang:display({read_only,
                    prim_file:open(Big, [write]),
                    prim_file:open(Missing, [write]),
                    prim_file:write_file(Missing, <<"x">>),
                    prim_file:delete(Big),
                    prim_file:make_dir(filename:join(Priv, "new")),
                    prim_file:del_dir(filename:join(Priv, "static")),
                    prim_file:rename(Big, "/tmp/beamc-embedded-renamed"),
                    prim_file:rename("/tmp/beamc-embedded-none", Missing),
                    prim_file:make_symlink(Big, Missing),
                    prim_file:write_file_info(Big, #file_info{mode = 8#600})}),
    erlang:display({missing,
                    prim_file:read_file(Missing),
                    prim_file:read_file(filename:join(Priv, "hello.txt/x")),
                    prim_file:read_file(filename:join(Priv, "static")),
                    prim_file:open(Missing, [read]),
                    prim_file:open(filename:join(Priv, "static"), [read]),
                    prim_file:list_dir(Missing),
                    prim_file:list_dir(Big),
                    prim_file:read_file_info(Missing),
                    prim_file:read_link(Big)}).
