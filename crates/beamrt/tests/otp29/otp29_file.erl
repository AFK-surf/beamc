-module(otp29_file).
-export([main/0]).

main() ->
    case whereis(file_server_2) of
        undefined -> {ok, _} = file_server:start();
        _ -> ok
    end,
    ok = file:make_dir("otp29-parity"),
    Path = "otp29-parity/data",
    ok = file:write_file(Path, [<<1,2>>, [3], <<4,5,6>>]),
    erlang:display({cooked, file:read_file(Path)}),
    {ok, Cooked} = file:open(Path, [binary, read, write]),
    erlang:display({cooked_fd, is_pid(Cooked), file:read(Cooked, 2),
                    file:position(Cooked, cur), file:pread(Cooked, 4, 1)}),
    ok = file:close(Cooked),
    {ok, Raw} = file:open(Path, [raw, binary, read, write, {read_ahead, 8}]),
    erlang:display({raw_fd, file:read(Raw, 2), file:position(Raw, cur),
                    file:pread(Raw, 3, 2)}),
    ok = file:pwrite(Raw, 2, [<<0>>, 8]),
    {ok, 0} = file:position(Raw, 0),
    erlang:display({changed, file:read(Raw, 6), file:read(Raw, 1)}),
    ok = file:datasync(Raw),
    ok = file:sync(Raw),
    {ok, 4} = file:position(Raw, 4),
    ok = file:truncate(Raw),
    ok = file:close(Raw),
    erlang:display({closed, file:read(Raw, 1)}),
    {ok, Info} = file:read_file_info(Path, [{time, posix}]),
    erlang:display({info, element(2, Info), element(3, Info), element(4, Info)}),
    ok = file:rename(Path, "otp29-parity/new"),
    erlang:display({list, file:list_dir("otp29-parity")}),
    erlang:display({cwd, file:get_cwd()}),
    ok = file:delete("otp29-parity/new"),
    ok = file:del_dir("otp29-parity"),
    erlang:display({missing, file:read_file(Path)}),
    erlang:display({encoding, file:native_name_encoding(),
                    prim_file:internal_name2native([16#96ea, "/test"])}),
    ok.
