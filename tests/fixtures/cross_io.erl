-module(cross_io).
-export([main/0]).

main() ->
    Payload = <<"beamc cross-platform I/O">>,
    {ok, Listener} = socket:open(inet, stream, tcp),
    ok = socket:bind(Listener, #{family => inet, addr => loopback, port => 0}),
    ok = socket:listen(Listener),
    {ok, Address} = socket:sockname(Listener),
    %% With no client yet, accept must arm a readiness notification.
    {select, {select_info, accept, Accept}} = socket:accept(Listener, nowait),
    {ok, Client} = socket:open(inet, stream, tcp),
    try
        ok = socket:connect(Client, Address, 5000),
        await(Listener, Accept),
        {ok, Server} = socket:accept(Listener, 5000),
        try
            %% Register the read before sending to exercise the poller again.
            {select, {select_info, recv, Read}} = socket:recv(Server, byte_size(Payload), nowait),
            ok = socket:send(Client, Payload),
            await(Server, Read),
            {ok, Payload} = socket:recv(Server, byte_size(Payload), 5000)
        after
            ok = socket:close(Server)
        end
    after
        ok = socket:close(Client),
        ok = socket:close(Listener)
    end,
    Path = "cross_io.tmp",
    {ok, File} = prim_file:open(Path, [write, binary]),
    try
        ok = prim_file:write(File, Payload),
        ok = prim_file:datasync(File),
        ok = prim_file:sync(File),
        {ok, Payload} = prim_file:read_file(Path),
        {ok, Info} = prim_file:read_file_info(Path),
        Size = byte_size(Payload),
        Size = element(2, Info)
    after
        ok = prim_file:close(File),
        ok = prim_file:delete(Path)
    end,
    erlang:display({tcp_loopback, file_io, ok}),
    ok.

await(Socket, Handle) ->
    receive {'$socket', Socket, select, Handle} -> ok
    after 5000 -> error(socket_select_timeout)
    end.
