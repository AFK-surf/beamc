-module(guest).
-export([main/0]).

main() ->
    Port = erlang:open_port({host, "example"}, [binary]),
    Greeting = list_to_binary(os:getenv("GREETING", "")),
    true = erlang:port_command(Port, <<0, Greeting/binary>>),
    loop(Port).

loop(Port) ->
    receive
        {Port, {data, <<>>}} ->
            true = erlang:port_command(Port, <<5>>),
            loop(Port);
        {Port, {data, <<1, Payload/binary>>}} ->
            true = erlang:port_command(Port, <<2, Payload/binary>>),
            loop(Port);
        {Port, {data, <<3>>}} ->
            receive after 10 -> ok end,
            true = erlang:port_command(Port, <<4>>),
            loop(Port);
        {Port, {data, <<6>>}} ->
            true = erlang:port_close(Port)
    end.
