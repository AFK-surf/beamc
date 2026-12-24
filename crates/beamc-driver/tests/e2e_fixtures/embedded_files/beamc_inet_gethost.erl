%% Talks to the name resolver program of the executable's own release tree
%% (/__beamrt__/bin/inet_gethost, which the runtime serves itself) in the protocol of OTP's
%% inet_gethost_native. Compiled with OTP 29.1.2 `erlc +deterministic`.
-module(beamc_inet_gethost).
-export([main/0]).

-define(PROGRAM, "/__beamrt__/bin/inet_gethost").

main() ->
    Port = open_port({spawn_executable, ?PROGRAM},
                     [{args, ["2"]}, {packet, 4}, eof, binary]),
    {name, ?PROGRAM} = erlang:port_info(Port, name),

    %% By name, IPv4 and IPv6 (numeric names need no hosts file and no network).
    true = port_command(Port, <<1:32, 1, 1, "127.0.0.1", 0>>),
    <<4, 1:32, 127, 0, 0, 1, _/binary>> = reply(Port, 1),
    true = port_command(Port, [<<2:32, 1, 2>>, "::1", 0]),
    <<16, 1:32, 0:120, 1, _/binary>> = reply(Port, 2),

    %% By address: the address back with its names (how many depends on the host: macOS
    %% adds "1.0.0.127.in-addr.arpa" to "localhost"), or an error where it has none.
    true = port_command(Port, <<3:32, 2, 1, 127, 0, 0, 1>>),
    case reply(Port, 3) of
        <<4, 1:32, 127, 0, 0, 1, Count:32, Names/binary>> when Count >= 1 ->
            Count = length([End || <<End>> <= Names, End =:= 0]);
        <<0, _/binary>> -> ok
    end,

    %% What the program does not know is answered with an error.
    true = port_command(Port, <<4:32, 1, 9, "x", 0>>),
    <<0, "enotsup", 0>> = reply(Port, 4),

    %% Several requests at once, each answered under its own serial.
    [true = port_command(Port, <<N:32, 1, 1, "127.0.0.1", 0>>) || N <- lists_seq(10, 19)],
    [<<4, 1:32, 127, 0, 0, 1, _/binary>> = reply(Port, N) || N <- lists_seq(10, 19)],

    %% A control request and the cancellation of nothing are not answered.
    true = port_command(Port, <<16#FFFFFFFF:32, 4, 0, 0:32>>),
    true = port_command(Port, <<99:32, 3>>),
    receive {Port, Unexpected} -> exit({unexpected, Unexpected}) after 100 -> ok end,

    true = port_close(Port),
    undefined = erlang:port_info(Port),
    %% Another name there is not a program: the host has no such file.
    {'EXIT', {enoent, _}} =
        (catch open_port({spawn_executable, "/__beamrt__/bin/other"}, [])),
    erlang:display(ok).

reply(Port, Serial) ->
    receive
        {Port, {data, <<Serial:32, Reply/binary>>}} -> Reply
    after 30000 ->
        exit({no_reply, Serial})
    end.

lists_seq(From, To) when From > To -> [];
lists_seq(From, To) -> [From | lists_seq(From + 1, To)].
