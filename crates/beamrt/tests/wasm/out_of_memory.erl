%% Memory that is not there ends the instance (scripts/test-beamc-out-of-memory.py): holds
%% 1 MiB binaries until an allocation fails, then would base64-decode 5.3 MiB of text, both
%% under `catch`. Neither `catch` may see anything: the instance ends at the failed
%% allocation, so the program never prints `fill stopped` or a failed decode.
-module(out_of_memory).
-export([main/0]).
-compile(nowarn_deprecated_catch).

main() ->
    Enc = base64:encode(binary:copy(<<"0123456789abcdef">>, 262144)),
    Hold = fill([], 0),
    io:format("held ~b MiB~n", [length(Hold)]),
    [decode(I, Enc) || I <- lists:seq(1, 6)],
    io:format("alive ~b~n", [length(Hold)]).

fill(Acc, N) when N >= 100000 -> Acc;
fill(Acc, N) ->
    case catch binary:copy(<<N:8>>, 1048576) of
        B when is_binary(B) -> fill([B | Acc], N + 1);
        E -> io:format("fill stopped at ~b MiB: ~p~n", [N, E]), Acc
    end.

decode(I, Enc) ->
    R = try base64:decode(Enc) of B -> {ok, byte_size(B)} catch C:E -> {C, E} end,
    io:format("decode ~b: ~p~n", [I, R]).
