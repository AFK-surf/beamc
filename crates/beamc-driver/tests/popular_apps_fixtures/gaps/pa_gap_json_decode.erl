%% P0 (Track 7E): OTP 29 `json:decode/1` of a JSON array of N small objects corrupts the C heap
%% on beamc (glibc `malloc(): ...` abort or SIGSEGV, deterministic per N: 700, 2000, 5000).
-module(pa_gap_json_decode).
-export([main/0]).
obj(I) -> <<"{\"id\":", (integer_to_binary(I))/binary, ",\"name\":\"user\",\"tags\":[\"a\",\"b\"]}">>.
main() ->
    [begin
         B = iolist_to_binary([$[, lists:join($,, [obj(I) || I <- lists:seq(1, N)]), $]]),
         erlang:display({N, byte_size(B), length(json:decode(B))})
     end || N <- [300, 700, 2000, 5000]],
    ok.
