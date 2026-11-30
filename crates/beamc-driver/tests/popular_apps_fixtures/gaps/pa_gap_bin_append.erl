%% P2 (Track 7E): byte-at-a-time binary append (`<<Acc/binary, C>>`, OTP `private_append`) is
%% O(N^2) on beamc (`beamrt` copies the whole accumulator per append): 100 KB takes ~19 s and
%% ~5 GB RSS vs 2 ms on BeamAsm. Prints `fast` when 64 KB is built in < 50 ms.
-module(pa_gap_bin_append).
-export([main/0]).
app(<<C, R/binary>>, Acc) -> app(R, <<Acc/binary, C>>);
app(<<>>, Acc) -> Acc.
main() ->
    B = binary:copy(<<"x">>, 65536),
    T0 = erlang:monotonic_time(millisecond),
    65536 = byte_size(app(B, <<>>)),
    Ms = erlang:monotonic_time(millisecond) - T0,
    erlang:display({append_64k, if Ms < 50 -> fast; true -> slow end}),
    ok.
