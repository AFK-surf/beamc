%% P2 (Track 7E): guard against copying the entire accumulator on every append.
-module(pa_gap_bin_append).
-export([main/0, main/1]).
app(<<C, R/binary>>, Acc) -> app(R, <<Acc/binary, C>>);
app(<<>>, Acc) -> Acc.
main() ->
    B = binary:copy(<<"x">>, 65536),
    T0 = erlang:monotonic_time(millisecond),
    65536 = byte_size(app(B, <<>>)),
    Ms = erlang:monotonic_time(millisecond) - T0,
    erlang:display({append_64k, if Ms < 50 -> fast; true -> slow end}),
    ok.

main(Sizes) ->
    Warmup = binary:copy(<<"x">>, 4096),
    Warmup = app(Warmup, <<>>),
    lists:foreach(fun(Size) -> measure(list_to_integer(Size)) end, Sizes).

measure(Size) ->
    Input = binary:copy(<<"x">>, Size),
    Start = erlang:monotonic_time(nanosecond),
    Result = app(Input, <<>>),
    Elapsed = erlang:monotonic_time(nanosecond) - Start,
    Input = Result,
    erlang:display({append, Size, Elapsed}).
