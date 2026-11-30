%% Edge cases of the counted / binary-match loop unrolling (`opt::spec::unroll_counted`) and
%% of the frameless leaf fast path, run on the real `beamrt` and compared with BeamAsm:
%% overflow deopts inside an unrolled group (exact bignum results), remainder iterations,
%% loops that never enter the unrolled body, match loops with a short / unaligned tail.
-module(unroll_kernels).
-export([main/0, add_n/3, sum_loop/2, bin_sum/2, fib/1]).

%% Reduction of a loop-invariant addend: with X = max fixnum, Acc leaves the i64 range in the
%% middle of an unrolled group (deopt from the group start to the generic bignum loop).
add_n(0, _X, Acc) -> Acc;
add_n(N, X, Acc) -> add_n(N - 1, X, Acc + X).

sum_loop(0, Acc) -> Acc;
sum_loop(N, Acc) -> sum_loop(N - 1, Acc + N).

bin_sum(<<X:32/little, Rest/binary>>, Acc) -> bin_sum(Rest, Acc + X);
bin_sum(<<>>, Acc) -> Acc.

fib(N) when N < 2 -> N;
fib(N) -> fib(N - 1) + fib(N - 2).

main() ->
    Max = 576460752303423487,
    erlang:display(add_n(40, Max, 0)),
    erlang:display(add_n(41, -Max - 1, 0)),
    erlang:display(add_n(17, Max, Max)),
    erlang:display(add_n(3, 5, 1)),
    erlang:display(sum_loop(0, 7)),
    erlang:display(sum_loop(1, 0)),
    erlang:display(sum_loop(3, 0)),
    erlang:display(sum_loop(4, 0)),
    erlang:display(sum_loop(5, 0)),
    erlang:display(sum_loop(1003, Max - 100000)),
    erlang:display(sum_loop(100000, 0)),
    Words = << <<(I * 2654435761 band 16#FFFFFFFF):32/little>> || I <- lists:seq(1, 1027) >>,
    erlang:display(bin_sum(Words, 0)),
    erlang:display(bin_sum(Words, Max - 10)),
    <<_:8, Sub/binary>> = <<0, Words/binary>>,
    erlang:display(bin_sum(Sub, 0)),
    <<_:3, Odd/bitstring>> = <<0:3, Words/binary>>,
    erlang:display(bin_sum(Odd, 1)),
    erlang:display(try bin_sum(<<1, 2, 3, 4, 5>>, 0) catch C:R -> {C, R} end),
    erlang:display(fib(0)),
    erlang:display(fib(1)),
    erlang:display(fib(27)),
    done.
