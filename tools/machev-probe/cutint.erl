%% cutrt.sh's program for the builtins that give up the processor part-way through a large integer, under --cut-switch: bsl/2, bsr/2,
%% div/2 and integer_to_list/1, each called 64 times, as cutyield.erl. The integers are powers of two that bsl/2 makes, up to
%% 1,000,000 bits (the probe reads no larger one). A wrong answer matches no clause (Raise).
-module(cutint).
-export([main/0]).
-compile(no_type_opt).
main() -> A = shl(1, 1000000), ints(A).
ints(A) -> B = shl(1, 40000), ints(A, B).
ints(A, B) -> C = shl(1, 20000), run(shl, A, B, C).
run(shl, A, B, C) -> x64(shl, A, B, C), run(shr, A, B, C);
run(shr, A, B, C) -> x64(shr, A, B, C), run(quo, A, B, C);
run(quo, A, B, C) -> x64(quo, A, B, C), run(rem_, A, B, C);
run(rem_, A, B, C) -> x64(rem_, A, B, C), run(mul, A, B, C);
run(mul, A, B, C) -> x64(mul, A, B, C), run(int, A, B, C);
run(int, A, B, C) -> x64(int, A, B, C), run(int2, A, B, C);
run(int2, A, B, C) -> x64(int2, A, B, C), erlang:halt(0, []).
do(shl, _, _, _) -> R = shl(1, 1000000), bits(R, 999990);
do(shr, A, _, _) -> R = A bsr 65, bits(R, 999925);
do(quo, _, B, C) -> R = B div C, bits(R, 19990);
do(rem_, _, B, C) -> R = B rem C, zero(R);
do(mul, _, B, C) -> R = try B * C catch error:E -> E end, bits(R, 59990);
do(int, _, _, C) -> R = erlang:integer_to_list(C), digits(R);
do(int2, _, _, C) -> R = erlang:integer_to_list(C, 16), digits16(R).
bits(A, N) -> R = A bsr N, small(R).
small(1024) -> ok.
zero(0) -> ok.
digits(L) -> N = length(L), count(N).
digits16(L) -> N = length(L), count16(N).
count(6021) -> ok.
count16(5001) -> ok.
x64(F, A, B, C) -> x32(F, A, B, C), x32(F, A, B, C).
x32(F, A, B, C) -> x16(F, A, B, C), x16(F, A, B, C).
x16(F, A, B, C) -> x8(F, A, B, C), x8(F, A, B, C).
x8(F, A, B, C) -> x4(F, A, B, C), x4(F, A, B, C).
x4(F, A, B, C) -> x2(F, A, B, C), x2(F, A, B, C).
x2(F, A, B, C) -> do(F, A, B, C), do(F, A, B, C).
shl(A, N) -> A bsl N.
