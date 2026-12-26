%% cutrt.sh's program for the builtins that give up the processor part-way through a large integer, under --cut-switch: bsl/2, bsr/2,
%% div/2, rem/2 and integer_to_list/1,2, each called 64 times, as cutyield.erl. The integers are powers of two that bsl/2 makes, up to
%% 1,000,000 bits (the probe reads no larger one), and one of them with 1,024 more, which rem/2 leaves. A wrong answer matches no clause (Raise).
-module(cutint).
-export([main/0]).
-compile(no_type_opt).
main() -> A = shl(1, 1000000), ints(A).
ints(A) -> B = shl(1, 40000), more(A, B).
more(A, B) -> D = B bor 1024, ints(A, D).
ints(A, B) -> C = shl(1, 20000), run(shl, A, B, C).
run(shl, A, B, C) -> x64(shl, A, B, C), run(shr, A, B, C);
run(shr, A, B, C) -> x64(shr, A, B, C), run(quo, A, B, C);
run(quo, A, B, C) -> x64(quo, A, B, C), run(left, A, B, C);
run(left, A, B, C) -> x64(left, A, B, C), run(int, A, B, C);
run(int, A, B, C) -> x64(int, A, B, C), run(base, A, B, C);
run(base, A, B, C) -> x64(base, A, B, C), erlang:halt(0, []).
do(shl, _, _, _) -> R = shl(1, 1000000), bits(R, 999990);
do(shr, A, _, _) -> R = A bsr 65, bits(R, 999925);
do(quo, _, B, C) -> R = B div C, bits(R, 19990);
do(left, _, B, C) -> R = B rem C, small(R);
do(base, _, _, C) -> R = erlang:integer_to_list(C, 7), sevens(R);
do(int, _, _, C) -> R = erlang:integer_to_list(C), digits(R).
bits(A, N) -> R = A bsr N, small(R).
small(1024) -> ok.
digits(L) -> N = length(L), count(N).
count(6021) -> ok.
sevens(L) -> N = length(L), count7(N).
count7(7125) -> ok.
x64(F, A, B, C) -> x32(F, A, B, C), x32(F, A, B, C).
x32(F, A, B, C) -> x16(F, A, B, C), x16(F, A, B, C).
x16(F, A, B, C) -> x8(F, A, B, C), x8(F, A, B, C).
x8(F, A, B, C) -> x4(F, A, B, C), x4(F, A, B, C).
x4(F, A, B, C) -> x2(F, A, B, C), x2(F, A, B, C).
x2(F, A, B, C) -> do(F, A, B, C), do(F, A, B, C).
shl(A, N) -> A bsl N.
