%% cutrt.sh's program for the builtins that give up the processor part-way through a large integer, under --cut-switch: bsl/2, bsr/2,
%% div/2, integer_to_list/1,2 and integer_to_binary/1,2, each called 64 times, as cutyield.erl. The integers are powers of two that bsl/2 makes, up to
%% 1,000,000 bits (the probe reads no larger one), the last of them the unit in which erlang:monotonic_time/1, erlang:system_time/1 and
%% os:system_time/1 answer. erts_internal:binary_to_integer/2 comes then, on 4,096 zeros: it gives up the processor among those that
%% come first, then unicode:bin_is_7bit/1, on 64 times as many
%% bytes, and binary:decode_unsigned/1,2 last, on 2^19 bytes of zeros, more than the largest integer has. A wrong answer matches no clause (Raise).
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
run(int2, A, B, C) -> x64(int2, A, B, C), run(bin, A, B, C);
run(bin, A, B, C) -> x64(bin, A, B, C), run(bin2, A, B, C);
run(bin2, A, B, C) -> x64(bin2, A, B, C), run(mono, A, B, C);
run(mono, A, B, C) -> x64(mono, A, B, C), run(system, A, B, C);
run(system, A, B, C) -> x64(system, A, B, C), run(system2, A, B, C);
run(system2, A, B, C) -> x64(system2, A, B, C), text();
run(text, A, B, C) -> x64(text, A, B, C), run(ascii, A, B, C);
run(ascii, A, B, C) -> x64(ascii, A, B, C), zeros();
run(unsigned, A, B, C) -> x64(unsigned, A, B, C), run(unsigned2, A, B, C);
run(unsigned2, A, B, C) -> x64(unsigned2, A, B, C), erlang:halt(0, []).
zeros() -> L = one(0), zeros(L).
zeros(L) -> M = x64(L), zeros2(M).
zeros2(L) -> M = x8(L), zeros3(M).
zeros3(L) -> T = erlang:list_to_binary(L), zeros4(T).
zeros4(T) -> U = eight(T), zeros5(U).
zeros5(T) -> U = eight(T), zeros6(U).
zeros6(T) -> U = eight(T), run(unsigned, U, U, U).
text() -> L = one($0), text(L).
text(L) -> M = x64(L), text2(M).
text2(L) -> M = x64(L), text3(M).
text3(L) -> T = erlang:list_to_binary(L), text4(T).
text4(T) -> U = eight(T), text5(T, U).
text5(T, U) -> V = eight(U), run(text, T, V, V).
eight(B) -> erlang:list_to_binary([B, B, B, B, B, B, B, B]).
one(X) -> [X].
do(shl, _, _, _) -> R = shl(1, 1000000), bits(R, 999990);
do(shr, A, _, _) -> R = A bsr 65, bits(R, 999925);
do(quo, _, B, C) -> R = B div C, bits(R, 19990);
do(rem_, _, B, C) -> R = B rem C, zero(R);
do(mul, _, B, C) -> R = try B * C catch error:E -> E end, bits(R, 59990);
do(int, _, _, C) -> R = erlang:integer_to_list(C), digits(R);
do(int2, _, _, C) -> R = erlang:integer_to_list(C, 16), digits16(R);
do(bin, _, _, C) -> R = erlang:integer_to_binary(C), L = erlang:binary_to_list(R), digits(L);
do(bin2, _, _, C) -> R = erlang:integer_to_binary(C, 16), L = erlang:binary_to_list(R), digits16(L);
do(mono, A, _, _) -> do_mono(A);
do(system, A, _, _) -> do_system(A);
do(system2, A, _, _) -> do_system2(A);
do(text, T, _, _) -> do_text(T);
do(ascii, _, B, _) -> do_ascii(B);
do(unsigned, T, _, _) -> R = binary:decode_unsigned(T), zero(R);
do(unsigned2, T, _, _) -> R = binary:decode_unsigned(T, little), zero(R).
do_mono(A) -> R = erlang:monotonic_time(A), integer(R).
do_system(A) -> R = os:system_time(A), integer(R).
do_system2(A) -> R = erlang:system_time(A), integer(R).
do_ascii(B) -> true(unicode:bin_is_7bit(B)).
true(true) -> ok.
do_text(T) -> R = erts_internal:binary_to_integer(T, 10), zero(R).
bits(A, N) -> R = A bsr N, small(R).
small(1024) -> ok.
zero(0) -> ok.
integer(R) when is_integer(R) -> ok.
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
x64(L) -> M = x8(L), x8(M).
x8(L) -> M = app(L, L), x4(M).
x4(L) -> M = app(L, L), app(M, M).
app(A, B) -> A ++ B.
