%% cutrt.sh's program for the builtins that give up the processor part-way through a large map, under --cut-switch: maps:from_list/1,
%% maps:keys/1 and maps:merge/2. maps:from_list/1 makes the maps: no admitted instruction does, and a literal's address is refused. The
%% map has 1,295 keys, each a tuple of four atoms (fill/5, as cutalloc's: the build refuses a count with `-` or `+`). maps:keys/1 costs
%% a reduction for 16 keys and is called 64 times and more, as in cutyield; the other two cost one a key and are called 8 times. A wrong
%% answer matches no clause (Raise). No function has two calls before its last one, as in cutheap; no two clauses of do/4 side by side
%% have the same last call, which the build refuses (nomatch:exception-propagation).
-module(cutmap).
-export([main/0]).
-compile(no_type_opt).
main() -> L = fill([], a, a, a, a), maps(L).
maps(L) -> M = maps:from_list(L), other(L, M).
other(L, M) -> P = [{a, L}], O = maps:from_list(P), run(from, L, M, O).
run(from, L, M, O) -> x8(from, L, M, O), run(keys, L, M, O);
run(keys, L, M, O) -> x64(keys, L, M, O), run(merge, L, M, O);
run(merge, L, M, O) -> x8(merge, L, M, O), erlang:halt(0, []).
do(from, L, _, _) -> R = maps:from_list(L), made(R);
do(keys, _, M, _) -> keys(M);
do(merge, _, M, O) -> R = maps:merge(M, O), merged(R).
made(M) -> K = maps:keys(M), len(K).
keys(M) -> K = maps:keys(M), len(K).
merged(M) -> K = maps:keys(M), len(K).
len(K) -> N = length(K), count(N).
count(1295) -> ok;
count(1296) -> ok.
x64(F, L, M, O) -> x32(F, L, M, O), x32(F, L, M, O).
x32(F, L, M, O) -> x16(F, L, M, O), x16(F, L, M, O).
x16(F, L, M, O) -> x8(F, L, M, O), x8(F, L, M, O).
x8(F, L, M, O) -> x4(F, L, M, O), x4(F, L, M, O).
x4(F, L, M, O) -> x2(F, L, M, O), x2(F, L, M, O).
x2(F, L, M, O) -> do(F, L, M, O), do(F, L, M, O).
fill(L, f, f, f, f) -> L;
fill(L, f, f, f, D) -> fill([{{f, f, f, D}, D} | L], a, a, a, next(D));
fill(L, f, f, C, D) -> fill([{{f, f, C, D}, D} | L], a, a, next(C), D);
fill(L, f, B, C, D) -> fill([{{f, B, C, D}, D} | L], a, next(B), C, D);
fill(L, A, B, C, D) -> fill([{{A, B, C, D}, D} | L], next(A), B, C, D).
next(a) -> b; next(b) -> c; next(c) -> d; next(d) -> e; next(e) -> f.
