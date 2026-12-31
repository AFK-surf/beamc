%% cutrt.sh's program for the builtins that give up the processor part-way through a key or a comparison, under --cut-switch: the
%% comparisons, max/2, min/2 and erts_internal:cmp_term/2 of two equal integers of 1,000,000 bits (the probe reads no larger one), and what
%% maps have of one of them that is the key of the only entry, each called 64 times, as cutint.erl; and
%% erlang:display/1, which alone goes through more than a turn has: twice. A wrong answer matches no clause (Raise).
-module(cutwide).
-export([main/0]).
-compile(no_type_opt).
main() -> A = shl(1, 1000000), main(A).
main(A) -> B = shl(1, 1000000), run(eq, A, B).
shl(A, N) -> A bsl N.
entries(A, B) -> L = one({A, 1}), entry(L, B).
entry(L, B) -> M = maps:from_list(L), run(get, M, B).
one(X) -> [X].
run(eq, A, B) -> x64(eq, A, B), run(ne, A, B);
run(ne, A, B) -> x64(ne, A, B), run(same, A, B);
run(same, A, B) -> x64(same, A, B), run(other, A, B);
run(other, A, B) -> x64(other, A, B), run(lt, A, B);
run(lt, A, B) -> x64(lt, A, B), run(le, A, B);
run(le, A, B) -> x64(le, A, B), run(gt, A, B);
run(gt, A, B) -> x64(gt, A, B), run(ge, A, B);
run(ge, A, B) -> x64(ge, A, B), run(max, A, B);
run(max, A, B) -> x64(max, A, B), run(min, A, B);
run(min, A, B) -> x64(min, A, B), run(cmp, A, B);
run(cmp, A, B) -> x64(cmp, A, B), entries(A, B);
run(get, M, B) -> x64(get, M, B), run(map_get, M, B);
run(map_get, M, B) -> x64(map_get, M, B), run(find, M, B);
run(find, M, B) -> x64(find, M, B), run(is_key, M, B);
run(is_key, M, B) -> x64(is_key, M, B), run(is_map_key, M, B);
run(is_map_key, M, B) -> x64(is_map_key, M, B), run(put, M, B);
run(put, M, B) -> x64(put, M, B), run(update, M, B);
run(update, M, B) -> x64(update, M, B), run(take, M, B);
run(take, M, B) -> x64(take, M, B), run(remove, M, B);
run(remove, M, B) -> x64(remove, M, B), run(display, M, B);
run(display, M, B) -> x2(display, M, B), erlang:halt(0, []).
do(eq, A, B) -> do_eq(A, B);
do(ne, A, B) -> do_ne(A, B);
do(same, A, B) -> do_same(A, B);
do(other, A, B) -> do_other(A, B);
do(lt, A, B) -> do_lt(A, B);
do(le, A, B) -> do_le(A, B);
do(gt, A, B) -> do_gt(A, B);
do(ge, A, B) -> do_ge(A, B);
do(max, A, B) -> do_max(A, B);
do(min, A, B) -> do_min(A, B);
do(cmp, A, B) -> do_cmp(A, B);
do(get, M, B) -> do_get(M, B);
do(map_get, M, B) -> do_map_get(M, B);
do(find, M, B) -> do_find(M, B);
do(is_key, M, B) -> do_is_key(M, B);
do(is_map_key, M, B) -> do_is_map_key(M, B);
do(put, M, B) -> do_put(M, B);
do(update, M, B) -> do_update(M, B);
do(take, M, B) -> do_take(M, B);
do(remove, M, B) -> do_remove(M, B);
do(display, _, B) -> do_display(B).
do_eq(A, B) -> R = A == B, yes(R).
do_ne(A, B) -> R = A /= B, no(R).
do_same(A, B) -> R = A =:= B, yes(R).
do_other(A, B) -> R = A =/= B, no(R).
do_lt(A, B) -> R = A < B, no(R).
do_le(A, B) -> R = A =< B, yes(R).
do_gt(A, B) -> R = A > B, no(R).
do_ge(A, B) -> R = A >= B, yes(R).
do_max(A, B) -> R = erlang:max(A, B), wide(R).
do_min(A, B) -> R = erlang:min(A, B), wide(R).
do_cmp(A, B) -> R = erts_internal:cmp_term(A, B), zero(R).
do_get(M, B) -> R = maps:get(B, M), is_one(R).
do_map_get(M, B) -> R = erlang:map_get(B, M), is_one(R).
do_find(M, B) -> R = maps:find(B, M), found(R).
do_is_key(M, B) -> R = maps:is_key(B, M), yes(R).
do_is_map_key(M, B) -> R = erlang:is_map_key(B, M), yes(R).
do_put(M, B) -> R = maps:put(B, 2, M), some(R).
do_update(M, B) -> R = maps:update(B, 2, M), some(R).
do_take(M, B) -> R = maps:take(B, M), taken(R).
do_remove(M, B) -> R = maps:remove(B, M), none(R).
do_display(B) -> R = erlang:display(B), yes(R).
yes(true) -> ok.
no(false) -> ok.
zero(0) -> ok.
is_one(1) -> ok.
wide(R) when is_integer(R) -> ok.
found({ok, 1}) -> ok.
some(M) -> N = map_size(M), is_one(N).
none(M) -> N = map_size(M), zero(N).
taken({1, M}) -> none(M).
x64(F, A, B) -> x32(F, A, B), x32(F, A, B).
x32(F, A, B) -> x16(F, A, B), x16(F, A, B).
x16(F, A, B) -> x8(F, A, B), x8(F, A, B).
x8(F, A, B) -> x4(F, A, B), x4(F, A, B).
x4(F, A, B) -> x2(F, A, B), x2(F, A, B).
x2(F, A, B) -> do(F, A, B), do(F, A, B).
