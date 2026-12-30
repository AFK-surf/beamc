%% cutrt.sh's program for a full heap, under --cut-switch: fill/5 puts tuples and lists on the heap (put_tuple2, put_list) until its
%% own check for room fails and the runtime collects: GcAlloc. hold/6 keeps six terms made before across that, more than there are
%% callee-saved registers, so a collection finds some in its frame and some in registers. The terms are not constants (a literal's
%% address is refused): each is made from an argument. At the end each is taken apart: one that is not what it was matches no clause
%% (Raise). No other call here collects. No function has two calls before its last one, as in cutheap.
-module(cutalloc).
-export([main/0]).
-compile(no_type_opt).
main() -> l2(term(a)).
l2(A) -> B = term(b), l3(A, B).
l3(A, B) -> C = term(c), l4(A, B, C).
l4(A, B, C) -> D = term(d), l5(A, B, C, D).
l5(A, B, C, D) -> E = term(e), l6(A, B, C, D, E).
l6(A, B, C, D, E) -> F = term(f), hold(A, B, C, D, E, F).
hold(A, B, C, D, E, F) -> fill([], a, a, a, a), is_a(A, B, C, D, E, F).
term(A) -> [{A, [A | b]}, A].
%% 256 lists of a pair: 5 words each, on a heap that starts with 233
fill(L, d, d, d, d) -> pairs(L);
fill(L, d, d, d, D) -> fill([{D, d} | L], a, a, a, next(D));
fill(L, d, d, C, D) -> fill([{D, C} | L], a, a, next(C), D);
fill(L, d, B, C, D) -> fill([{C, B} | L], a, next(B), C, D);
fill(L, A, B, C, D) -> fill([{B, A} | L], next(A), B, C, D).
next(a) -> b; next(b) -> c; next(c) -> d.
pairs([{A, B} | L]) -> is(A, B), pairs(L);
pairs([]) -> ok.
is(A, B) when is_atom(A), is_atom(B) -> ok.
%% `_` is in the patterns since one without would be a literal
is_a([{a, [a | _]}, a | _], B, C, D, E, F) -> is_b(B, C, D, E, F).
is_b([{b, [b | _]}, b | _], C, D, E, F) -> is_c(C, D, E, F).
is_c([{c, [c | _]}, c | _], D, E, F) -> is_d(D, E, F).
is_d([{d, [d | _]}, d | _], E, F) -> is_e(E, F).
is_e([{e, [e | _]}, e | _], F) -> is_f(F).
is_f([{f, [f | _]}, f | _]) -> erlang:halt(0, []).
