%% cutrt.sh's program for the rows with a term on the heap, under --cut-switch. A builtin that allocates (info/0) is called until
%% the heap is collected, with its first list live in the caller's frame; then the stack grows under that list, and the list is
%% the argument no clause matches: ApplyMfaPacked with a collection, GrowStack, Raise. No function has two calls before its
%% last one, where erlc emits trim, which the certified build does not admit.
-module(cutheap).
-export([main/0]).
-compile(no_type_opt).
main() -> fill(info(), a, a, a).
info() -> erlang:get_module_info(cutheap, exports).
%% 63 lists
fill(L, d, d, d) -> grow(L);
fill(L, A, B, C) -> info(), more(L, A, B, C).
more(L, d, d, C) -> fill(L, a, a, next(C));
more(L, d, B, C) -> fill(L, a, next(B), C);
more(L, A, B, C) -> fill(L, next(A), B, C).
grow(L) -> deep(a, a, a, a, a), raise(L).
raise(b) -> c.
%% as cutrows: 1,024 calls that are not the last
deep(d, d, d, d, d) -> d;
deep(A, B, C, D, E) -> keep(step(A, B, C, D, E)).
step(d, d, d, d, E) -> deep(a, a, a, a, next(E));
step(d, d, d, D, E) -> deep(a, a, a, next(D), E);
step(d, d, C, D, E) -> deep(a, a, next(C), D, E);
step(d, B, C, D, E) -> deep(a, next(B), C, D, E);
step(A, B, C, D, E) -> deep(next(A), B, C, D, E).
next(a) -> b; next(b) -> c; next(c) -> d.
keep(X) -> X.
