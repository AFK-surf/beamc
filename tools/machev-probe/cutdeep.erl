%% cutrt.sh's program for the roots a collection finds in memory, under --cut-switch: hold/6 keeps six lists across a call, more
%% than there are callee-saved registers, so some are in its frame, and fill/4 saves the registers that hold the others. Then
%% a builtin that allocates (info/0) is called until the heap is collected: ApplyMfaPacked.
-module(cutdeep).
-export([main/0]).
-compile(no_type_opt).
main() -> l2(info()).
l2(A) -> B = info(), l3(A, B).
l3(A, B) -> C = info(), l4(A, B, C).
l4(A, B, C) -> D = info(), l5(A, B, C, D).
l5(A, B, C, D) -> E = info(), l6(A, B, C, D, E).
l6(A, B, C, D, E) -> F = info(), hold(A, B, C, D, E, F).
hold(A, B, C, D, E, F) -> fill(info(), a, a, a), all(A, B, C, D, E, F).
all(A, _, _, _, _, _) -> A.
info() -> erlang:get_module_info(cutdeep, exports).
%% as cutheap: 63 lists
fill(L, d, d, d) -> L;
fill(L, A, B, C) -> info(), more(L, A, B, C).
more(L, d, d, C) -> fill(L, a, a, next(C));
more(L, d, B, C) -> fill(L, a, next(B), C);
more(L, A, B, C) -> fill(L, next(A), B, C).
next(a) -> b; next(b) -> c; next(c) -> d.
