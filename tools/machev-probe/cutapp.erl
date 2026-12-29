%% cutrt.sh's program for calling funs (ApplyFun, admitted on the cut route by #2532): makes local closures with
%% none, one and three free variables (MakeFun), calls them with CallFun and tail-calls one. Each call is checked by
%% C17 against the image's local fun table.
-module(cutapp).
-export([main/0]).
-compile(no_type_opt).
main() -> with(none()).
with(F) -> last(one(F), F).
last(G, F) -> done(G, call1(F, a), three(G, a, b)).
done(G, a, H) -> tail(G, H).
tail(G, H) -> call2(H, call0(G), b).
call0(F) -> F().
call1(F, X) -> F(X).
call2(F, X, Y) -> F(X, Y).
none() -> fun(X) -> X end.
one(A) -> fun() -> A end.
three(A, B, C) -> fun(X, Y) -> pick(A, B, C, X, Y) end.
pick(A, _, _, _, _) -> A.
