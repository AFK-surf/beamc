%% cutrt.sh's program for local funs: they are made (MakeFun), with none, one and three free variables, passed on, kept in a
%% frame and returned, never called: ApplyFun is another row (cutnot.erl). Nothing here needs a row that no build has but
%% MakeFun's: no term is built, no function has two calls before its last one (erlc's trim). No build has to take it yet:
%% MakeFun is not admitted. One that does take it is measured, each fun against its row in the image's table (C16).
-module(cutfun).
-export([main/0]).
-compile(no_type_opt).
main() -> with(none()).
with(F) -> last(one(F)).
last(G) -> three(G, a, b).
none() -> fun(X) -> X end.
one(A) -> fun() -> A end.
three(A, B, C) -> fun(X, Y) -> pick(A, B, C, X, Y) end.
pick(A, _, _, _, _) -> A.
