-module(wasm_exact_eq).
-export([main/0, id/1, items/0]).

%% Exact (in)equality of every pair of terms in a list. The terms cover each
%% primary tag: immediates (smalls, atoms, nil, a local pid), lists and boxed
%% terms (floats, bignums, tuples, binaries, maps, references, funs).
%%
%% Each twin is a pair of equal terms built by two remote calls of items/0
%% from values that pass through the remote call `?MODULE:id/1`, so the
%% compiler can neither fold them into literals nor share one construction.
%% Their words differ, so only the runtime can find them equal. main/0 fails
%% unless each twin is =:= and, by `erts_debug:same/2`, two objects.
main() ->
    Twins = twins(),
    [{$=, false} = {row(A, B), erts_debug:same(A, B)} || {A, B} <- Twins],
    erlang:display(length(Twins)),
    Terms = [T || {A, B} <- Twins, T <- [A, B]] ++ others(),
    erlang:display([[row(A, B) || B <- Terms] || A <- Terms]),
    erlang:display([[differ(A, B) || B <- Terms] || A <- Terms]),
    erlang:display(count(Terms, Terms, 0)).

id(X) -> X.

twins() ->
    zip(?MODULE:items(), ?MODULE:items()).

zip([A | As], [B | Bs]) -> [{A, B} | zip(As, Bs)];
zip([], []) -> [].

%% Fresh terms on each call.
items() ->
    One = ?MODULE:id(1),
    A = ?MODULE:id(a),
    [float(One), -float(One), One bsl 70, One bsl 59, -(One bsl 70),
     [One], [One | One], [A, $b], {A}, {One, [One], {A}},
     <<One>>, #{A => One}].

others() ->
    One = ?MODULE:id(1),
    [One, One + 1, -5, (One bsl 59) - 1, a, b, [], self(), 0.0, -0.0,
     {}, <<>>, #{}, make_ref(), fun lists:reverse/1, fun lists:reverse/1].

%% "=" for =:=, "/" for =/=, "-" for neither.
row(A, B) when A =:= B -> $=;
row(A, B) when A =/= B -> $/;
row(_, _) -> $-.

differ(A, B) when A =/= B -> $/;
differ(_, _) -> $=.

%% Counts the equal pairs in a loop.
count([], _, N) -> N;
count([A | As], Bs, N) -> count(As, Bs, equal(A, Bs, N)).

equal(_, [], N) -> N;
equal(A, [B | Bs], N) when A =:= B -> equal(A, Bs, N + 1);
equal(A, [_ | Bs], N) -> equal(A, Bs, N).
