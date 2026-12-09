-module(wasm_call_protocol).
-export([main/0, reductions/0, workload/0]).
%% Exported workers keep boxed wrappers that forward to unboxed workers.
-export([build/1, depth/2, fin/2, up/1, down/1, boom/1, lazy_leaf/1]).

%% Small integers are the tagged range [-2^59, 2^59 - 1].
-define(MIN_SMALL, (-(1 bsl 59))).
-define(MAX_SMALL, ((1 bsl 59) - 1)).

main() ->
    erlang:display(workload()),
    erlang:display(boundaries()),
    erlang:display(frames()),
    erlang:display(ok).

reductions() ->
    {reductions, Before} = process_info(self(), reductions),
    _ = workload(),
    _ = boundaries(),
    {reductions, After} = process_info(self(), reductions),
    erlang:display(After - Before).

workload() ->
    Tree = build(12),
    erlang:garbage_collect(),
    {count(Tree), count(build(0)), depth(2000, 0)}.

%% build/1 is a boxed wrapper around an unboxed worker. Each recursive call
%% boxes D - 1 for the wrapper and reserves its words just before the call.
build(0) -> leaf;
build(D) -> {build(D - 1), build(D - 1)}.

count(leaf) -> 1;
count({L, R}) -> 1 + count(L) + count(R).

%% A tail-recursive worker reached through its wrapper on each step.
depth(0, Acc) -> Acc;
depth(N, Acc) -> depth(N - 1, Acc + 1).

boundaries() ->
    Values = [0, 1, -1, ?MAX_SMALL, ?MAX_SMALL + 1, ?MIN_SMALL, ?MIN_SMALL - 1,
              1 bsl 80, -(1 bsl 80), 2.5, atom, "list"],
    [{V, safe(fun() -> fin(V, []) end), safe(fun() -> up(V) end), safe(fun() -> down(V) end),
      safe(fun() -> boom(V) end)}
     || V <- Values ++ [?MAX_SMALL - 2, ?MIN_SMALL + 2]].

%% Each recursive call boxes an unboxed integer for the wrapper. A value
%% outside the small range, such as -(-2^59), must take the wrapper path.
fin(0, Acc) -> Acc;
fin(N, Acc) when is_integer(N), N > 3 -> fin(3, [N | Acc]);
fin(N, Acc) when is_integer(N), N < 0 -> fin(-N, [N | Acc]);
fin(N, Acc) when is_integer(N) -> fin(N - 1, [N | Acc]);
fin(Other, Acc) -> {other, Other, Acc}.

%% Non-tail calls box N + 1 or N - 1 for the wrapper. They cross each end of
%% the small range, where the boxed value needs a heap word.
up(N) when is_integer(N), N > ?MAX_SMALL -> {big, N};
up(N) when is_integer(N), N > ?MAX_SMALL - 8 -> {small, up(N + 1)};
up(N) when is_integer(N) -> {far, N};
up(Other) -> {other, Other}.

down(N) when is_integer(N), N < ?MIN_SMALL -> {big, N};
down(N) when is_integer(N), N < ?MIN_SMALL + 8 -> {small, down(N - 1)};
down(N) when is_integer(N) -> {far, N};
down(Other) -> {other, Other}.

%% An exception raised below several worker frames.
boom(N) when is_integer(N), N > 3 -> erlang:error({boom, N});
boom(N) when is_integer(N), N >= 0 -> {deeper, boom(N + 1)};
boom(N) when is_integer(N) -> {negative, N};
boom(Other) -> {other, Other}.

frames() ->
    Big = 1 bsl 70,
    {lazy_leaf(3), lazy_leaf(Big), safe(fun() -> lazy_leaf(nope) end),
     partial(true, 5), partial(false, 5), safe(fun() -> partial(false, oops) end),
     chain(10), safe(fun() -> chain(-1) end),
     rooted_catch(Big), allocate_after_gc(7), dyn_tail(erlang, element, [2, {a, b}])}.

%% No anchor: the frame exists only in the cold arithmetic path.
lazy_leaf(X) -> X * 3 + 1.

%% A call only on one branch. The other branch adds and returns without a frame.
partial(true, X) -> {call, id(X) + 1};
partial(false, X) -> {plain, X + 1}.

id(X) -> X.

%% A frameless tail-call chain that raises on its last step.
chain(N) when N > 0 -> chain2(N - 1);
chain(0) -> done;
chain(N) -> chain3(N).
chain2(N) -> chain(N).
chain3(N) -> erlang:error({bad_chain, N}).

%% The caller holds a live root across a frameless callee's exception.
rooted_catch(Big) ->
    Root = {Big, [Big, Big + 1]},
    Caught = safe(fun() -> lazy_leaf(Root) end),
    {Caught, Root}.

%% A collection request is served at the next allocation that checks the heap.
allocate_after_gc(N) ->
    erlang:garbage_collect(),
    seq(N, [N + (1 bsl 62)]).

seq(0, Acc) -> Acc;
seq(N, Acc) -> seq(N - 1, [N | Acc]).

%% A dynamic tail call from a frameless node.
dyn_tail(M, F, A) -> apply(M, F, A).

safe(F) ->
    try {ok, F()}
    catch Class:Reason:Stack -> {Class, Reason, frames(Stack)}
    end.

frames(Stack) ->
    [{M, F, A, line(Loc)} || {M, F, A, Loc} <- Stack, M =:= ?MODULE].

line([{line, Line} | _]) -> Line;
line([_ | Rest]) -> line(Rest);
line([]) -> none.
