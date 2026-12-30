%% `setelement/3`, `insert_element/3` and `delete_element/2` of tuples that take more than one turn to
%% copy, from every kind of call: with something left to do after it, as the last one of a function, and
%% of a name only the running program knows.
-module(e2e_wide_tuples).
-export([main/0]).

main() ->
    ticks = ets:new(ticks, [named_table, public]),
    true = ets:insert(ticks, {n, 0}),
    Ticker = spawn(fun tick/0),
    [sizes(Name, Call) || {Name, Call} <- calls()],
    [erlang:display({Name, turns(Call)}) || {Name, Call} <- calls()],
    erlang:display({fails, [catch_badarg(Call) || {_, Call} <- calls()]}),
    exit(Ticker, kill).

tick() ->
    ets:update_counter(ticks, n, 1),
    erlang:yield(),
    tick().

ticks() -> ets:lookup_element(ticks, n, 2).

calls() ->
    [{body_set, fun(set, I, T) -> body_set(I, T, [new]); (_, _, _) -> none end},
     {body_insert, fun(insert, I, T) -> body_insert(I, T, [new]); (_, _, _) -> none end},
     {body_delete, fun(delete, I, T) -> body_delete(I, T); (_, _, _) -> none end},
     {tail, fun(set, I, T) -> tail_set(I, T, [new]);
               (insert, I, T) -> tail_insert(I, T, [new]);
               (delete, I, T) -> tail_delete(I, T) end},
     {by_name, fun(set, I, T) -> by_name(setelement, [I, T, [new]]);
                  (insert, I, T) -> by_name(insert_element, [I, T, [new]]);
                  (delete, I, T) -> by_name(delete_element, [I, T]) end}].

%% What is kept over the call is made here, and looked at after it.
body_set(I, T, New) ->
    Kept = kept(I),
    Made = setelement(I, T, New),
    true = Kept =:= kept(I),
    Made.

body_insert(I, T, New) ->
    Kept = kept(I),
    Made = erlang:insert_element(I, T, New),
    true = Kept =:= kept(I),
    Made.

body_delete(I, T) ->
    Kept = kept(I),
    Made = erlang:delete_element(I, T),
    true = Kept =:= kept(I),
    Made.

kept(I) -> [{I, K, <<I:32, K:32>>} || K <- [1, 2, 3]].

tail_set(I, T, New) -> setelement(I, T, New).
tail_insert(I, T, New) -> erlang:insert_element(I, T, New).
tail_delete(I, T) -> erlang:delete_element(I, T).

by_name(F, Args) -> apply(erlang, F, Args).

%% The first, a middle and the last place, on both sides of the width above which it takes turns.
sizes(Name, Call) ->
    [begin
         List = up_to(Size, []),
         Tuple = list_to_tuple(List),
         [check(Name, Call, What, I, Tuple, List) || What <- [set, insert, delete], I <- [1, Size div 2, Size]],
         check(Name, Call, insert, Size + 1, Tuple, List)
     end || Size <- [255, 256, 257, 200000]],
    erlang:display({Name, right}).

check(Name, Call, What, I, Tuple, List) ->
    case Call(What, I, Tuple) of
        none -> ok;
        Made ->
            true = erlang:garbage_collect(),
            {Before, After} = split(I - 1, List, []),
            Right = lists:reverse(Before, case What of
                set -> [[new] | tl(After)];
                insert -> [[new] | After];
                delete -> tl(After)
            end),
            case tuple_to_list(Made) of
                Right -> ok;
                _ -> erlang:display({Name, What, I, tuple_size(Tuple), wrong})
            end
    end.

up_to(0, List) -> List;
up_to(N, List) -> up_to(N - 1, [N | List]).

split(0, After, Before) -> {Before, After};
split(N, [E | After], Before) -> split(N - 1, After, [E | Before]).

%% Whether others ran during a call that begins with a turn of its own: with one scheduler they only
%% do if it gives that up.
turns(Call) ->
    Small = list_to_tuple(up_to(200, [])),
    Wide = list_to_tuple(up_to(1000000, [])),
    [case Call(What, 1, Small) of
         none -> none;
         _ -> {during(Call, What, Small), during(Call, What, Wide)}
     end || What <- [set, insert, delete]].

during(Call, What, Tuple) ->
    erlang:yield(),
    Before = ticks(),
    _ = Call(What, 1, Tuple),
    ticks() - Before > 1.

catch_badarg(Call) ->
    Wide = list_to_tuple(up_to(300, [])),
    [try Call(What, I, Wide) of none -> none; T -> tuple_size(T) catch error:badarg -> badarg end
     || What <- [set, insert, delete], I <- [0, 301, 302]].
