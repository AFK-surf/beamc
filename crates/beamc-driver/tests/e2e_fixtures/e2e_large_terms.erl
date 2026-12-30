%% Comparisons of large terms, and maps with large keys, as compiled code does them itself: in a guard, for
%% a value, in a pattern, in a map expression. What the caller has besides is there after each.
-module(e2e_large_terms).
-export([main/0, calls/0, up_to/3, maps_with/1, short/1]).

main() ->
    show([{Large, Terms, Name, Call} || {Large, Terms} <- terms(), {Name, Call} <- calls()], 1).

show([], _) -> ok;
show([{Large, Terms, Name, Call} | More], N) ->
    erlang:display({Name, Large, answers(Call, Terms, N)}),
    show(More, N + 1).

%% Two that are equal, one that differs from them at its end, and one that does in 1 and 1.0 only.
terms() ->
    [{small, made(3)}, {large, made(200000)}, {wide, [list_to_tuple(T) || T <- made(200000)]},
     {in_maps, [#{T => 1, [a] => T} || T <- made(100000)]},
     {keys, [maps:from_list([{{K, T}, K} || K <- up_to(40, [], 1)]) || T <- made(3000)]}].

made(N) ->
    [up_to(N, [last], 1), up_to(N, [last], 1), up_to(N, [more], 1), up_to(N, [last], 1.0)].

up_to(1, List, First) -> [First | List];
up_to(N, List, First) -> up_to(N - 1, [N | List], First).

%% A small map that has the term, and a tree that does.
maps_with(A) ->
    {#{A => 1, x => 2}, maps:from_list([{A, 100}, {[A], 101} | [{{K, a}, K} || K <- up_to(40, [], 1)]])}.

calls() ->
    [{guard, fun guard/4}, {value, fun value/4}, {order, fun order/4}, {pattern, fun pattern/4}, {member, fun member/4},
     {put, fun put_new/4}, {update, fun update/4}, {many, fun many/4}, {remove, fun remove/4}, {last, fun last/4}].

%% Each with another number, which is all that is known of what is kept.
answers(Call, [A, B, C, D], N) ->
    [short(Call(X, Y, maps_with(X), N * 100 + I)) || {X, Y, I} <- [{A, A, 1}, {A, B, 2}, {A, C, 3}, {C, A, 4}, {A, D, 5}, {D, B, 6}]].

%% (The terms themselves are too long to show.)
short({Answer, Kept}) -> {short(Answer), Kept};
short(Map) when is_map(Map) -> {map, map_size(Map), sum([V || V <- maps:values(Map), is_integer(V)])};
short(Answer) -> Answer.

sum([]) -> 0;
sum([N | More]) -> N + sum(More).

%% Of every kind that is kept in its own way: a number, a term, a float.
kept(N) -> {N + 1, <<N:32>>, N / 2}.

guard(A, B, _, N) ->
    {Next, Bin, Half} = kept(N),
    Answer = if A =:= B, A == B -> same; A == B -> equal; A < B -> less; true -> greater end,
    {Answer, {N, Next + 1, Bin, Half + 1.0}}.

value(A, B, _, N) ->
    {Next, Bin, Half} = kept(N),
    {[A == B, A /= B, A =:= B, A =/= B], {N, Next + 1, Bin, Half + 1.0}}.

order(A, B, _, N) ->
    {Next, Bin, Half} = kept(N),
    {[A < B, A > B, A =< B, A >= B, max(A, B) =:= A, min(A, B) =:= A], {N, Next + 1, Bin, Half + 1.0}}.

pattern(_, B, {Map, _}, N) ->
    {Next, Bin, Half} = kept(N),
    Answer = case Map of
        #{B := V, x := W} -> [V, W];
        #{x := W} -> [none, W]
    end,
    {Answer, {N, Next + 1, Bin, Half + 1.0}}.

member(_, B, {Map, _}, N) ->
    {Next, Bin, Half} = kept(N),
    Answer = [is_map_key(B, Map), maps:get(B, Map, none), maps:find(B, Map),
              if is_map_key(B, Map) -> there; true -> not_there end,
              try map_get(B, Map) catch error:{badkey, _} -> badkey end],
    {Answer, {N, Next + 1, Bin, Half + 1.0}}.

put_new(_, B, {Map, _}, N) ->
    {Next, Bin, Half} = kept(N),
    {Map#{B => 3}, {N, Next + 1, Bin, Half + 1.0}}.

update(_, B, {Map, _}, N) ->
    {Next, Bin, Half} = kept(N),
    Answer = try Map#{B := 3} catch error:{badkey, _} -> badkey end,
    {Answer, {N, Next + 1, Bin, Half + 1.0}}.

%% More than one key at once, in a tree.
many(_, B, {_, Tree}, N) ->
    {Next, Bin, Half} = kept(N),
    {Tree#{[B] => 201, B => N, {3, a} => 300}, {N, Next + 1, Bin, Half + 1.0}}.

remove(_, B, {Map, Tree}, N) ->
    {Next, Bin, Half} = kept(N),
    {{short(maps:remove(B, Map)), short(maps:remove(B, Tree))}, {N, Next + 1, Bin, Half + 1.0}}.

last(A, B, _, _) -> A =:= B.
