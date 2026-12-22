%% `erts_debug:copy_shared(Term, true)` copies compiled literals too. A literal map keeps the key
%% order it has in the .beam file, and its copy has to work as any other map (OTP 29.1.2). The
%% .beam is made by e2e_copy_shared_literals.escript, which stores the maps' keys in reverse.
-module(e2e_copy_shared_literals).
-export([main/0, id/1]).

ints() ->
    #{1 => a, 2 => b, 3 => c, 4 => d, 5 => e, 6 => f, 7 => g, 8 => h, 9 => i, 10 => j,
      11 => k, 12 => l, 13 => m, 14 => n, 15 => o, 16 => p, 17 => q, 18 => r, 19 => s, 20 => t,
      21 => u, 22 => v, 23 => w, 24 => x, 25 => y, 26 => z, 27 => aa, 28 => bb, 29 => cc, 30 => dd,
      31 => ee, 32 => ff, 33 => gg, 34 => hh, 35 => ii, 36 => jj, 37 => kk, 38 => ll, 39 => mm, 40 => nn}.
twenty() ->
    #{1 => a, 2 => b, 3 => c, 4 => d, 5 => e, 6 => f, 7 => g, 8 => h, 9 => i, 10 => j,
      11 => k, 12 => l, 13 => m, 14 => n, 15 => o, 16 => p, 17 => q, 18 => r, 19 => s, 20 => t}.
atoms() -> #{zz_c => 1, zz_a => 2, zz_b => #{zz_f => [3], zz_d => 4, zz_e => {5}}}.

id(X) -> X.

seq(N, N) -> [N];
seq(M, N) -> [M | seq(M + 1, N)].

%% An update of the literal itself makes a map on the heap too.
updates(Built) ->
    New = id(new), Seven = id(7), Two = id(2), A = id(zz_a),
    [erlang:display({Name, [K || K <- seq(1, 20), maps:find(K, M) =:= error], M =:= maps:from_list(maps:to_list(M))})
     || {Name, M} <- [{exact, (?MODULE:id(twenty()))#{7 := New}}, {assoc, (?MODULE:id(twenty()))#{Seven => New}},
                      {put, maps:put(Seven, New, ?MODULE:id(twenty()))}, {update, maps:update(Seven, New, ?MODULE:id(twenty()))},
                      {two_keys, (?MODULE:id(twenty()))#{7 := New, 8 := New}}, {added, (?MODULE:id(twenty()))#{21 => New}},
                      {removed, maps:put(3, New, maps:remove(3, ?MODULE:id(twenty())))}]],
    [erlang:display({Name, M =:= Built, M == Built, M < Built, maps:merge(M, Built) =:= Built})
     || {Name, M} <- [{atoms_exact, (?MODULE:id(atoms()))#{zz_a := Two}}, {atoms_assoc, (?MODULE:id(atoms()))#{A => Two}},
                      {atoms_put, maps:put(A, Two, maps:put(A, New, ?MODULE:id(atoms())))}]].

main() ->
    Ints = erts_debug:copy_shared(ints(), true),
    erlang:display({missing, [K || K <- seq(1, 40), not is_map_key(K, Ints)]}),
    Twenty = erts_debug:copy_shared(twenty(), true),
    erlang:display({missing_of_twenty, [K || K <- seq(1, 20), not is_map_key(K, Twenty)], [K || K <- seq(1, 20), maps:find(K, Twenty) =:= error]}),
    erlang:display({twenty, map_size(Twenty#{7 := new}), maps:get(7, Twenty#{7 := new}), map_size(Twenty#{21 => new}), Twenty =:= maps:from_list(maps:to_list(twenty()))}),
    erlang:display({ints, map_size(Ints), Ints =:= ints(), Ints =:= maps:from_list(maps:to_list(ints()))}),
    erlang:display({update, map_size(Ints#{20 := new}), maps:get(20, Ints#{20 := new}), map_size(maps:remove(7, Ints))}),
    Atoms = erts_debug:copy_shared(atoms(), true),
    Built = maps:from_list([{zz_a, 2}, {zz_c, 1}, {zz_b, maps:from_list([{zz_e, {5}}, {zz_d, 4}, {zz_f, [3]}])}]),
    erlang:display({atoms, Atoms =:= atoms(), Atoms =:= Built, Atoms == Built, Atoms < Built, maps:merge(Atoms, Built) =:= Built}),
    %% With room on the heap, so that the update's fast path is taken.
    {_, Ref} = spawn_opt(fun() -> updates(Built) end, [monitor, {min_heap_size, 20000}]),
    receive {'DOWN', Ref, _, _, normal} -> ok end,
    erlang:display({inside, element(1, erts_debug:copy_shared({ints()}, true)) =:= Ints}),
    erlang:display({unshared, erts_debug:copy_shared(ints(), false) =:= Ints}).
