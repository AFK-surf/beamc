-module(e2e_cmp_thunk).
-export([main/0]).

opaque(X) ->
    put(cmp_opaque, X),
    get(cmp_opaque).

eq_exact(A, B) -> opaque(A) =:= opaque(B).
eq_arith(A, B) -> opaque(A) == opaque(B).
lt(A, B) -> opaque(A) < opaque(B).

make_bytes(0, Acc) -> list_to_binary(Acc);
make_bytes(N, Acc) -> make_bytes(N - 1, [(N * 37 + 11) band 255 | Acc]).

flip_last(Bin) ->
    Sz = byte_size(Bin) - 1,
    <<Prefix:Sz/binary, Last:8>> = Bin,
    <<Prefix/binary, (Last bxor 1):8>>.

make_map_asc(0, M) -> M;
make_map_asc(N, M) -> make_map_asc(N - 1, M#{N => N * 3}).

make_map_desc(N, Max, M) when N > Max -> M;
make_map_desc(N, Max, M) -> make_map_desc(N + 1, Max, M#{N => N * 3}).

main() ->
    %% 1. Local refs: equal, unequal, alias-capable ref, receive scan
    R1 = make_ref(),
    R2 = make_ref(),
    A1 = alias(),
    A2 = alias(),
    self() ! {R2, wrong},
    self() ! {R1, right},
    RecvRes = receive {R1, V} -> V end,
    receive {R2, wrong} -> ok end,
    erlang:display({refs, eq_exact(R1, R1), eq_exact(R1, R2), eq_exact(A1, A1), eq_exact(A1, A2), RecvRes}),

    %% 2. External ref via ETF (NEWER_REFERENCE_EXT = 90) vs local ref
    ExtRefBin = <<131, 90, 0, 3, 100, 0, 11, "a@127.0.0.1", 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 8, 0, 0, 0, 9>>,
    ER1 = binary_to_term(ExtRefBin),
    ER2 = binary_to_term(ExtRefBin),
    ExtRefBin2 = <<131, 90, 0, 3, 100, 0, 11, "a@127.0.0.1", 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 8, 0, 0, 0, 10>>,
    ER3 = binary_to_term(ExtRefBin2),
    erlang:display({ext_refs, eq_exact(ER1, ER2), eq_exact(ER1, ER3), eq_exact(R1, ER1), eq_exact(ER1, R1)}),

    %% 3. Floats: -0.0 =:= +0.0 (false) vs -0.0 == +0.0 (true), 1 =:= 1.0 vs 1 == 1.0
    PosZero = opaque(0.0),
    NegZero = opaque(-0.0),
    erlang:display({zeros, eq_exact(PosZero, NegZero), eq_arith(PosZero, NegZero), eq_exact(NegZero, NegZero), eq_exact(1, 1.0), eq_arith(1, 1.0)}),

    %% 4. HeapBin vs RefcBin vs SubBin with identical bytes
    Big = make_bytes(100, []),
    Sub16 = binary:part(Big, 10, 16),
    Heap16 = binary:copy(Sub16),
    Heap16Diff = flip_last(Heap16),
    SubBig = binary:part(Big, 0, 100),
    Heap0 = binary:copy(<<>>),
    Sub0 = binary:part(Big, 5, 0),
    erlang:display({bin_kinds, eq_exact(Heap16, Sub16), eq_exact(Sub16, Heap16), eq_exact(Heap16, Heap16Diff), eq_exact(Big, SubBig), eq_exact(Heap0, Sub0)}),

    %% 5. Byte-aligned HeapBin lengths across 1..64 boundaries
    Lens = [1, 7, 8, 9, 15, 16, 17, 32, 64],
    BinChecks = [begin
        B1 = make_bytes(L, []),
        B2 = binary:copy(B1),
        B3 = flip_last(B1),
        {eq_exact(B1, B2), eq_exact(B1, B3), eq_exact(B1, <<B1/binary, 0>>)}
    end || L <- Lens],
    erlang:display({heap_lens, BinChecks}),

    %% 6. Non-byte-aligned bitstrings
    BS1 = opaque(<<5:3>>),
    BS2 = opaque(<<5:3>>),
    BS3 = opaque(<<6:3>>),
    BS4 = opaque(<<1:1>>),
    BS5 = opaque(<<1:2>>),
    erlang:display({bits, eq_exact(BS1, BS2), eq_exact(BS1, BS3), eq_exact(BS4, BS5)}),

    %% 7. Maps (flatmap vs HAMT and insertion order)
    MFlat1 = make_map_asc(8, #{}),
    MFlat2 = make_map_desc(1, 8, #{}),
    MHamt1 = make_map_asc(40, #{}),
    MHamt2 = make_map_desc(1, 40, #{}),
    MHamt3 = MHamt2#{20 => 999},
    erlang:display({maps, eq_exact(MFlat1, MFlat2), eq_exact(MHamt1, MHamt2), eq_exact(MHamt1, MHamt3), eq_exact(MFlat1, MHamt1)}),

    %% 8. Tuples (same/different arity, immediate/boxed elements)
    P = self(),
    erlang:display({tuples,
        eq_exact({a, 1}, {a, 1}),
        eq_exact({a, 1}, {a, 2}),
        eq_exact({a, 1}, {b, 1}),
        eq_exact({a, 1}, {a, 1, 2}),
        eq_exact({P, 1}, {P, 1}),
        eq_exact({R1, 1}, {R1, 1}),
        eq_exact({R1, 1}, {R2, 1})
    }),

    %% 9. Bignums and exact=0 ordering
    Big1 = opaque(1 bsl 100),
    Big2 = opaque((1 bsl 100) + 0),
    Big3 = opaque((1 bsl 100) + 1),
    erlang:display({bignums, eq_exact(Big1, Big2), eq_exact(Big1, Big3), lt(Big1, Big3), lt(Heap16, Big)}),
    ok.
