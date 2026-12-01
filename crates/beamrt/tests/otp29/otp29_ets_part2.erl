-module(otp29_ets_part2).
-export([main/0]).

main() ->
    test_match_spec_compile_and_run(),
    test_match_spec_test(),
    test_chunked_select_and_reverse(),
    test_select_replace(),
    test_lookup_traversals(),
    test_rename_setopts_slot_internal(),
    test_erts_internal_ets(),
    test_halt_and_system_flags(),
    test_deep_iterative(),
    ok.

catch_err(F) ->
    try F()
    catch C:R -> {caught, C, R}
    end.

test_match_spec_compile_and_run() ->
    CM = ets:match_spec_compile([{{a, '$1'}, [{is_integer, '$1'}, {'>', '$1', 0}], [{{ok, '$1'}}]}]),
    erlang:display({compiled_ms, ets:is_compiled_ms(CM), ets:is_compiled_ms(foo), ets:is_compiled_ms(123)}),
    R1 = ets:match_spec_run_r([{a, 1}, {b, 2}, {a, -1}, {a, 3}], CM, [acc0]),
    R2 = ets:match_spec_run_r([{a, 5}], CM, tail_atom),
    BadRun = catch_err(fun() -> ets:match_spec_run_r([{a, 1}], not_compiled, []) end),
    BadComp = catch_err(fun() -> ets:match_spec_compile([{{'$1'}, [], ['$2']}]) end),
    erlang:display({ms_run_r, R1, R2, BadRun, BadComp}).

test_match_spec_test() ->
    H1 = erlang:match_spec_test({a, 42}, [{{a, '$1'}, [{is_integer, '$1'}], ['$1']}], table),
    H2 = erlang:match_spec_test({b, 42}, [{{a, '$1'}, [], ['$1']}], table),
    H3 = erlang:match_spec_test({1.5}, [{{'$1'}, [], [{{ {ceil, '$1'}, {floor, '$1'} }}]}], table),
    H4 = erlang:match_spec_test({1, 2}, [{{'$1', '$2'}, [{'andalso', true, {'>', '$2', '$1'}}], ['$1', '$2']}], table),
    H5 = erlang:match_spec_test([a, 9], [{[a, '$1'], [], [{message, '$1'}, {return_trace}]}], trace),
    {error, ErrList} = erlang:match_spec_test({1}, [{{'$1'}, [], ['$2']}], table),
    BadType = catch_err(fun() -> erlang:match_spec_test({1}, [], bogus) end),
    BadTraceTarget = catch_err(fun() -> erlang:match_spec_test({1}, [{['_'], [], [true]}], trace) end),
    erlang:display({ms_test, H1, H2, H3, H4, H5, is_list(ErrList) andalso length(ErrList) >= 1, BadType, BadTraceTarget}).

test_chunked_select_and_reverse() ->
    T = ets:new(ord_chunk, [ordered_set]),
    ets:insert(T, [{1, a}, {2, b}, {3, c}, {4, d}]),
    MS = [{{'$1', '$2'}, [], ['$1']}],
    RevAll = ets:select_reverse(T, MS),
    {S1, C1} = ets:select(T, MS, 2),
    {S1b, _} = ets:select(C1),
    {S2, C2} = ets:select(C1),
    S3 = ets:select(C2),
    {Over, OverCont} = ets:select(T, MS, 10),
    {R1, RC1} = ets:select_reverse(T, MS, 2),
    {R2, RC2} = ets:select_reverse(RC1),
    R3 = ets:select_reverse(RC2),
    {M1, MC1} = ets:match(T, {'$1', '$2'}, 2),
    {M2, MC2} = ets:match(MC1),
    M3 = ets:match(MC2),
    {MO1, MOC1} = ets:match_object(T, {'_', '_'}, 3),
    {MO2, MOC2} = ets:match_object(MOC1),
    EofChecks = {
        ets:select('$end_of_table'),
        ets:select_reverse('$end_of_table'),
        ets:match('$end_of_table'),
        ets:match_object('$end_of_table')
    },
    Empty = ets:new(empty_chunk, [set]),
    EmptySel = ets:select(Empty, [{'_', [], [true]}], 5),
    BadLim = catch_err(fun() -> ets:select(T, MS, 0) end),
    ets:delete(Empty),
    ets:delete(T),
    AfterDel = catch_err(fun() -> ets:select(C1) end),
    erlang:display({chunked, RevAll, S1, S1b, S2, S3, Over, OverCont, R1, R2, R3, M1, M2, M3, MO1, MO2, MOC2, EofChecks, EmptySel, BadLim, AfterDel}).

test_select_replace() ->
    S = ets:new(rep_set, [set]),
    ets:insert(S, [{1, a}, {2, b}]),
    N1 = ets:select_replace(S, [{{1, a}, [], [{{1, aa}}]}]),
    BadSetKey = catch_err(fun() -> ets:select_replace(S, [{{1, aa}, [], [{{1.0, bad}}]}]) end),
    L1 = ets:lookup(S, 1),
    O = ets:new(rep_ord, [ordered_set]),
    ets:insert(O, [{1, a}, {2, b}]),
    N2 = ets:select_replace(O, [{{2, '$1'}, [], [{{2, updated}}]}]),
    BadOrdKey = catch_err(fun() -> ets:select_replace(O, [{{1, a}, [], [{{1.0, bad}}]}]) end),
    L2 = ets:lookup(O, 2),
    B = ets:new(rep_bag, [bag]),
    ets:insert(B, {1, a}),
    BadBag = catch_err(fun() -> ets:select_replace(B, [{{1, a}, [], [{{1, b}}]}]) end),
    ets:delete(S), ets:delete(O), ets:delete(B),
    erlang:display({select_replace, N1, BadSetKey, L1, N2, BadOrdKey, L2, BadBag}).

test_lookup_traversals() ->
    O = ets:new(ord_lu, [ordered_set]),
    ets:insert(O, [{10, x}, {20, y}, {30, z}]),
    F = ets:first_lookup(O),
    N = ets:next_lookup(O, 10),
    L = ets:last_lookup(O),
    P = ets:prev_lookup(O, 30),
    PE = ets:prev_lookup(O, 10),
    NE = ets:next_lookup(O, 30),
    B = ets:new(bag_lu, [bag]),
    ets:insert(B, [{k, 1}, {k, 2}]),
    BF = ets:first_lookup(B),
    BN = ets:next_lookup(B, k),
    ets:delete(O), ets:delete(B),
    erlang:display({lookups, F, N, L, P, PE, NE, BF, BN}).

test_rename_setopts_slot_internal() ->
    U = ets:new(un_old, [set]),
    U2 = ets:rename(U, un_new),
    UInfo = {U2 =:= U, ets:info(U, name), ets:info(U, named_table), ets:whereis(un_new)},
    N = ets:new(nm_old, [named_table]),
    nm_new = ets:rename(N, nm_new),
    NInfo = {ets:whereis(nm_old), ets:whereis(nm_new) =/= undefined, ets:info(nm_new, name)},
    SameBad = catch_err(fun() -> ets:rename(nm_new, nm_new) end),

    true = ets:setopts(U, {heir, self(), gift}),
    Heir1 = ets:info(U, heir) =:= self(),
    true = ets:setopts(U, [{heir, none}, {protection, public}]),
    OptsAfter = {ets:info(U, heir), ets:info(U, protection)},
    BadOpt = catch_err(fun() -> ets:setopts(U, public) end),

    O = ets:new(ord_slot, [ordered_set]),
    ets:insert(O, [{1, a}, {2, b}]),
    Slots = {ets:slot(O, 0), ets:slot(O, 1), ets:slot(O, 2), catch_err(fun() -> ets:slot(O, 3) end), catch_err(fun() -> ets:slot(O, -1) end)},

    ets:insert(U, [{1, a}, {2, b}, {3, c}]),
    DelSel = ets:internal_select_delete(U, [{{2, '_'}, [], [true]}]),
    DelAll = ets:internal_delete_all(U, undefined),
    AllTabs = ets:all(),
    AllHas = {lists:member(nm_new, AllTabs), lists:member(O, AllTabs)},

    ets:delete(U), ets:delete(nm_new), ets:delete(O),
    erlang:display({mgmt, UInfo, NInfo, SameBad, Heir1, OptsAfter, BadOpt, Slots, DelSel, DelAll, AllHas}).

test_erts_internal_ets() ->
    S = ets:new(raw_t, [ordered_set, private]),
    B = binary:copy(<<7>>, 128),
    ets:insert(S, [{1, B}, {2, atom_val}]),
    K1 = erts_internal:ets_raw_first(S),
    K2 = erts_internal:ets_raw_next(S, K1),
    K3 = erts_internal:ets_raw_next(S, K2),
    [{_Id, Sz, Refc}] = erts_internal:ets_lookup_binary_info(S, 1),
    NoBin = erts_internal:ets_lookup_binary_info(S, 2),
    MissBin = erts_internal:ets_lookup_binary_info(S, 999),

    Self = self(),
    spawn(fun() ->
        Denied = catch_err(fun() -> ets:lookup(S, 2) end),
        ok = erts_internal:ets_super_user(true),
        Allowed = ets:lookup(S, 2),
        ok = erts_internal:ets_super_user(false),
        DeniedAgain = catch_err(fun() -> ets:lookup(S, 2) end),
        Self ! {su_res, Denied, Allowed, DeniedAgain}
    end),
    SuRes = receive {su_res, D1, A1, D2} -> {D1, A1, D2} after 5000 -> timeout end,
    BadSu = catch_err(fun() -> erts_internal:ets_super_user(123) end),
    ets:delete(S),
    erlang:display({erts_ets, K1, K2, K3, Sz, Refc >= 1, NoBin, MissBin, SuRes, BadSu}).

test_halt_and_system_flags() ->
    HBad = {
        catch_err(fun() -> erlang:halt(undefined) end),
        catch_err(fun() -> erlang:halt(-1) end),
        catch_err(fun() -> erlang:halt(bogus) end),
        catch_err(fun() -> erlang:halt(0, [bogus]) end),
        catch_err(fun() -> erlang:halt(0, [{flush, nope}]) end)
    },
    Orig = erlang:system_info(max_heap_size),
    Old1 = erlang:system_flag(max_heap_size, 100000),
    Cur1 = erlang:system_info(max_heap_size),
    Old2 = erlang:system_flag(max_heap_size, #{size => 200000, kill => false, error_logger => false, include_shared_binaries => true}),
    Cur2 = erlang:system_info(max_heap_size),
    Old3 = erlang:system_flag(max_heap_size, #{size => 300000}),
    Cur3 = erlang:system_info(max_heap_size),
    BadMhs = {
        catch_err(fun() -> erlang:system_flag(max_heap_size, -1) end),
        catch_err(fun() -> erlang:system_flag(max_heap_size, #{}) end),
        catch_err(fun() -> erlang:system_flag(max_heap_size, #{bogus => 1}) end),
        catch_err(fun() -> erlang:system_flag(max_heap_size, #{size => 10, kill => 1}) end)
    },
    _ = erlang:system_flag(max_heap_size, Orig),
    WS = {
        erlang:system_info({wordsize, internal}),
        erlang:system_info({wordsize, external}),
        catch_err(fun() -> erlang:system_info({wordsize, bogus}) end)
    },
    Eth = erlang:system_info(ethread_info),
    EthOk = is_list(Eth) andalso lists:keyfind("64-bit native atomics", 1, Eth) =/= false,
    erlang:display({sys, HBad, Orig =:= Old1, Cur1, Old2 =:= Cur1, Cur2, Old3 =:= Cur2, Cur3, BadMhs, WS, EthOk}).

nest_list(0, V) -> V;
nest_list(N, V) -> [nest_list(N - 1, V)].

test_deep_iterative() ->
    DeepBin = nest_list(5000, <<$a>>),
    B1 = erlang:list_to_bitstring(DeepBin),
    DeepCd = nest_list(5000, <<"ok">>),
    U1 = unicode:characters_to_binary(DeepCd),
    {match, [{0, 2}]} = re:run(DeepCd, "ok", [unicode]),
    erlang:display({deep_iter, B1, U1}).
