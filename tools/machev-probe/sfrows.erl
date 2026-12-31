-module(sfrows).
-export([main/0, loop/2, id/1, bifcmp_rows/0, csr_caller/2, csr_callee/2, spec_arith/0, fun_rows/0, etf_tags/0,
         xextra_rows/0, mfa_rows/0, unwrap_rows/0, uw17/17, arg_rows/0, ref_port_rows/0, entity_rows/0, ref_gc/1, kind_rows/0, kind_gc/7, proc_rows/1, proc_gc/2, both/2, stack_exit_rows/0, deep/1, relocfn_outer/1, relocfn_inner/2, exit_victim/2, self_exit_victim/1, bs_match_rows/0,
         cmp_eq_tail/2, cmp_ne_tail/2, maps_put_tail/3]).
-compile(nowarn_deprecated_catch).
-record #kinds{held, at}.
%% Exercises the five MachEv rows: yield (a long loop), raise (throw / error / exit caught),
%% applyMfaPacked (erlang:apply to a BIF and to an export), bifDirect, grow (deep recursion).
%% C9 (the result is a FullRepr): module_info/0 (erlang:get_module_info/1, a list holding
%% {md5, <<...>>}, a binary inside a cell), the md5 alone (a binary at the top), and the same
%% through erlang:apply.
%% C10 (R-GC-CSR): csr_caller keeps boxed terms live across a call to csr_callee, which keeps its
%% own terms live across collections (allocation pressure: a minor collection moves the caller's
%% young terms), so a caller root sits in a CSR the callee saved, and the collection moves it.
main() ->
    N = loop(3000000, 0),
    T = (catch throw(sf_throw)),
    E = (catch erlang:error(sf_error)),
    X = (catch exit(sf_exit)),
    A = erlang:apply(erlang, element, [1, {a, b}]),
    L = erlang:apply(?MODULE, loop, [10, 0]),
    D = depth(20000),
    M = (catch begin {ok, _} = id(error) end),
    C = (catch case id(zz) of yy -> 1 end),
    F = (catch fc(id(nope))),
    MI = length(?MODULE:module_info()),
    MD = byte_size(erlang:get_module_info(?MODULE, md5)),
    MA = length(erlang:apply(erlang, get_module_info, [?MODULE])),
    map_rows(),
    WF = map_wf_rows(),
    G = csr_caller(id(7), 40),
    SA = spec_arith(),
    FR = fun_rows(),
    RF = relocfn_rows(),
    EX = exit_rows(),
    RP = ref_port_rows(),
    KR = kind_rows(),
    PR = proc_rows(id(5)),
    LX = live_x_rows(id(5)),
    EN = entity_rows(),
    MR = mfa_rows(),
    XC = exc_rows(),
    UW = unwrap_rows(),
    BC = bifcmp_rows(),
    BD = bif_direct_rows(),
    AR = arg_rows(),
    SX = stack_exit_rows(),
    BM = bs_match_rows(),
    etf_tags(),
    erlang:display({N, T, element(1, E), X, A, L, D, element(1, M), element(1, C), element(1, F), MI, MD, MA, G, SA, FR, RF, EX, RP, KR, PR, LX, EN, MR, XC, UW, BC, BD, AR, SX, WF, BM}),
    %% ROW-UNPROBED-NIF-ERROR-1: erlang:nif_error/1 (admitted, #1910) under the probe, through
    %% erlang:apply/3 (ApplyMfaPacked's builtin branch) with Reason an atom, a 200,000-element list
    %% and {Fun, Pid}; try without the stacktrace (its error_info map has no FullRepr)
    erlang:display({nif_error, nif_error_rows()}),
    %% ROW-UNPROBED-HALT-2: erlang:halt/2 under the probe, an illegal status (badarg, the call
    %% returns raised) and then a legal one, which ends the instance (status 0, so run.sh's run of
    %% the executable still succeeds)
    %% (try without the stacktrace: a catch would build one, whose error_info map has no FullRepr)
    erlang:display({halt_badarg, try erlang:halt(id(not_a_status), []) catch error:R -> R end}),
    erlang:halt(id(0), []).
value(K, M) -> case M of #{K := V} -> V; _ -> none end.
%% C9 maps (FullRepr.flatMap / .hamtMap): maps:from_list/1 returns a flat map of 3 keys (a binary
%% and a list among the values) and a HAMT map of 40 keys (more than 32), list_to_tuple/1 (bifDirect)
%% holds both inside a cell; run.sh stops with a probe error unless both kinds were accepted
map_rows() ->
    F = maps:from_list(id([{a, 1}, {b, <<"bin">>}, {c, [x]}])),
    H = maps:from_list(id([{K, {K}} || K <- seq(40)])),
    %% boxed keys (a binary, a sub-binary, a tuple, a float, a list, a bignum): `ks.Nodup` compared
    %% by value (probe.py key_canon)
    <<_, Sub:3/binary, _/binary>> = id(<<"xabdx">>),
    %% an atom looked up in a map not known before: beamrt_flatmap_get1_thunk (aprobe.py)
    {1, none} = {value(id(a), F), value(id(z), F)},
    B = maps:from_list(id([{<<"abc">>, 1}, {Sub, 2}, {{k, 1}, 3}, {1.5, 4}, {[a, b], 5}, {1 bsl 70, 6}])),
    T = list_to_tuple(id([F, H, B])),
    erlang:display({map_rows, map_size(F), map_size(H), map_size(B), tuple_size(T)}).
%% C32 (U-RT-MAP, `MapWF`): flat and HAMT maps as arguments of admitted builtins (display/1 direct,
%% nif_error/1 and exit/1 through erlang:apply/3), built by every way beamrt has: from a list, by
%% insertion across the 32-key limit and removal back under it, by merge and update; keys of every
%% order class (integers small and big, floats, atoms, references, pids, tuples, lists, binaries, a
%% sub-binary, a bitstring); compiled literals, one over 32 keys (kept flat, in source order)
map_wf_rows() ->
    <<_, Sub:3/binary, _/binary>> = id(<<"xabdx">>),
    Keys = [0, -1, 7, 1 bsl 70, -(1 bsl 70), 1 bsl 59, 1.0, -0.0, 0.0, 2.5, a, zebra, 'Upper', [], make_ref(), self(),
            {}, {a}, {a, 1}, {a, 1.0}, {b, [c]}, [a, b], [a | b], "str", <<>>, <<"abc">>, Sub, <<1:3>>,
            id(list_to_binary(lists_seq(1, 100)))],
    Mixed = maps:from_list(id([{K, x} || K <- Keys])),
    MixedBig = maps:merge(Mixed, maps:from_list(id([{{K, K}, K} || K <- seq(60)]))),
    Grown = grow(seq(200), #{}),
    Shrunk = shrink(seq(180), Grown),
    Edge = maps:put(id(33), y, maps:from_list(id([{K, y} || K <- seq(32)]))),
    Updated = Grown#{id(5) := new, id({new}) => key},
    Lit = id(#{z => 1, a => 2, <<"b">> => 3, 1 => 4}),
    LitBig = id(#{40 => a, 39 => a, 38 => a, 37 => a, 36 => a, 35 => a, 34 => a, 33 => a, 32 => a, 31 => a,
                  30 => a, 29 => a, 28 => a, 27 => a, 26 => a, 25 => a, 24 => a, 23 => a, 22 => a, 21 => a,
                  20 => a, 19 => a, 18 => a, 17 => a, 16 => a, 15 => a, 14 => a, 13 => a, 12 => a, 11 => a,
                  10 => a, 9 => a, 8 => a, 7 => a, 6 => a, 5 => a, 4 => a, 3 => a, 2 => a, 1 => a}),
    %% a key atom created at run time, between two the program's table names: undecided, a probe
    %% error at an admitted row, unless probe.py read its name
    AtRun = maps:from_list(id([{a, 1}, {list_to_atom("c32_at_run_time_" ++ integer_to_list(map_size(Grown))), 2}, {zebra, 3}])),
    Ms = [#{}, Mixed, MixedBig, Grown, Shrunk, Edge, Updated, Lit, LitBig, AtRun, maps:remove(id(33), Edge)],
    %% operands of beamrt_bif_cmp, which reads both maps
    _ = [cmpb(id(A), id(B)) || {A, B} <- [{Mixed, Shrunk}, {MixedBig, Grown}, {Grown, Updated}, {Lit, Edge}]],
    %% C29: two maps of one size, flat and HAMT: one value built in another order (=:= and ==), a
    %% value changed, a key changed, 1 against 1.0 as a key and as a value (no map inside a key: C29
    %% and C9 leave such an operand undecided, keycanon.py; test_c29_check.py compares two)
    Flat = maps:from_list(id([{K, {K}} || K <- seq(12)])), Hamt = maps:from_list(id([{K, {K}} || K <- seq(200)])),
    [{exact, same}, {exact, same}] = [{cmpb(id(A), id(B)), eqb(id(A), id(B))} || {A, B} <- [{Flat, regrow(12)}, {Hamt, regrow(200)}]],
    _ = [cmpb(id(A), id(B)) || {A, B} <- [{Flat, Flat#{id(7) := x}}, {Hamt, Hamt#{id(70) := x}},
             {Flat, (maps:remove(id(7), Flat))#{id(70) => {7}}}, {Hamt, (maps:remove(id(70), Hamt))#{id(700) => {70}}},
             {#{a => id(1)}, #{a => id(1.0)}}, {#{id(1) => a}, #{id(1.0) => a}}]],
    %% the control for terms the probe cannot decide: a map as a key, to a builtin that is not admitted
    _ = erlang:phash2(id(#{id(#{}) => 1, a => 2})),
    [begin
         erlang:display({map_wf, map_size(M)}),
         true = erlang:display([M]),
         M = try erlang:apply(erlang, nif_error, [M]) catch error:R -> R end,
         M = try erlang:apply(erlang, exit, [M]) catch exit:X -> X end,
         M = try throw(M) catch throw:Y -> Y end,
         %% the reason of a CallRt Raise, which compiled code calls when the handler is in another function
         M = try unmatched(M) catch error:{badmatch, Z} -> Z end,
         map_size(M)
     end || M <- Ms].
unmatched(M) -> {ok, X} = id(M), X.
%% the keys 1..N bound to {K}, put one at a time from the largest down, over a map one key larger
regrow(N) -> maps:remove(id(N + 1), regrow(N + 1, #{})).
regrow(0, M) -> M;
regrow(K, M) -> regrow(K - 1, M#{K => {K}}).
eqb(A, B) when A == B -> same;
eqb(_, _) -> differ.
grow([], M) -> M;
grow([K | Ks], M) -> grow(Ks, maps:put(K, {K}, M)).
shrink([], M) -> M;
shrink([K | Ks], M) -> shrink(Ks, maps:remove(K, M)).
seq(0) -> [];
seq(N) -> [N | seq(N - 1)].
%% C28 (R-RT-NC-VIEW): term comparisons the compiler sends to beamrt_bif_cmp (the B_BIFCMP
%% barrier, a non-collecting row): boxed operands of =:=, ==, < and >, among them a refc binary
%% (over 64 bytes, so the MSO list holds it during the call) and a float against an integer
bifcmp_rows() ->
    Big = id(list_to_binary(lists_seq(1, 200))),
    T1 = id({a, [1, 2], <<"xy">>, Big}),
    T2 = id({a, [1, 3], <<"xy">>, Big}),
    %% in guards (branches), where the compiler calls beamrt_bif_cmp; in a value context the
    %% comparison is the erlang:'=:='/2 BIF (bifDirect) instead
    R1 = [cmpb(id(T1), id(T2)), cmpb(id(T1), id(T1)), cmpb(id(T2), id(T1)), cmpb(id([1, 2.0]), id([1, 2])),
          cmpb(id(Big), id(list_to_binary(binary_to_list(Big)))), cmpb(id({1.5}), id({2}))],
    %% a refc binary promoted by two collections, so its cell is on heap.old_mso during the
    %% comparison; and a message with two refc binaries left queued in the mailbox, so its
    %% fragment, and that fragment's MSO (a boxed Vec past one entry), are in the view
    Old = id(list_to_binary(lists_seq(1, 150))),
    erlang:garbage_collect(),
    erlang:garbage_collect(),
    B2 = id(list_to_binary(lists_seq(2, 130))),
    B3 = id(list_to_binary(lists_seq(3, 140))),
    %% sent by another process (a send to self goes straight to the heap, no fragment), and
    %% waited for by the queue length, not by a receive that would scan, and attach, it
    Me = self(),
    spawn(fun() -> Me ! {sf_queued, B2, B3} end),
    wait_queued(),
    R2 = [cmpb(id({Old, T1}), id({Old, T2})), cmpb(id(Old), id(B2)), cmpb(id({B2}), id({B3}))],
    Q = receive {sf_queued, Q2, Q3} -> byte_size(Q2) + byte_size(Q3) end,
    %% C29 (U-RT-BIFCMP): the result word against compareTerm / exactEq on the decoded operands,
    %% over more kinds: atoms by name, bignums of both signs, a reference against a pid (rank),
    %% improper lists, bitstrings of odd sizes, a map against a tuple (rank), nil against a list,
    %% a list one element longer, a float against a bignum
    R3 = [cmpb(id({foo}), id({bar})), cmpb(id(1 bsl 70), id(1 bsl 71)), cmpb(id(-(1 bsl 70)), id({3})),
          cmpb(id({make_ref()}), id({self()})), cmpb(id([1 | 2]), id([1 | 3])), cmpb(id(<<1:3>>), id(<<1:4>>)),
          cmpb(id({[]}), id({[a]})), cmpb(id(#{a => 1}), id({x})), cmpb(id(lists_seq(1, 300)), id(lists_seq(1, 301))),
          cmpb(id(1.0e30), id(1 bsl 100)), cmpb(id({zebra, 1}), id({apple, 2}))],
    {R1, R2, Q, R3}.
wait_queued() ->
    case erlang:process_info(self(), message_queue_len) of
        {message_queue_len, N} when N > 0 -> ok;
        _ -> erlang:yield(), wait_queued()
    end.
cmpb(A, B) when A =:= B -> exact;
cmpb(A, B) when A == B -> equal;
cmpb(A, B) when A < B -> less;
cmpb(_, _) -> greater.
lists_seq(N, M) when N > M -> [];
lists_seq(N, M) -> [N | lists_seq(N + 1, M)].

%% #2079 (R-RT-ROW-DATA (3)(4) for the CALLBIFDIRECT batch): erlang:exit/1 and monotonic_time/1
%% under the probe, each in a tail position (tail_bif_direct: CallBifDirect with the
%% direct key) and monotonic_time/1 also with a unit it refuses (badarg) and in a body position
%% Argument rows (K2 `ARG_ADMITTED`, #1772; R-RT-ROW-DATA (3)(4)): each of the 8 shapes the
%% certified gate admits, called once in a process of its own (the flags would change how this
%% one handles exits and messages): finish_loading([]) and process_flag/2 of trap_exit true,
%% priority max / high, message_queue_data off_heap, async_dist true, monitor_nodes true and
%% {monitor_nodes, Opts} true. check.py holds every call matching a row to C11, F1 and C9 (its
%% arguments and result), and stops with a probe error unless each row was reached.
arg_rows() ->
    Me = self(),
    spawn(fun() -> Me ! {sf_arg_rows, [arg_call(F) || F <- arg_calls()]} end),
    receive {sf_arg_rows, R} -> R end.
arg_calls() ->
    [fun() -> erlang:finish_loading(id([])) end,
     fun() -> erlang:process_flag(id(trap_exit), id(true)) end,
     fun() -> erlang:process_flag(id(priority), id(max)) end,
     fun() -> erlang:process_flag(id(priority), id(high)) end,
     fun() -> erlang:process_flag(id(message_queue_data), id(off_heap)) end,
     fun() -> erlang:process_flag(id(async_dist), id(true)) end,
     fun() -> erlang:process_flag(id(monitor_nodes), id(true)) end,
     fun() -> erlang:process_flag(id({monitor_nodes, #{nodedown_reason => true}}), id(true)) end].
%% try without the stacktrace (a catch would build one, whose error_info map has no FullRepr)
arg_call(F) ->
    try F() catch C:R -> {C, R} end.

bif_direct_rows() ->
    MT = is_integer(mono_tail(id(native))),
    %% try without the stacktrace (a catch would build one, whose error_info map has no FullRepr)
    MB = try mono_tail(id(not_a_unit)) catch error:R1 -> R1 end,
    MN = is_integer(erlang:monotonic_time(id(millisecond))),
    XT = try exit_tail(id({sf_exit_tail, 1})) catch exit:R2 -> R2 end,
    {bif_direct_rows, MT, MB, MN, XT, bif_direct_rows2(), bif_direct_rows3(), bif_direct_rows4(), bif_direct_rows5(), bif_direct_rows6(), bif_direct_rows7(), bif_direct_rows8(), bif_direct_rows9(), bif_direct_rows10(), bif_direct_rows11(), bif_direct_rows12(), bif_direct_rows13(), bif_direct_rows14(), bif_direct_rows15(), bif_direct_rows16(), bif_direct_rows17(), bif_direct_rows18(), bif_direct_rows19(), bif_direct_rows20(), bif_direct_rows21(), bif_direct_rows22(), bif_direct_rows23(), bif_direct_rows24(), bif_direct_rows25()}.
mono_tail(U) -> erlang:monotonic_time(U).
exit_tail(R) -> erlang:exit(R).
%% the CALLBIFDIRECT second batch (ets:whereis/1 (no table, a table), ets:safe_fixtable/2 on a named table,
%% erlang:alias/1, os:system_time/1), each in a tail position
bif_direct_rows2() ->
    sf_bd_tab = ets:new(sf_bd_tab, [named_table, public, set]),
    W = {ets_whereis_tail(id(no_such_table)), ets_whereis_tail(id(sf_bd_tab)) =/= undefined},
    F = ets_safe_fixtable_tail(id(sf_bd_tab), true),
    A = is_reference(alias_tail(id([]))),
    ST = is_integer(os_system_time_tail(id(millisecond))),
    {bif_direct_rows2, W, F, A, ST}.
ets_whereis_tail(T) -> ets:whereis(T).
ets_safe_fixtable_tail(T, B) -> ets:safe_fixtable(T, B).
alias_tail(O) -> erlang:alias(O).
os_system_time_tail(U) -> os:system_time(U).
%% the CALLBIFDIRECT third batch (HEAPWF: they read a map argument's structure, or a map's inside a key):
%% maps:remove/2 on a flat map and on a hashed one (down to a flat one as well), ets:insert/2, ets:member/2 and
%% persistent_term:put/2 with a plain key and with maps in the key, each in a tail position
bif_direct_rows3() ->
    sf_bd_tab3 = ets:new(sf_bd_tab3, [named_table, public, set]),
    H33 = bd_map(33, #{}), H100 = bd_map(100, #{}),
    R = [map_size(maps_remove_tail(a, id(#{a => 1, b => 2}))), map_size(maps_remove_tail(7, H33)),
         map_size(maps_remove_tail(7, H100)), map_size(maps_remove_tail(none, H100))],
    I = [ets_insert_tail(id(sf_bd_tab3), O) || O <- [{k, 1}, {#{a => 1}, 2}, [{H33, 3}, {{x, H100}, 4}]]],
    M = [ets_member_tail(id(sf_bd_tab3), K) || K <- [k, #{a => 1}, H33, {x, H100}, #{a => 2}]],
    P = [pt_put_tail(K, V) || {K, V} <- [{sf_bd_key, {v, 1}}, {sf_bd_key, {v, 2}}, {{sf_bd_key, H33}, #{a => H100}}]],
    {bif_direct_rows3, R, I, M, P}.
bd_map(0, M) -> M;
bd_map(N, M) -> bd_map(N - 1, M#{N => {N}}).
maps_remove_tail(K, M) -> maps:remove(K, M).
ets_insert_tail(T, O) -> ets:insert(T, O).
ets_member_tail(T, K) -> ets:member(T, K).
pt_put_tail(K, V) -> persistent_term:put(K, V).
%% ets:lookup/2 and ets:lookup_element/3: copies of what is stored (a map, a binary off the heap, a fun of this module)
bif_direct_rows4() ->
    T = ets:new(sf_bd_tab4, [bag]), Big = <<0:800>>, F = fun(X) -> {X, Big} end,
    ets:insert(T, [{k, bd_map(40, #{}), Big}, {k, F, [1.5]}, {#{a => 1}, 1 bsl 80}]),
    L = [length(ets_lookup_tail(id(T), K)) || K <- [k, #{a => 1}, none]],
    E = [length(ets_lookup_element_tail(id(T), K, 2)) || K <- [k, #{a => 1}]],
    {bif_direct_rows4, L, E}.
ets_lookup_tail(T, K) -> ets:lookup(T, K).
ets_lookup_element_tail(T, K, P) -> ets:lookup_element(T, K, P).
%% persistent_term:get/1,2: the stored words themselves, borrowed (a map, a binary off the heap, a fun of this
%% module), which stay as they are when another process replaces and erases them; the default; no such key
bif_direct_rows5() ->
    Big = <<0:800>>, V = {bd_map(40, #{}), Big, fun(X) -> {X, Big} end, [1.5, 1 bsl 80]},
    persistent_term:put(sf_bd_get, V), persistent_term:put(#{a => 1}, [V]),
    B1 = pt_get_tail(id(sf_bd_get)), [B2] = pt_get_tail(#{a => 1}), B3 = pt_get_tail(id(sf_bd_get), none),
    Self = self(),
    P = spawn(fun() -> persistent_term:put(sf_bd_get, other), persistent_term:erase(#{a => 1}), Self ! {self(), replaced} end),
    receive {P, replaced} -> ok end,
    %% (matched, not only printed: C28 follows no word across a switch)
    [true, true, true] = [B =:= V || B <- [B1, B2, B3]], other = pt_get_tail(id(sf_bd_get)),
    erlang:garbage_collect(),
    [true, true, true] = [B =:= V || B <- [B1, B2, B3]],
    {default, 1} = pt_get_tail(#{a => 1}, id({default, 1})),
    badarg = try pt_get_tail(id(sf_bd_no_key)) catch error:R -> R end,
    %% replaced by the borrower itself: until it is next switched out it reads the words of the replaced value.
    %% cmpb: beamrt_bif_cmp on the borrowed words (C28), stored still and replaced
    persistent_term:put(sf_bd_get, V), B4 = pt_get_tail(id(sf_bd_get)), exact = cmpb(id(B4), id(V)),
    persistent_term:put(sf_bd_get, other), exact = cmpb(id(B4), id(V)),
    {bif_direct_rows5, ok}.
pt_get_tail(K) -> persistent_term:get(K).
pt_get_tail(K, D) -> persistent_term:get(K, D).
%% erlang:whereis/1, get/1 (the stored word itself: a map, a binary off the heap, a fun of this module, under a plain key
%% and under a map; it stays as it is when its key is erased and over a collection), node/0,1, nodes/0, band/2, bor/2 and
%% bxor/2 (small, wide, no integer), each in a tail position
bif_direct_rows6() ->
    true = register(sf_bd_name, self()), Self = self(),
    Self = whereis_tail(id(sf_bd_name)), undefined = whereis_tail(id(sf_bd_no_name)),
    badarg = try whereis_tail(id("sf_bd_name")) catch error:R1 -> R1 end, unregister(sf_bd_name),
    Big = <<0:800>>, V = {bd_map(40, #{}), Big, fun(X) -> {X, Big} end, [1.5, 1 bsl 80]}, H = bd_map(33, #{}),
    put(sf_bd_dict, V), put(H, [V]),
    G1 = get_tail(id(sf_bd_dict)), [G2] = get_tail(bd_map(33, #{})), undefined = get_tail(id(sf_bd_no_key)),
    erase(sf_bd_dict), erase(H), erlang:garbage_collect(),
    [true, true] = [G =:= V || G <- [G1, G2]],
    N = node_tail(), N = node_tail(id(self())), N = node_tail(make_ref()), [] = nodes_tail(),
    badarg = try node_tail(id(sf_bd_name)) catch error:R2 -> R2 end,
    W = 1 bsl 100,
    [2, W] = [band_tail(X, Y) || {X, Y} <- [{6, 3}, {W, -1}]], [7, W] = [bor_tail(X, Y) || {X, Y} <- [{6, 3}, {W, 0}]],
    [5, 0] = [bxor_tail(X, Y) || {X, Y} <- [{6, 3}, {W, W}]],
    badarith = try band_tail(1, id(a)) catch error:R3 -> R3 end, badarith = try bor_tail(1, id(a)) catch error:R4 -> R4 end,
    badarith = try bxor_tail(1, id(a)) catch error:R5 -> R5 end,
    {bif_direct_rows6, ok}.
whereis_tail(N) -> erlang:whereis(N).
get_tail(K) -> erlang:get(K).
node_tail() -> erlang:node().
node_tail(T) -> erlang:node(T).
nodes_tail() -> erlang:nodes().
band_tail(X, Y) -> erlang:'band'(X, Y).
bor_tail(X, Y) -> erlang:'bor'(X, Y).
bxor_tail(X, Y) -> erlang:'bxor'(X, Y).
%% erlang:error/1,2,3 and throw/1 (they raise; error/2,3 build the stack trace at the call, with the arguments and the
%% error_info given in it), atom_to_list/1, =:=/2 and =/=/2 (two equal words or an immediate: decided in the thunk; terms
%% on the heap: by the builtin; in a value context erlc calls the BIF), each in a tail position
bif_direct_rows7() ->
    H = bd_map(40, #{}), T = id({a, [1, 2.5], <<0:800>>, H}), F = fun(X) -> {X, T} end,
    %% try without the stacktrace (error/3's holds a map)
    E = [try error_tail(As) catch error:R -> R =:= hd(As) end
         || As <- [[undef], [T], [F], [badarg, [T, F]], [badarg, []], [T, none], [badarg, [T | x]], [badarg, [T], [{error_info, #{cause => H}}]], [T, none, []]]],
    B = [try throw_tail(X) catch throw:Y -> X =:= Y end || X <- [ball, T, F]],
    L = [length(atom_to_list_tail(id(A))) || A <- ['', sf_rows, '\x{3b1}\x{4e2d}']],
    N = try atom_to_list_tail(id("no atom")) catch error:W -> W end,
    Ts = [a, b, 1, 1 bsl 70, 2.5, [], [1, 2], T, H, <<0:800>>, F, self()],
    Q = [{eqx_tail(X, Y), nex_tail(X, Y)} || X <- Ts, Y <- [X, setelement(1, T, a), bd_map(40, #{}), <<0:800>>, 1 bsl 70, a]],
    {bif_direct_rows7, E, B, L, N, length([x || {true, false} <- Q]), length([x || {false, true} <- Q])}.
error_tail([R]) -> erlang:error(R);
error_tail([R, As]) -> erlang:error(R, As);
error_tail([R, As, O]) -> erlang:error(R, As, O).
throw_tail(T) -> erlang:throw(T).
atom_to_list_tail(A) -> erlang:atom_to_list(A).
eqx_tail(X, Y) -> X =:= Y.
nex_tail(X, Y) -> X =/= Y.
%% the builtins that yield part-way (`pauses`): `++`/2, lists:member/2, lists:reverse/2, lists:keyfind/3, length/1
%% and integer_to_list/1, each in a tail position and with few reductions left, so that the call is switched out; alone,
%% then while another process sends messages and asks for collections; at last a process that calls length/1 without end
%% is killed (check.py `yielding_missing` asks for all of it)
bif_direct_rows8() ->
    L = mk(3000, []), M = mk(3000, id(improper)), R = mk(3000, [{id(k), 7}]),
    Fs = [fun() -> length(append_tail(L, id([x]))) end, fun() -> append_tail(M, id([])) end,
          fun() -> member_tail(id(3000), L) end, fun() -> member_tail(id(none), L) end, fun() -> member_tail(id(none), M) end,
          fun() -> hd(reverse_tail(L, id([x]))) end, fun() -> reverse_tail(M, id([])) end,
          fun() -> keyfind_tail(id(k), 1, R) end, fun() -> keyfind_tail(id(none), 1, L) end, fun() -> keyfind_tail(id(none), 1, M) end,
          fun() -> length_tail(L) end, fun() -> length_tail(M) end,
          fun() -> length(integer_to_list_tail(id(1 bsl 20000))) end, fun() -> length(integer_to_list_tail(id(-(1 bsl 20000)))) end],
    Alone = [few_reductions(F) || F <- Fs],
    [3001, badarg, true, false, badarg, 3000, badarg, {k, 7}, false, badarg, 3000, badarg, 6021, 6022] = Alone,
    Me = self(),
    {S, Mon} = spawn_monitor(fun() -> bother(Me, 50) end),
    Alone = [few_reductions(F) || F <- Fs],
    receive {'DOWN', Mon, process, S, normal} -> ok end,
    N = bothered(0),
    {V, VMon} = spawn_monitor(fun() -> Me ! {sf_length, self()}, length_loop(L) end),
    receive {sf_length, V} -> ok end,
    exit(V, kill),
    Why = receive {'DOWN', VMon, process, V, E} -> E end,
    %% large-key / wide-term builtins that yield mid-call (pre-built outside few_reductions so
    %% reds_left is still low when the target builtin is entered)
    WA = id(1 bsl id(1000000)),
    WB = id(1 bsl id(1000000)),
    WM = id(maps:from_list([{WA, 1}])),
    WBin = binary:copy(<<"a">>, id(100000)),
    WTab = ets_new_tail(id(sf_bd_take), [set, public]),
    true = ets_insert_tail(WTab, {WA, 1}),
    %% erlc unconditionally rewrites static calls to =</2, >/2, maps:get/2, maps:is_key/2, so call
    %% those four through apply/3 (rt.ApplyMfa) to reach them under their original MFA name.
    WFs = [fun() -> cmp_eq_tail(WA, WB) end,
           fun() -> cmp_ne_tail(WA, WB) end,
           fun() -> cmp_same_tail(WA, WB) end,
           fun() -> cmp_other_tail(WA, WB) end,
           fun() -> cmp_lt_tail(WA, WB) end,
           fun() -> apply(id(erlang), id('=<'), [WA, WB]) end,
           fun() -> apply(id(erlang), id('>'), [WA, WB]) end,
           fun() -> cmp_ge_tail(WA, WB) end,
           fun() -> is_integer(cmp_max_tail(WA, WB)) end,
           fun() -> is_integer(cmp_min_tail(WA, WB)) end,
           fun() -> cmp_term_tail(WA, WB) end,
           fun() -> apply(id(maps), id(get), [WB, WM]) end,
           fun() -> map_get_tail(WB, WM) end,
           fun() -> maps_find_tail(WB, WM) end,
           fun() -> apply(id(maps), id(is_key), [WB, WM]) end,
           fun() -> is_map_key_tail(WB, WM) end,
           fun() -> map_size(maps_put_tail(WB, 2, WM)) end,
           fun() -> map_size(maps_update_tail(WB, 2, WM)) end,
           fun() -> element(1, maps_take_tail(WB, WM)) end,
           fun() -> map_size(maps_remove_tail(WB, WM)) end,
           fun() -> display_tail(WA) end,
           fun() -> is_integer(system_time_tail(WA)) end,
           fun() -> bin_is_7bit_tail(WBin) end,
           fun() -> length(batch_take(WTab, WB)) end],
    [true, false, true, false, false, true, false, true, true, true, 0,
     1, 1, {ok, 1}, true, true, 1, 1, 1, 0,
     true, true, true, 1] = [few_reductions(F) || F <- WFs],
    ets:delete(WTab),
    %% ets:info/2 yields only on Busy: hammer it without yielding against two ordered_set batches
    IT = ets_new_tail(id(sf_bd_info), [ordered_set, public]),
    IRows = [{I, I} || I <- mk(32768, [])],
    {IP, IMon} = spawn_monitor(fun() -> Me ! {ready, self()}, info_busy_loop(IT) end),
    receive {ready, IP} -> ok end,
    true = ets_insert_tail(IT, IRows),
    true = ets_insert_tail(IT, [{I + 32768, I} || I <- mk(32768, [])]),
    IP ! done,
    receive {'DOWN', IMon, process, IP, normal} -> ok end,
    ets:delete(IT),
    {bif_direct_rows8, Alone, N, Why}.
cmp_eq_tail(A, B) -> erlang:'=='(A, B).
cmp_ne_tail(A, B) -> erlang:'/='(A, B).
cmp_same_tail(A, B) -> erlang:'=:='(A, B).
cmp_other_tail(A, B) -> erlang:'=/='(A, B).
cmp_lt_tail(A, B) -> erlang:'<'(A, B).
cmp_ge_tail(A, B) -> erlang:'>='(A, B).
cmp_max_tail(A, B) -> erlang:max(A, B).
cmp_min_tail(A, B) -> erlang:min(A, B).
cmp_term_tail(A, B) -> erts_internal:cmp_term(A, B).
map_get_tail(K, M) -> erlang:map_get(K, M).
maps_find_tail(K, M) -> maps:find(K, M).
is_map_key_tail(K, M) -> erlang:is_map_key(K, M).
maps_put_tail(K, V, M) -> maps:put(K, V, M).
maps_update_tail(K, V, M) -> maps:update(K, V, M).
maps_take_tail(K, M) -> maps:take(K, M).
display_tail(X) -> erlang:display(X).
info_busy_loop(T) ->
    receive done -> ok
    after 0 ->
        true = is_integer(batch_info(T, size)),
        info_busy_loop(T)
    end.
%% a slice is 4,000 reductions; 100 are about 1,600 elements
few_reductions(F) ->
    erlang:yield(),
    erlang:bump_reductions(id(3900)),
    try F() catch error:R -> R end.
bother(_, 0) -> ok;
bother(P, N) ->
    P ! {sf_bother, N, [N]},
    async = erlang:garbage_collect(P, [{async, N}]),
    erlang:yield(),
    bother(P, N - 1).
bothered(N) ->
    receive {sf_bother, _, _} -> bothered(N + 1) after 0 -> N end.
length_loop(L) ->
    _ = id(length(L)),
    length_loop(L).
%% the ones after them, in the same way: '--'/2, bsl/2, bsr/2, div/2, maps:merge/2, lists:keymember/3, binary_to_list/1
%% and list_to_binary/1
bif_direct_rows9() ->
    L = mk(3000, []), M = mk(3000, id(improper)), R = mk(3000, [{id(k), 7}]),
    Wide = id(1) bsl 200000, A = numbers(1, 300, #{}), B = numbers(200, 500, #{}),
    Bin = binary:copy(id(<<"abcdefgh">>), 1000), Bytes = [I band 127 || I <- L] ++ [I band 127 || I <- L],
    Fs = [fun() -> length(subtract_tail(L, id([7, x]))) end, fun() -> subtract_tail(M, id([7])) end,
          fun() -> bsl_tail(Wide, id(65)) =:= id(1) bsl id(200065) end, fun() -> bsl_tail(id(a), id(1)) end,
          fun() -> bsr_tail(-Wide, id(65)) =:= -(id(1) bsl id(199935)) end, fun() -> bsr_tail(id(1), id(a)) end,
          fun() -> div_tail(id(1) bsl 40000, id(-(1 bsl 20000))) =:= -(id(1) bsl id(20000)) end, fun() -> div_tail(Wide, id(0)) end,
          fun() -> map_size(merge_tail(A, B)) end, fun() -> merge_tail(A, id([])) end,
          fun() -> keymember_tail(id(k), 1, R) end, fun() -> keymember_tail(id(none), 1, M) end,
          fun() -> length(binary_to_list_tail(Bin)) end, fun() -> binary_to_list_tail(id(a)) end,
          fun() -> byte_size(list_to_binary_tail(Bytes)) end, fun() -> list_to_binary_tail(M) end],
    Alone = [few_reductions(F) || F <- Fs],
    [2999, badarg, true, badarith, true, badarith, true, badarith, 500, {badmap, []}, true, badarg, 8000, badarg, 6000, badarg] = Alone,
    Me = self(),
    {S, Mon} = spawn_monitor(fun() -> bother(Me, 50) end),
    Alone = [few_reductions(F) || F <- Fs],
    receive {'DOWN', Mon, process, S, normal} -> ok end,
    {bif_direct_rows9, Alone, bothered(0)}.
%% rem/2, iolist_to_binary/1, integer_to_list/2, maps:keys/1, maps:from_list/1 and lists:keysearch/3, likewise
bif_direct_rows12() ->
    L = mk(3000, []), M = mk(3000, id(improper)), R = mk(3000, [{id(k), 7}]),
    Wide = id(1) bsl 200000, Map = numbers(1, 3000, #{}), Bytes = [I band 127 || I <- L] ++ [I band 127 || I <- L],
    Fs = [fun() -> rem_tail(id(1) bsl 40000, id(-(1 bsl 20000) + 1)) =:= id(1) end, fun() -> rem_tail(Wide, id(0)) end,
          fun() -> byte_size(iolist_to_binary_tail(Bytes)) end, fun() -> iolist_to_binary_tail(M) end, fun() -> iolist_to_binary_tail(id(<<1>>)) end,
          fun() -> length(integer_to_list_tail(id(1 bsl 20000), 7)) end, fun() -> integer_to_list_tail(id(1), id(1)) end,
          fun() -> length(keys_tail(Map)) end, fun() -> keys_tail(id([])) end,
          fun() -> from_list_tail([{I, {I}} || I <- L]) =:= Map end, fun() -> from_list_tail(M) end,
          fun() -> keysearch_tail(id(k), 1, R) end, fun() -> keysearch_tail(id(none), 1, M) end],
    Alone = [few_reductions(F) || F <- Fs],
    [true, badarith, 6000, badarg, <<1>>, 7125, badarg, 3000, {badmap, []}, true, badarg, {value, {k, 7}}, badarg] = Alone,
    Me = self(),
    {S, Mon} = spawn_monitor(fun() -> bother(Me, 50) end),
    Alone = [few_reductions(F) || F <- Fs],
    receive {'DOWN', Mon, process, S, normal} -> ok end,
    {bif_direct_rows12, Alone, bothered(0)}.

bif_direct_rows13() ->
    M0 = id(#{a => 1, b => 2}),
    T0 = id({x, y, z}),
    E = erlang:element(id(2), T0),
    MG = erlang:map_get(id(a), M0),
    GE = {id(2) >= id(2), id(1) >= id(2), id(1.0) >= id(1)},
    MF = {maps:find(id(a), M0), maps:find(id(z), M0)},
    IMK = {erlang:is_map_key(id(a), M0), erlang:is_map_key(id(z), M0)},
    MS = erlang:map_size(M0),
    MP = maps:put(id(c), id(3), M0),
    TS = erlang:tuple_size(T0),
    MX = erlang:max(id(2), id(3)),
    MN = erlang:min(id(2), id(3)),
    MT = {maps:take(id(a), M0), maps:take(id(z), M0)},
    {bif_direct_rows13, E, MG, GE, MF, IMK, MS, MP, TS, MX, MN, MT}.

bif_direct_rows14() ->
    AD = id(2) + id(3),
    ML = id(2) * id(3),
    Fs = [fun() -> mul_tail(id(1) bsl 40000, id(1) bsl 20000) =:= (id(1) bsl 60000) end,
          fun() -> mul_tail(id(ok), id(2)) end],
    Alone = [few_reductions(F) || F <- Fs],
    Me = self(),
    {S, Mon} = spawn_monitor(fun() -> bother(Me, 50) end),
    Bothered = [few_reductions(F) || F <- Fs],
    receive {'DOWN', Mon, process, S, normal} -> ok end,
    true = (Bothered =:= Alone),
    _ = bothered(0),
    NT = {not id(true), not id(false)},
    SB = erlang:split_binary(id(<<"abcd">>), id(2)),
    T = ets:new(sf_b14, [set]),
    true = ets:insert(T, {a, 1}),
    ET = ets:take(T, a),
    true = ets:delete(T),
    {bif_direct_rows14, AD, ML, NT, SB, ET}.

mul_tail(A, B) -> try A * B catch error:R -> R end.

bif_direct_rows15() ->
    AB = erlang:abs(id(-3)),
    MT = is_integer(erlang:monotonic_time()),
    T = ets:new(sf_b15, [set]),
    EI = ets:info(T, size),
    true = ets:delete(T),
    TL = erlang:tl(id([1, 2])),
    BS = erlang:bit_size(id(<<"ab">>)),
    SE = erlang:setelement(id(2), id({1, 2}), id(9)),
    M0 = id(#{a => 1}),
    IK = {maps:is_key(id(a), M0), maps:is_key(id(z), M0)},
    MU = maps:update(id(a), id(2), M0),
    {bif_direct_rows15, AB, MT, EI, TL, BS, SE, IK, MU}.

bif_direct_rows16() ->
    BN = erlang:'bnot'(id(5)),
    AN = erlang:'and'(id(true), id(false)),
    OR = erlang:'or'(id(false), id(true)),
    XR = erlang:'xor'(id(true), id(false)),
    FL = erlang:float(id(3)),
    TR = erlang:trunc(id(3.7)),
    RD = erlang:round(id(3.7)),
    CL = erlang:ceil(id(3.2)),
    FR = erlang:floor(id(3.7)),
    SZ = erlang:size(id({a, b})),
    {bif_direct_rows16, BN, AN, OR, XR, FL, TR, RD, CL, FR, SZ}.

bif_direct_rows17() ->
    EQ = erlang:'=='(id(1), id(1.0)),
    NE = erlang:'/='(id(1), id(2)),
    LT = erlang:'<'(id(1), id(2)),
    LE = erlang:'=<'(id(1), id(1)),
    GT = erlang:'>'(id(2), id(1)),
    IB = erlang:is_binary(id(<<"ab">>)),
    IBS = erlang:is_bitstring(id(<<1:5>>)),
    IBL = erlang:is_boolean(id(true)),
    IFL = erlang:is_float(id(1.5)),
    IFN = erlang:is_function(id(ok)),
    IIN = erlang:is_integer(id(42)),
    ILI = erlang:is_list(id([1, 2])),
    IMA = erlang:is_map(id(#{a => 1})),
    INU = erlang:is_number(id(1.5)),
    IPI = erlang:is_pid(self()),
    IPO = erlang:is_port(id(ok)),
    IRE = erlang:is_reference(erlang:make_ref()),
    ITU = erlang:is_tuple(id({a, b})),
    {bif_direct_rows17, EQ, NE, LT, LE, GT, IB, IBS, IBL, IFL, IFN, IIN, ILI, IMA, INU, IPI, IPO, IRE, ITU}.

bif_direct_rows18() ->
    IF2 = erlang:is_function(id(ok), id(1)),
    IR2 = erlang:is_record(id({r, 1}), id(r)),
    IR3 = erlang:is_record(id({r, 1}), id(r), id(2)),
    II3 = erlang:is_integer(id(5), id(1), id(10)),
    PL1 = erlang:'+'(id(7)),
    FD2 = erlang:'/'(id(6), id(2)),
    BP3 = erlang:binary_part(id(<<"abcd">>), id(1), id(2)),
    IE3 = erlang:insert_element(id(1), id({2}), id(1)),
    DE2 = erlang:delete_element(id(1), id({1, 2})),
    MG2 = maps:get(id(a), id(#{a => 1})),
    BF1 = binary:first(id(<<"ab">>)),
    BL1 = binary:last(id(<<"ab">>)),
    BA2 = binary:at(id(<<"ab">>), id(1)),
    BPT2 = binary:part(id(<<"abcd">>), id({1, 2})),
    BPT3 = binary:part(id(<<"abcd">>), id(1), id(2)),
    CT2 = erts_internal:cmp_term(id(1), id(2)),
    {bif_direct_rows18, IF2, IR2, IR3, II3, PL1, FD2, BP3, IE3, DE2, MG2, BF1, BL1, BA2, BPT2, BPT3, CT2}.

bif_direct_rows19() ->
    MS = math:sqrt(id(4)),
    MF = math:floor(id(3.7)),
    MC = math:ceil(id(3.2)),
    ML = math:log(id(1)),
    ML2 = math:log2(id(4)),
    ML10 = math:log10(id(100)),
    ME = math:exp(id(0)),
    MP = math:pow(id(2), id(3)),
    BP2 = erlang:binary_part(id(<<"abcd">>), id({1, 2})),
    FB1 = erlang:float_to_binary(id(1.5)),
    FB2 = erlang:float_to_binary(id(1.5), id([{decimals, 1}])),
    FL2 = erlang:float_to_list(id(1.5), id([{decimals, 1}])),
    BF1 = erlang:binary_to_float(id(<<"1.5">>)),
    LF1 = erlang:list_to_float(id("1.5")),
    TU = erts_internal:time_unit(),
    PU = erts_internal:perf_counter_unit(),
    {bif_direct_rows19, MS, MF, MC, ML, ML2, ML10, ME, MP, BP2, FB1, FB2, FL2, BF1, LF1, TU, PU}.

%% setelement/3, insert_element/3 and delete_element/2 of a wide tuple, in the way of bif_direct_rows8
bif_direct_rows20() ->
    L = mk(3000, []), T = list_to_tuple(L), Rest = tl(L),
    Fs = [fun() -> tuple_to_list(setelement_tail(id(1), T, id({x}))) =:= [{x} | Rest] end, fun() -> setelement_tail(id(3001), T, id(x)) end,
          fun() -> tuple_to_list(insert_element_tail(id(1), T, id({x}))) =:= [{x} | L] end, fun() -> insert_element_tail(id(3002), T, id(x)) end,
          fun() -> tuple_to_list(delete_element_tail(id(1), T)) =:= Rest end, fun() -> delete_element_tail(id(3001), T) end],
    Alone = [few_reductions(F) || F <- Fs],
    [true, badarg, true, badarg, true, badarg] = Alone,
    Me = self(),
    {S, Mon} = spawn_monitor(fun() -> bother(Me, 50) end),
    Alone = [few_reductions(F) || F <- Fs],
    receive {'DOWN', Mon, process, S, normal} -> ok end,
    {bif_direct_rows20, Alone, bothered(0)}.
setelement_tail(I, T, X) -> setelement(I, T, X).
insert_element_tail(I, T, X) -> erlang:insert_element(I, T, X).
delete_element_tail(I, T) -> erlang:delete_element(I, T).

%% list_to_float/1 and binary_to_float/1 of a long text, float_to_list/2 and float_to_binary/2 with many options, in the same way
bif_direct_rows21() ->
    Sevens = [$7 || _ <- mk(3000, [])], L = [$1, $. | Sevens], B = list_to_binary(L), Bad = L ++ id("x"), BadB = list_to_binary(Bad),
    Shorts = [short || _ <- mk(3000, [])], BadO = Shorts ++ id([long]), F0 = id(1.5),
    Fs = [fun() -> list_to_float_tail(L) end, fun() -> list_to_float_tail(Bad) end, fun() -> binary_to_float_tail(B) end, fun() -> binary_to_float_tail(BadB) end,
          fun() -> float_to_list_tail(F0, Shorts) end, fun() -> float_to_list_tail(F0, BadO) end,
          fun() -> float_to_binary_tail(F0, Shorts) end, fun() -> float_to_binary_tail(F0, BadO) end],
    Alone = [few_reductions(F) || F <- Fs],
    [1.7777777777777777, badarg, 1.7777777777777777, badarg, "1.5", badarg, <<"1.5">>, badarg] = Alone,
    Me = self(),
    {S, Mon} = spawn_monitor(fun() -> bother(Me, 50) end),
    Alone = [few_reductions(F) || F <- Fs],
    receive {'DOWN', Mon, process, S, normal} -> ok end,
    {bif_direct_rows21, Alone, bothered(0)}.
list_to_float_tail(L) -> erlang:list_to_float(L).
binary_to_float_tail(B) -> erlang:binary_to_float(B).
float_to_list_tail(F, O) -> erlang:float_to_list(F, O).
float_to_binary_tail(F, O) -> erlang:float_to_binary(F, O).
%% erts_internal:binary_to_integer/2 among the zeros that come first, of which there may be any number: an integer, `badarg` and `big`
bif_direct_rows22() ->
    Zeros = binary:copy(<<"0">>, id(3000)), Nines = binary:copy(<<"9">>, id(40)),
    Fs = [fun() -> binary_to_integer_tail(B, 10) end || B <- [<<"-", Zeros/binary, "12">>, <<Zeros/binary, "x">>, <<Zeros/binary, Nines/binary>>]],
    Alone = [-12, badarg, big] = [few_reductions(F) || F <- Fs],
    Me = self(),
    {S, Mon} = spawn_monitor(fun() -> bother(Me, 50) end),
    true = (Alone =:= [few_reductions(F) || F <- Fs]),
    receive {'DOWN', Mon, process, S, normal} -> ok end,
    {bif_direct_rows22, Alone, bothered(0)}.
%% the builtins that act on the world after they have gone through many options (erlang:alias/1, ets:new/2), or read a clock before they
%% count in a wide unit (erlang:monotonic_time/1, os:system_time/1), and error/3, which goes through many options
%% (The unit has more than the 4,096 words, DIRECT_LIMBS in bignum/soft_rt.rs, up to which a time is converted at once.)
bif_direct_rows23() ->
    Many = fun(X, Last) -> [X || _ <- mk(3000, [])] ++ [Last] end, Infos = Many({error_info, #{id(cause) => 1}}, {error_info, #{id(cause) => 2}}), Unit = 1 bsl id(400000),
    Replies = Many(reply, reply), NoAlias = Many(reply, id(ok)), Public = Many(public, bag), NoTable = Many(public, id(ok)),
    New = fun() -> T = ets_new_tail(id(sf_bd_many), Public), Got = {ets:info(T, protection), ets:info(T, type)}, ets:delete(T), Got end,
    Fs = [fun() -> is_reference(alias_tail(Replies)) end, fun() -> alias_tail(NoAlias) end, New, fun() -> ets_new_tail(id(sf_bd_many), NoTable) end,
          fun() -> is_integer(mono_tail(Unit)) end, fun() -> is_integer(os_system_time_tail(Unit)) end,
          fun() -> error_tail([sf_many, [a | b], Infos]) end],
    Alone = [true, badarg, {public, bag}, badarg, true, true, sf_many] = [few_reductions(F) || F <- Fs],
    Me = self(),
    {S, Mon} = spawn_monitor(fun() -> bother(Me, 50) end),
    true = (Alone =:= [few_reductions(F) || F <- Fs]),
    receive {'DOWN', Mon, process, S, normal} -> ok end,
    {bif_direct_rows23, Alone, bothered(0)}.

%% Each direct entry can now meet a suspended writer, including an
%% unrelated single-key operation. Each worker keeps trying one entry
%% until the writer returns. No worker changes the two sentinel keys.
bif_direct_rows24() ->
    T = ets_new_tail(id(sf_bd_batch), [ordered_set, public]),
    true = ets_insert_tail(T, [{-2,ok},{-1,ok}]),
    Rows = [{I, I} || I <- mk(32768, [])],
    Parent = self(),
    Workers = [spawn_monitor(fun() -> batch_reader(T, Op, Parent) end)
               || Op <- [insert, member, lookup, lookup_element, first, next,
                         delete, delete_object, take, info]],
    [receive {ready, P} -> ok end || {P, _} <- Workers],
    true = ets_insert_tail(T, Rows),
    [P ! done || {P, _} <- Workers],
    [receive {'DOWN', Ref, process, P, Why} -> normal = Why end || {P, Ref} <- Workers],
    32770 = batch_info(T, size),
    badarg = try ets_insert_tail(T, [{0, 0} | Rows] ++ [bad]) catch error:R -> R end,
    32770 = batch_info(T, size),
    ets:delete(T),
    bif_direct_rows24.

batch_reader(T, Op, Parent) ->
    Parent ! {ready, self()},
    batch_loop(T, Op).

batch_loop(T, Op) ->
    receive done -> ok
    after 0 ->
        case Op of
            insert -> true = ets_insert_tail(T, {-2,ok});
            member -> true = ets_member_tail(T, -2);
            lookup -> [{-2,ok}] = ets_lookup_tail(T, -2);
            lookup_element -> ok = ets_lookup_element_tail(T, -2, 2);
            first -> -2 = ets_first_tail(T);
            next -> -1 = ets_next_tail(T, -2);
            delete -> true = ets_delete_tail(T, -3);
            delete_object -> true = ets_delete_object_tail(T, {-3,ok});
            take -> [] = batch_take(T, -3);
            info -> N = batch_info(T, size), true = (N =:= 2 orelse N =:= 32770)
        end,
        erlang:yield(),
        batch_loop(T, Op)
    end.

batch_take(T, K) -> ets:take(T, K).
batch_info(T, I) -> ets:info(T, I).

%% the twentieth batch: integer_to_binary/1,2, decode_unsigned/1,2, bin_is_7bit/1 and system_time/1 give up the processor part-way;
%% get/1, too, with a large key that the dictionary has
bif_direct_rows25() ->
    IB1 = few_reductions(fun() -> byte_size(integer_to_binary_tail(id(1 bsl 20000))) end),
    IB2 = few_reductions(fun() -> byte_size(integer_to_binary_tail(id(1 bsl 20000), 7)) end),
    AB2 = erlang:atom_to_binary(id(ok), id(utf8)),
    EU1 = binary:encode_unsigned(id(258)),
    EU2 = binary:encode_unsigned(id(258), id(little)),
    Zeros = binary:copy(<<0>>, id(1000000)),
    DU1 = [binary:decode_unsigned(id(<<1, 2>>)) | few_reductions(fun() -> decode_unsigned_tail(<<Zeros/binary, 1, 2>>) end)],
    DU2 = [binary:decode_unsigned(id(<<2, 1>>), id(little)) | few_reductions(fun() -> decode_unsigned_tail(<<2, 1, Zeros/binary>>, little) end)],
    RBS = binary:referenced_byte_size(id(<<"abcd">>)),
    B7 = [few_reductions(fun() -> bin_is_7bit_tail(<<(binary:copy(<<"a">>, id(100000)))/binary, C>>) end) || C <- id([$a, 200])],
    BA2 = erlang:binary_to_atom(id(<<"ok">>), id(utf8)),
    BEA = erlang:binary_to_existing_atom(id(<<"ok">>), id(utf8)),
    LEA = erlang:list_to_existing_atom(id("ok")),
    ST0 = is_integer(erlang:system_time()),
    ST1 = few_reductions(fun() -> is_integer(system_time_tail(1 bsl id(400000))) end),
    OST = is_integer(os:system_time()),
    TS0 = is_tuple(erlang:timestamp()),
    put(1 bsl id(1000000), sf_bd_large), Large = 1 bsl id(1000000),
    sf_bd_large = few_reductions(fun() -> get_tail(Large) end), erase(Large),
    {bif_direct_rows25, IB1, IB2, AB2, EU1, EU2, DU1, DU2, RBS, B7, BA2, BEA, LEA, ST0, ST1, OST, TS0}.

rem_tail(A, B) -> A rem B.
iolist_to_binary_tail(L) -> iolist_to_binary(L).
integer_to_list_tail(I, B) -> integer_to_list(I, B).
integer_to_binary_tail(I) -> erlang:integer_to_binary(I).
integer_to_binary_tail(I, B) -> erlang:integer_to_binary(I, B).
decode_unsigned_tail(B) -> binary:decode_unsigned(B).
decode_unsigned_tail(B, E) -> binary:decode_unsigned(B, E).
bin_is_7bit_tail(B) -> unicode:bin_is_7bit(B).
system_time_tail(U) -> erlang:system_time(U).
keys_tail(M) -> maps:keys(M).
from_list_tail(L) -> maps:from_list(L).
keysearch_tail(K, N, L) -> lists:keysearch(K, N, L).
numbers(I, N, M) when I > N -> M;
numbers(I, N, M) -> numbers(I + 1, N, M#{I => {I}}).
subtract_tail(A, B) -> A -- B.
bsl_tail(A, B) -> A bsl B.
bsr_tail(A, B) -> A bsr B.
div_tail(A, B) -> A div B.
merge_tail(A, B) -> maps:merge(A, B).
keymember_tail(K, N, L) -> lists:keymember(K, N, L).
binary_to_list_tail(B) -> binary_to_list(B).
list_to_binary_tail(L) -> list_to_binary(L).
%% erlang:list_to_atom/1 (there, new, no name), is_atom/1, byte_size/1 (a binary on the heap and off it, a part, bits), '-'/1 and
%% '-'/2 (small, wide, floats), float_to_list/1, erts_internal:binary_to_integer/2, ets:first/1 and next/2 (keys that are copied: a map, a
%% binary off the heap, a wide integer), ets:delete/2 and delete_object/2 (what was got before stays), ets:new/2 and make_ref/0,
%% each in a tail position
bif_direct_rows11() ->
    ok = list_to_atom_tail(id("ok")), A = list_to_atom_tail("sf_bd_" ++ id("made")), A = list_to_atom_tail("sf_bd_" ++ id("made")),
    badarg = try list_to_atom_tail(id([a])) catch error:R1 -> R1 end, system_limit = try list_to_atom_tail(bd_name(id(256))) catch error:R2 -> R2 end,
    [true, false, false] = [is_atom_tail(X) || X <- [a, 1, id([a])]],
    Big = binary:copy(id(<<"abcdefgh">>), 100), <<_, Part:7/binary, _/binary>> = Big,
    [3, 800, 7, 2] = [byte_size_tail(B) || B <- [id(<<1, 2, 3>>), Big, Part, id(<<1:9>>)]], badarg = try byte_size_tail(id(a)) catch error:R3 -> R3 end,
    W = 1 bsl 100, [-7, W, 1.5] = [minus_tail(X) || X <- [7, id(-W), id(-1.5)]], badarith = try minus_tail(id(a)) catch error:R4 -> R4 end,
    [-2, 0, 1, 1.5] = [minus_tail(X, Y) || {X, Y} <- [{7, 9}, {id(W), W}, {id(W), W - 1}, {2, id(0.5)}]], badarith = try minus_tail(id(1), id(a)) catch error:R5 -> R5 end,
    %% ('-'/2 above is the inline subtraction; the builtin is called in a try and by a name known at run time)
    [[-2, 0, 1, 1.5, badarith] = [try F(X, Y) catch error:E -> E end || {X, Y} <- [{7, 9}, {id(W), W}, {id(W), W - 1}, {2, id(0.5)}, {1, id(a)}]] || F <- [fun minus_try/2, fun minus_apply/2]],
    "1.50000000000000000000e+00" = float_to_list_tail(id(1.5)), badarg = try float_to_list_tail(id(1)) catch error:R6 -> R6 end,
    [-12, 255, badarg, big] = [binary_to_integer_tail(B, N) || {B, N} <- [{<<"-12">>, 10}, {<<"ff">>, 16}, {<<"x">>, 10}, {binary:copy(<<"7">>, id(40)), 10}]],
    Keys = [k, {t, [1]}, bd_map(40, #{}), <<0:800>>, W, 1.5],
    Ts = [begin T = ets_new_tail(id(sf_bd_new), [Ty]), ets:insert(T, [{K, V} || K <- Keys, V <- [1, 2]]), T end || Ty <- [set, ordered_set, bag]],
    Got = [walk(T, ets_first_tail(T)) || T <- Ts], [true, true, true] = [{G -- Keys, length(G)} =:= {[], 6} || G <- Got],
    badarg = try ets_next_tail(hd(Ts), id(no_key)) catch error:R7 -> R7 end, badarg = try ets_first_tail(id(sf_bd_no_table)) catch error:R8 -> R8 end,
    [[true = ets_delete_object_tail(T, {K, 2}) || K <- Keys] || T <- Ts], [0, 0, 6] = [ets:info(T, size) || T <- Ts],
    [[true = ets_delete_tail(T, K) || K <- Keys] || T <- Ts], [0, 0, 0] = [ets:info(T, size) || T <- Ts],
    '$end_of_table' = ets_first_tail(hd(Ts)), badarg = try ets_delete_tail(id(sf_bd_no_table), k) catch error:R9 -> R9 end,
    badarg = try ets_delete_object_tail(hd(Ts), id(k)) catch error:R10 -> R10 end, [ets:delete(T) || T <- Ts],
    sf_bd_named = ets_new_tail(id(sf_bd_named), [named_table]), badarg = try ets_new_tail(id(sf_bd_named), [named_table]) catch error:R11 -> R11 end, ets:delete(sf_bd_named),
    erlang:garbage_collect(), [true, true, true] = [{G -- Keys, length(G)} =:= {[], 6} || G <- Got],
    Ref1 = make_ref_tail(), Ref2 = make_ref_tail(), true = is_reference(Ref1), false = Ref1 =:= Ref2,
    {bif_direct_rows11, ok}.
bd_name(0) -> [];
bd_name(N) -> [$x | bd_name(N - 1)].
walk(_, '$end_of_table') -> [];
walk(T, K) -> [K | walk(T, ets_next_tail(T, K))].
list_to_atom_tail(L) -> erlang:list_to_atom(L).
is_atom_tail(X) -> erlang:is_atom(X).
byte_size_tail(B) -> erlang:byte_size(B).
minus_tail(X) -> erlang:'-'(X).
minus_tail(X, Y) -> erlang:'-'(X, Y).
minus_try(X, Y) -> try erlang:'-'(X, Y) catch error:R -> R end.
minus_apply(X, Y) -> M = id(erlang), F = id('-'), M:F(X, Y).
float_to_list_tail(X) -> erlang:float_to_list(X).
binary_to_integer_tail(B, N) -> erts_internal:binary_to_integer(B, N).
ets_new_tail(N, O) -> ets:new(N, O).
ets_first_tail(T) -> ets:first(T).
ets_next_tail(T, K) -> ets:next(T, K).
ets_delete_tail(T, K) -> ets:delete(T, K).
ets_delete_object_tail(T, O) -> ets:delete_object(T, O).
make_ref_tail() -> erlang:make_ref().
append_tail(A, B) -> A ++ B.
member_tail(X, L) -> lists:member(X, L).
reverse_tail(L, T) -> lists:reverse(L, T).
keyfind_tail(K, N, L) -> lists:keyfind(K, N, L).
length_tail(L) -> length(L).
integer_to_list_tail(I) -> integer_to_list(I).
%% erlang:hd/1 (the head itself: a small integer, a map, a binary off the heap, a fun of this module, a list; of an improper
%% list; no list, []) and self/0, each in a tail position and in a body. This is a default build, which has hd/1 of a cons
%% inline: the thunk's own path for it is cuthd.S's (cutrt.sh)
bif_direct_rows10() ->
    Big = <<0:800>>, Vs = [7, bd_map(40, #{}), bd_map(3, #{}), Big, fun(X) -> {X, Big} end, [1.5, 1 bsl 80], []],
    [true = hd_tail(id([V, x])) =:= V || V <- Vs], [true = hd_body(id([V | x])) =:= {V} || V <- Vs],
    [badarg = try hd_tail(id(X)) catch error:R1 -> R1 end || X <- [[], {a}, 1, Big]],
    badarg = try hd_body(id([])) catch error:R2 -> R2 end,
    Self = self_tail(), {Self} = self_body(), Self ! {sf_bd_self, 1}, receive {sf_bd_self, 1} -> ok end,
    P = spawn(fun() -> Self ! {sf_bd_self, self_tail(), self_body()} end), receive {sf_bd_self, P, {P}} -> ok end,
    {bif_direct_rows10, ok}.
hd_tail(L) -> erlang:hd(L).
hd_body(L) -> {erlang:hd(L)}.
self_tail() -> erlang:self().
self_body() -> {erlang:self()}.
loop(0, Acc) -> Acc;
loop(N, Acc) -> loop(N - 1, Acc + 1).
id(X) -> X.
fc(yes) -> 1.
depth(0) -> 0;
depth(N) -> 1 + depth(N - 1).
csr_caller(_, 0) -> ok;
csr_caller(X, K) ->
    A = {X, [X, K]}, B = [A, {K}], C = {B, A, X},
    R = csr_callee(X, K),
    case {A, B, C, R} of
        {{X, [X, K]}, [{X, [X, K]}, {K}], {_, _, X}, {r, _, _}} -> csr_caller(X, K - 1);
        Other -> {csr_mismatch, Other}
    end.
csr_callee(X, K) ->
    P = {X, K}, Q = [P, P],
    S = length(mk(30000 + K, [])),
    {r, {P, Q}, S}.
%% C21 RelocFn (U-RELOC-FN): one young term live in two frames, and in two roots of the inner
%% frame, across calls that collect (allocation pressure in mk/2, then erlang:garbage_collect/0):
%% every root holding its word before the call must hold the same new word after it.
relocfn_rows() ->
    T = {id(a), [id(b), id(c)], mk(id(40), [])},
    {{S, U, V}, T2} = ?MODULE:relocfn_outer(T),
    {S, U =:= T, V =:= T2, T2 =:= T}.
relocfn_outer(T) ->
    R = ?MODULE:relocfn_inner(T, id(T)),
    {R, T}.
relocfn_inner(T, U) ->
    S = length(mk(30000, [])),
    erlang:garbage_collect(),
    case T =:= U of true -> {S, U, T}; false -> {relocfn_mismatch, T, U} end.
%% The per-row exit clause (R-RT-FETCH, A1): an exit signal reaches a process that is not
%% trapping exits while it loops through ApplyMfaPacked (erlang:apply/3 of a BIF) and, as its
%% reductions run out, Yield; the call that fetches the exit ends the process inside it. The
%% parent traps exits over a link (no monitor: its message would add a receive) and no receive in
%% the loop (RecvPeek's fast path returns with an exit pending, A2, observed elsewhere).
exit_rows() ->
    Old = process_flag(trap_exit, true),
    P = spawn_link(?MODULE, exit_victim, [self(), 0]),
    receive {victim_started, P} -> ok end,
    exit(P, sf_exit_signal),
    R = receive {'EXIT', P, Why} -> Why end,
    %% the exit fetched inside an ApplyMfaPacked call: erlang:exit/2 to itself through
    %% erlang:apply/3 (a process not trapping exits takes its own signal and dies in the BIF); the
    %% reason is a map, C32's one in a call that does not return
    Q = spawn_link(?MODULE, self_exit_victim, [3]),
    R2 = receive {'EXIT', Q, Why2} -> Why2 end,
    process_flag(trap_exit, Old),
    {R, R2}.
%% a loop, not a tail call: a cold function's apply takes the ApplyMfa thunk, not ApplyMfaPacked
self_exit_victim(N) ->
    {F, A} = case N of 0 -> {exit, [self(), #{sf_self_exit => N}]}; _ -> {phash2, [N]} end,
    _ = erlang:apply(id(erlang), id(F), A),
    self_exit_victim(N - 1).
exit_victim(Parent, 0) ->
    Parent ! {victim_started, self()},
    exit_victim(Parent, 1);
exit_victim(Parent, N) ->
    _ = erlang:apply(id(erlang), id(phash2), [{N, Parent}]),
    exit_victim(Parent, N + 1).
nif_error_rows() ->
    Rs = [id(sf_not_loaded), mk(id(200000), []), {fun ?MODULE:id/1, self()}],
    [shape(try erlang:apply(erlang, nif_error, [R]) catch error:W -> W end) || R <- Rs].
shape(W) when is_list(W) -> {list, length(W)};
shape({F, P}) when is_function(F), is_pid(P) -> fun_pid;
shape(W) -> W.
%% U-RT-REF-PORT (C9): a two-word local reference (`heap::make_ref`, `FullRepr.ref`) and a local
%% port immediate (`Eterm::from_port`, `FullRepr.port`) as results of both dispatch thunks, and
%% inside a cell. The thunk is the builtin's: `make_ref/0` and `list_to_tuple/1` are `direct_bif`
%% (bifDirect), `list_to_ref/1` and `list_to_port/1` are not (applyMfaPacked); a call through a
%% real `apply/3` is not used, its result is apply's own dispatch and C9 does not see it. The
%% collection half (C21): a reference in a tuple live in a frame slot across
%% `erlang:garbage_collect/0`, so the collection moves it and C21 compares the reference's words.
ref_port_rows() ->
    R1 = make_ref(),
    R3 = list_to_ref(id("#Ref<0.0.0.7>")),
    P1 = list_to_port(id("#Port<0.1>")),
    P2 = list_to_port(id("#Port<0.2>")),
    P3 = list_to_tuple(id([P1, R1])),
    {T, R} = ?MODULE:ref_gc(R3),
    {is_reference(R1), T =:= {R3, P1}, R =:= R3, is_port(P2), tuple_size(P3)}.
%% FULLREPR entities (C9, `FullRepr.entity` / `EntityAt`): every boxed pid, port and reference
%% layout beamrt builds, as a result of a dispatch thunk and inside a cell. `binary_to_term/1`
%% (applyMfaPacked) decodes a three-word reference of this node (`localize_ref`: the four-word
%% layout of `make_local_ref_words`, `ref4`) and a reference, pid and port of another node
%% (`make_ext_ref` / `make_ext_pid` / `make_ext_port`); `erts_internal:trace_session_create/3`, a
%% runtime builtin (`trace.rs` `session_ref`), returns a resource (`HDR_RESOURCE_BIN`) without any
%% other module linked; `list_to_tuple/1` (bifDirect) holds them all.
entity_rows() ->
    R4 = binary_to_term(id(local_ref_etf([1, 2, 3]))),
    XR = binary_to_term(id(<<131, 90, 0, 3, 119, 10, "other@host", 7:32, 1:32, 2:32, 3:32>>)),
    XP = binary_to_term(id(<<131, 88, 119, 10, "other@host", 5:32, 0:32, 7:32>>)),
    XO = binary_to_term(id(<<131, 120, 119, 10, "other@host", 9:64, 7:32>>)),
    B = erts_internal:trace_session_create(sf_entity, self(), []),
    T = list_to_tuple(id([R4, XR, XP, XO, B])),
    {is_reference(R4), is_reference(XR), is_pid(XP), is_port(XO), is_reference(B), tuple_size(T)}.
%% The external format of a reference of this node with the given words: the node atom and the
%% creation taken from this node's own `make_ref/0`.
local_ref_etf(Words) ->
    <<131, 90, _:16, R/binary>> = term_to_binary(make_ref()),
    {Node, <<Cre:32, _/binary>>} = etf_atom(R),
    <<131, 90, (length(Words)):16, Node/binary, Cre:32, << <<W:32>> || W <- Words >>/binary>>.
etf_atom(<<119, L, N:L/binary, Rest/binary>>) -> {<<119, L, N/binary>>, Rest};
etf_atom(<<118, L:16, N:L/binary, Rest/binary>>) -> {<<118, L:16, N/binary>>, Rest};
etf_atom(<<100, L:16, N:L/binary, Rest/binary>>) -> {<<100, L:16, N/binary>>, Rest}.
%% C21 by content (termfp.py KINDS): one young term of every kind with a header of its own, alone and in a tuple,
%% live across a collection that moves them.
kind_rows() ->
    N = id(5),
    M = maps:from_list(id([{K, {K, N}} || K <- seq(40)])),
    S = maps:from_list(id([{a, N}, {b, [N]}])),
    F = fun(X) -> {X, N, S} end,
    P = binary_to_term(id(term_to_binary(fun ?MODULE:id/1))),
    R = #kinds{held = [N], at = N},
    O = binary:copy(id(<<"0123456789">>), 20),
    X = binary_to_term(id(<<131, 88, 119, 10, "other@host", 5:32, 0:32, 7:32>>)),
    {M1, S1, F1, P1, R1, O1, X1, {_, _, _, _, _, _, _, Ref}} = ?MODULE:kind_gc(M, S, F, P, R, O, X),
    {map_size(M1), S1, F1(N), P1(N), R1#kinds.at, byte_size(O1), is_pid(X1), is_reference(Ref)}.
kind_gc(M, S, F, P, R, O, X) ->
    T = {M, S, F, P, R, O, X, make_ref()},
    erlang:garbage_collect(),
    {M, S, F, P, R, O, X, T}.
%% C36 (procroots.py): what a process holds outside its stack, across a minor and a full collection: the keys and values of
%% its dictionary, the messages it has received and not taken, and the pids of another node that it is linked to and
%% monitors. There is no such node: either ends as soon as the process takes the signal that says so, and most builtins take
%% the signals first (`monitor/2` would end the link), so that each has a process of its own.
proc_rows(N) ->
    Me = self(),
    [begin
         {Pid, Ref} = spawn_monitor(fun() -> Me ! {sf_proc_rows, F()} end),
         receive {sf_proc_rows, Held} -> receive {'DOWN', Ref, process, Pid, normal} -> Held end end
     end || F <- [fun() -> proc_linked(N) end, fun() -> proc_held(N) end]].
other_pid(N) -> binary_to_term(id(<<131, 88, 119, 10, "other@host", N:32, 0:32, 7:32>>)).
proc_linked(N) ->
    process_flag(trap_exit, true),
    P = other_pid(N),
    link(P),
    Len = ?MODULE:proc_gc(N, []),
    {Len, receive {'EXIT', P, E} -> E end}.
proc_held(N) ->
    put({key, N}, [N, <<"value">>]),
    put(sf_key, {N, [N]}),
    self() ! {first, [N]},
    self() ! [second, {N}],
    receive never -> ok after 0 -> ok end,
    M = other_pid(N),
    Mon = monitor(process, M),
    Len = ?MODULE:proc_gc(N, []),
    erlang:garbage_collect(),
    Got = [receive {first, A} -> A end, receive [second, B] -> B end],
    End = receive {'DOWN', Mon, process, M, D} -> D end,
    {Len, get({key, N}), get(sf_key), Got, End}.
%% a list longer than the young heap
proc_gc(N, Acc) when N > 3000 -> length(Acc);
proc_gc(N, Acc) -> ?MODULE:proc_gc(N + 1, [{N} | Acc]).
%% C5, C8, C21, C17, C26: a dynamic call whose arguments are young terms, each of the three thunks that resolve one, just after
%% the process took a message larger than its heap: the resolver collects first, with the arguments in x registers.
live_x_rows(N) ->
    Me = self(),
    Long = seq(3000),
    [begin
         P = spawn(fun() -> Me ! {sf_live_x, live_x(Call, {id(N), [id(N)]}, [id(N), N])} end),
         P ! {sf_long, Long},
         receive {sf_live_x, R} -> R end
     end || Call <- [mfa, export, packed]].
live_x(mfa, A, B) ->
    M = id(?MODULE),
    receive {sf_long, _} -> ok end,
    M:both(A, B);
live_x(export, A, B) ->
    F = id(fun ?MODULE:both/2),
    receive {sf_long, _} -> ok end,
    F(A, B);
live_x(packed, A, _) ->  %% a builtin with no direct entry; the row writes x0, so the term is in x1
    receive {sf_long, _} -> ok end,
    persistent_term:put(sf_live_x, A).
both(A, B) -> {A, B}.
ref_gc(R) ->
    T = {R, list_to_port(id("#Port<0.1>"))},
    erlang:garbage_collect(),
    {T, R}.
%% STACK-EXIT (C7, THUNK-RETURN's grow clause): a spawned process recurses (not a tail call) until
%% its stack reservation is exhausted; beamrt ends it with `system_limit` inside the grow thunk
%% (`grow_stack_impl` -> `stack_exhausted`) and the instance runs on. Every grow call on the way
%% returns with room (C7's guard and frame clauses), the last one does not return (C7 StackExit:
%% the reservation cannot fit the frame there). The parent reads the reason from the DOWN message.
stack_exit_rows() ->
    {Pid, Ref} = spawn_monitor(?MODULE, deep, [1 bsl 40]),
    %% bounded wait: a recursion that never exhausts, or an exit with no 'DOWN', fails here
    %% instead of hanging the probe
    %% the end is grow's system_limit (STACK-EXIT); anything else, or no end, fails the match
    system_limit = receive {'DOWN', Ref, process, Pid, Reason} -> Reason
    after 180000 ->
        I = erlang:process_info(Pid, [status, stack_size, reductions, current_function]),
        receive after 2000 -> ok end,
        I2 = erlang:process_info(Pid, [stack_size, reductions]),
        exit(Pid, kill), {no_down, I, I2}
    end.
%% body recursion with a base case it never reaches: a recursion with no base case never returns,
%% so erlc compiles its call as call_last (a loop on a constant stack) and nothing exhausts
deep(N) -> wide(N).
%% a frame of 800 live words: the 64 MiB reservation runs out after ~10,000 calls instead of
%% ~4,000,000 for a two-word frame; under the probe each call costs about 2 ms
wide(0) -> 0;
wide(N) ->
    X1 = N + 1, X2 = N + 2, X3 = N + 3, X4 = N + 4, X5 = N + 5, X6 = N + 6, X7 = N + 7, X8 = N + 8, X9 = N + 9, X10 = N + 10,
    X11 = N + 11, X12 = N + 12, X13 = N + 13, X14 = N + 14, X15 = N + 15, X16 = N + 16, X17 = N + 17, X18 = N + 18, X19 = N + 19, X20 = N + 20,
    X21 = N + 21, X22 = N + 22, X23 = N + 23, X24 = N + 24, X25 = N + 25, X26 = N + 26, X27 = N + 27, X28 = N + 28, X29 = N + 29, X30 = N + 30,
    X31 = N + 31, X32 = N + 32, X33 = N + 33, X34 = N + 34, X35 = N + 35, X36 = N + 36, X37 = N + 37, X38 = N + 38, X39 = N + 39, X40 = N + 40,
    X41 = N + 41, X42 = N + 42, X43 = N + 43, X44 = N + 44, X45 = N + 45, X46 = N + 46, X47 = N + 47, X48 = N + 48, X49 = N + 49, X50 = N + 50,
    X51 = N + 51, X52 = N + 52, X53 = N + 53, X54 = N + 54, X55 = N + 55, X56 = N + 56, X57 = N + 57, X58 = N + 58, X59 = N + 59, X60 = N + 60,
    X61 = N + 61, X62 = N + 62, X63 = N + 63, X64 = N + 64, X65 = N + 65, X66 = N + 66, X67 = N + 67, X68 = N + 68, X69 = N + 69, X70 = N + 70,
    X71 = N + 71, X72 = N + 72, X73 = N + 73, X74 = N + 74, X75 = N + 75, X76 = N + 76, X77 = N + 77, X78 = N + 78, X79 = N + 79, X80 = N + 80,
    X81 = N + 81, X82 = N + 82, X83 = N + 83, X84 = N + 84, X85 = N + 85, X86 = N + 86, X87 = N + 87, X88 = N + 88, X89 = N + 89, X90 = N + 90,
    X91 = N + 91, X92 = N + 92, X93 = N + 93, X94 = N + 94, X95 = N + 95, X96 = N + 96, X97 = N + 97, X98 = N + 98, X99 = N + 99, X100 = N + 100,
    X101 = N + 101, X102 = N + 102, X103 = N + 103, X104 = N + 104, X105 = N + 105, X106 = N + 106, X107 = N + 107, X108 = N + 108, X109 = N + 109, X110 = N + 110,
    X111 = N + 111, X112 = N + 112, X113 = N + 113, X114 = N + 114, X115 = N + 115, X116 = N + 116, X117 = N + 117, X118 = N + 118, X119 = N + 119, X120 = N + 120,
    X121 = N + 121, X122 = N + 122, X123 = N + 123, X124 = N + 124, X125 = N + 125, X126 = N + 126, X127 = N + 127, X128 = N + 128, X129 = N + 129, X130 = N + 130,
    X131 = N + 131, X132 = N + 132, X133 = N + 133, X134 = N + 134, X135 = N + 135, X136 = N + 136, X137 = N + 137, X138 = N + 138, X139 = N + 139, X140 = N + 140,
    X141 = N + 141, X142 = N + 142, X143 = N + 143, X144 = N + 144, X145 = N + 145, X146 = N + 146, X147 = N + 147, X148 = N + 148, X149 = N + 149, X150 = N + 150,
    X151 = N + 151, X152 = N + 152, X153 = N + 153, X154 = N + 154, X155 = N + 155, X156 = N + 156, X157 = N + 157, X158 = N + 158, X159 = N + 159, X160 = N + 160,
    X161 = N + 161, X162 = N + 162, X163 = N + 163, X164 = N + 164, X165 = N + 165, X166 = N + 166, X167 = N + 167, X168 = N + 168, X169 = N + 169, X170 = N + 170,
    X171 = N + 171, X172 = N + 172, X173 = N + 173, X174 = N + 174, X175 = N + 175, X176 = N + 176, X177 = N + 177, X178 = N + 178, X179 = N + 179, X180 = N + 180,
    X181 = N + 181, X182 = N + 182, X183 = N + 183, X184 = N + 184, X185 = N + 185, X186 = N + 186, X187 = N + 187, X188 = N + 188, X189 = N + 189, X190 = N + 190,
    X191 = N + 191, X192 = N + 192, X193 = N + 193, X194 = N + 194, X195 = N + 195, X196 = N + 196, X197 = N + 197, X198 = N + 198, X199 = N + 199, X200 = N + 200,
    X201 = N + 201, X202 = N + 202, X203 = N + 203, X204 = N + 204, X205 = N + 205, X206 = N + 206, X207 = N + 207, X208 = N + 208, X209 = N + 209, X210 = N + 210,
    X211 = N + 211, X212 = N + 212, X213 = N + 213, X214 = N + 214, X215 = N + 215, X216 = N + 216, X217 = N + 217, X218 = N + 218, X219 = N + 219, X220 = N + 220,
    X221 = N + 221, X222 = N + 222, X223 = N + 223, X224 = N + 224, X225 = N + 225, X226 = N + 226, X227 = N + 227, X228 = N + 228, X229 = N + 229, X230 = N + 230,
    X231 = N + 231, X232 = N + 232, X233 = N + 233, X234 = N + 234, X235 = N + 235, X236 = N + 236, X237 = N + 237, X238 = N + 238, X239 = N + 239, X240 = N + 240,
    X241 = N + 241, X242 = N + 242, X243 = N + 243, X244 = N + 244, X245 = N + 245, X246 = N + 246, X247 = N + 247, X248 = N + 248, X249 = N + 249, X250 = N + 250,
    X251 = N + 251, X252 = N + 252, X253 = N + 253, X254 = N + 254, X255 = N + 255, X256 = N + 256, X257 = N + 257, X258 = N + 258, X259 = N + 259, X260 = N + 260,
    X261 = N + 261, X262 = N + 262, X263 = N + 263, X264 = N + 264, X265 = N + 265, X266 = N + 266, X267 = N + 267, X268 = N + 268, X269 = N + 269, X270 = N + 270,
    X271 = N + 271, X272 = N + 272, X273 = N + 273, X274 = N + 274, X275 = N + 275, X276 = N + 276, X277 = N + 277, X278 = N + 278, X279 = N + 279, X280 = N + 280,
    X281 = N + 281, X282 = N + 282, X283 = N + 283, X284 = N + 284, X285 = N + 285, X286 = N + 286, X287 = N + 287, X288 = N + 288, X289 = N + 289, X290 = N + 290,
    X291 = N + 291, X292 = N + 292, X293 = N + 293, X294 = N + 294, X295 = N + 295, X296 = N + 296, X297 = N + 297, X298 = N + 298, X299 = N + 299, X300 = N + 300,
    X301 = N + 301, X302 = N + 302, X303 = N + 303, X304 = N + 304, X305 = N + 305, X306 = N + 306, X307 = N + 307, X308 = N + 308, X309 = N + 309, X310 = N + 310,
    X311 = N + 311, X312 = N + 312, X313 = N + 313, X314 = N + 314, X315 = N + 315, X316 = N + 316, X317 = N + 317, X318 = N + 318, X319 = N + 319, X320 = N + 320,
    X321 = N + 321, X322 = N + 322, X323 = N + 323, X324 = N + 324, X325 = N + 325, X326 = N + 326, X327 = N + 327, X328 = N + 328, X329 = N + 329, X330 = N + 330,
    X331 = N + 331, X332 = N + 332, X333 = N + 333, X334 = N + 334, X335 = N + 335, X336 = N + 336, X337 = N + 337, X338 = N + 338, X339 = N + 339, X340 = N + 340,
    X341 = N + 341, X342 = N + 342, X343 = N + 343, X344 = N + 344, X345 = N + 345, X346 = N + 346, X347 = N + 347, X348 = N + 348, X349 = N + 349, X350 = N + 350,
    X351 = N + 351, X352 = N + 352, X353 = N + 353, X354 = N + 354, X355 = N + 355, X356 = N + 356, X357 = N + 357, X358 = N + 358, X359 = N + 359, X360 = N + 360,
    X361 = N + 361, X362 = N + 362, X363 = N + 363, X364 = N + 364, X365 = N + 365, X366 = N + 366, X367 = N + 367, X368 = N + 368, X369 = N + 369, X370 = N + 370,
    X371 = N + 371, X372 = N + 372, X373 = N + 373, X374 = N + 374, X375 = N + 375, X376 = N + 376, X377 = N + 377, X378 = N + 378, X379 = N + 379, X380 = N + 380,
    X381 = N + 381, X382 = N + 382, X383 = N + 383, X384 = N + 384, X385 = N + 385, X386 = N + 386, X387 = N + 387, X388 = N + 388, X389 = N + 389, X390 = N + 390,
    X391 = N + 391, X392 = N + 392, X393 = N + 393, X394 = N + 394, X395 = N + 395, X396 = N + 396, X397 = N + 397, X398 = N + 398, X399 = N + 399, X400 = N + 400,
    X401 = N + 401, X402 = N + 402, X403 = N + 403, X404 = N + 404, X405 = N + 405, X406 = N + 406, X407 = N + 407, X408 = N + 408, X409 = N + 409, X410 = N + 410,
    X411 = N + 411, X412 = N + 412, X413 = N + 413, X414 = N + 414, X415 = N + 415, X416 = N + 416, X417 = N + 417, X418 = N + 418, X419 = N + 419, X420 = N + 420,
    X421 = N + 421, X422 = N + 422, X423 = N + 423, X424 = N + 424, X425 = N + 425, X426 = N + 426, X427 = N + 427, X428 = N + 428, X429 = N + 429, X430 = N + 430,
    X431 = N + 431, X432 = N + 432, X433 = N + 433, X434 = N + 434, X435 = N + 435, X436 = N + 436, X437 = N + 437, X438 = N + 438, X439 = N + 439, X440 = N + 440,
    X441 = N + 441, X442 = N + 442, X443 = N + 443, X444 = N + 444, X445 = N + 445, X446 = N + 446, X447 = N + 447, X448 = N + 448, X449 = N + 449, X450 = N + 450,
    X451 = N + 451, X452 = N + 452, X453 = N + 453, X454 = N + 454, X455 = N + 455, X456 = N + 456, X457 = N + 457, X458 = N + 458, X459 = N + 459, X460 = N + 460,
    X461 = N + 461, X462 = N + 462, X463 = N + 463, X464 = N + 464, X465 = N + 465, X466 = N + 466, X467 = N + 467, X468 = N + 468, X469 = N + 469, X470 = N + 470,
    X471 = N + 471, X472 = N + 472, X473 = N + 473, X474 = N + 474, X475 = N + 475, X476 = N + 476, X477 = N + 477, X478 = N + 478, X479 = N + 479, X480 = N + 480,
    X481 = N + 481, X482 = N + 482, X483 = N + 483, X484 = N + 484, X485 = N + 485, X486 = N + 486, X487 = N + 487, X488 = N + 488, X489 = N + 489, X490 = N + 490,
    X491 = N + 491, X492 = N + 492, X493 = N + 493, X494 = N + 494, X495 = N + 495, X496 = N + 496, X497 = N + 497, X498 = N + 498, X499 = N + 499, X500 = N + 500,
    X501 = N + 501, X502 = N + 502, X503 = N + 503, X504 = N + 504, X505 = N + 505, X506 = N + 506, X507 = N + 507, X508 = N + 508, X509 = N + 509, X510 = N + 510,
    X511 = N + 511, X512 = N + 512, X513 = N + 513, X514 = N + 514, X515 = N + 515, X516 = N + 516, X517 = N + 517, X518 = N + 518, X519 = N + 519, X520 = N + 520,
    X521 = N + 521, X522 = N + 522, X523 = N + 523, X524 = N + 524, X525 = N + 525, X526 = N + 526, X527 = N + 527, X528 = N + 528, X529 = N + 529, X530 = N + 530,
    X531 = N + 531, X532 = N + 532, X533 = N + 533, X534 = N + 534, X535 = N + 535, X536 = N + 536, X537 = N + 537, X538 = N + 538, X539 = N + 539, X540 = N + 540,
    X541 = N + 541, X542 = N + 542, X543 = N + 543, X544 = N + 544, X545 = N + 545, X546 = N + 546, X547 = N + 547, X548 = N + 548, X549 = N + 549, X550 = N + 550,
    X551 = N + 551, X552 = N + 552, X553 = N + 553, X554 = N + 554, X555 = N + 555, X556 = N + 556, X557 = N + 557, X558 = N + 558, X559 = N + 559, X560 = N + 560,
    X561 = N + 561, X562 = N + 562, X563 = N + 563, X564 = N + 564, X565 = N + 565, X566 = N + 566, X567 = N + 567, X568 = N + 568, X569 = N + 569, X570 = N + 570,
    X571 = N + 571, X572 = N + 572, X573 = N + 573, X574 = N + 574, X575 = N + 575, X576 = N + 576, X577 = N + 577, X578 = N + 578, X579 = N + 579, X580 = N + 580,
    X581 = N + 581, X582 = N + 582, X583 = N + 583, X584 = N + 584, X585 = N + 585, X586 = N + 586, X587 = N + 587, X588 = N + 588, X589 = N + 589, X590 = N + 590,
    X591 = N + 591, X592 = N + 592, X593 = N + 593, X594 = N + 594, X595 = N + 595, X596 = N + 596, X597 = N + 597, X598 = N + 598, X599 = N + 599, X600 = N + 600,
    X601 = N + 601, X602 = N + 602, X603 = N + 603, X604 = N + 604, X605 = N + 605, X606 = N + 606, X607 = N + 607, X608 = N + 608, X609 = N + 609, X610 = N + 610,
    X611 = N + 611, X612 = N + 612, X613 = N + 613, X614 = N + 614, X615 = N + 615, X616 = N + 616, X617 = N + 617, X618 = N + 618, X619 = N + 619, X620 = N + 620,
    X621 = N + 621, X622 = N + 622, X623 = N + 623, X624 = N + 624, X625 = N + 625, X626 = N + 626, X627 = N + 627, X628 = N + 628, X629 = N + 629, X630 = N + 630,
    X631 = N + 631, X632 = N + 632, X633 = N + 633, X634 = N + 634, X635 = N + 635, X636 = N + 636, X637 = N + 637, X638 = N + 638, X639 = N + 639, X640 = N + 640,
    X641 = N + 641, X642 = N + 642, X643 = N + 643, X644 = N + 644, X645 = N + 645, X646 = N + 646, X647 = N + 647, X648 = N + 648, X649 = N + 649, X650 = N + 650,
    X651 = N + 651, X652 = N + 652, X653 = N + 653, X654 = N + 654, X655 = N + 655, X656 = N + 656, X657 = N + 657, X658 = N + 658, X659 = N + 659, X660 = N + 660,
    X661 = N + 661, X662 = N + 662, X663 = N + 663, X664 = N + 664, X665 = N + 665, X666 = N + 666, X667 = N + 667, X668 = N + 668, X669 = N + 669, X670 = N + 670,
    X671 = N + 671, X672 = N + 672, X673 = N + 673, X674 = N + 674, X675 = N + 675, X676 = N + 676, X677 = N + 677, X678 = N + 678, X679 = N + 679, X680 = N + 680,
    X681 = N + 681, X682 = N + 682, X683 = N + 683, X684 = N + 684, X685 = N + 685, X686 = N + 686, X687 = N + 687, X688 = N + 688, X689 = N + 689, X690 = N + 690,
    X691 = N + 691, X692 = N + 692, X693 = N + 693, X694 = N + 694, X695 = N + 695, X696 = N + 696, X697 = N + 697, X698 = N + 698, X699 = N + 699, X700 = N + 700,
    X701 = N + 701, X702 = N + 702, X703 = N + 703, X704 = N + 704, X705 = N + 705, X706 = N + 706, X707 = N + 707, X708 = N + 708, X709 = N + 709, X710 = N + 710,
    X711 = N + 711, X712 = N + 712, X713 = N + 713, X714 = N + 714, X715 = N + 715, X716 = N + 716, X717 = N + 717, X718 = N + 718, X719 = N + 719, X720 = N + 720,
    X721 = N + 721, X722 = N + 722, X723 = N + 723, X724 = N + 724, X725 = N + 725, X726 = N + 726, X727 = N + 727, X728 = N + 728, X729 = N + 729, X730 = N + 730,
    X731 = N + 731, X732 = N + 732, X733 = N + 733, X734 = N + 734, X735 = N + 735, X736 = N + 736, X737 = N + 737, X738 = N + 738, X739 = N + 739, X740 = N + 740,
    X741 = N + 741, X742 = N + 742, X743 = N + 743, X744 = N + 744, X745 = N + 745, X746 = N + 746, X747 = N + 747, X748 = N + 748, X749 = N + 749, X750 = N + 750,
    X751 = N + 751, X752 = N + 752, X753 = N + 753, X754 = N + 754, X755 = N + 755, X756 = N + 756, X757 = N + 757, X758 = N + 758, X759 = N + 759, X760 = N + 760,
    X761 = N + 761, X762 = N + 762, X763 = N + 763, X764 = N + 764, X765 = N + 765, X766 = N + 766, X767 = N + 767, X768 = N + 768, X769 = N + 769, X770 = N + 770,
    X771 = N + 771, X772 = N + 772, X773 = N + 773, X774 = N + 774, X775 = N + 775, X776 = N + 776, X777 = N + 777, X778 = N + 778, X779 = N + 779, X780 = N + 780,
    X781 = N + 781, X782 = N + 782, X783 = N + 783, X784 = N + 784, X785 = N + 785, X786 = N + 786, X787 = N + 787, X788 = N + 788, X789 = N + 789, X790 = N + 790,
    X791 = N + 791, X792 = N + 792, X793 = N + 793, X794 = N + 794, X795 = N + 795, X796 = N + 796, X797 = N + 797, X798 = N + 798, X799 = N + 799, X800 = N + 800,
    R = wide(N - 1),
    R +
        X1 + X2 + X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 + X11 + X12 + X13 + X14 + X15 + X16 + X17 + X18 + X19 + X20 +
        X21 + X22 + X23 + X24 + X25 + X26 + X27 + X28 + X29 + X30 + X31 + X32 + X33 + X34 + X35 + X36 + X37 + X38 + X39 + X40 +
        X41 + X42 + X43 + X44 + X45 + X46 + X47 + X48 + X49 + X50 + X51 + X52 + X53 + X54 + X55 + X56 + X57 + X58 + X59 + X60 +
        X61 + X62 + X63 + X64 + X65 + X66 + X67 + X68 + X69 + X70 + X71 + X72 + X73 + X74 + X75 + X76 + X77 + X78 + X79 + X80 +
        X81 + X82 + X83 + X84 + X85 + X86 + X87 + X88 + X89 + X90 + X91 + X92 + X93 + X94 + X95 + X96 + X97 + X98 + X99 + X100 +
        X101 + X102 + X103 + X104 + X105 + X106 + X107 + X108 + X109 + X110 + X111 + X112 + X113 + X114 + X115 + X116 + X117 + X118 + X119 + X120 +
        X121 + X122 + X123 + X124 + X125 + X126 + X127 + X128 + X129 + X130 + X131 + X132 + X133 + X134 + X135 + X136 + X137 + X138 + X139 + X140 +
        X141 + X142 + X143 + X144 + X145 + X146 + X147 + X148 + X149 + X150 + X151 + X152 + X153 + X154 + X155 + X156 + X157 + X158 + X159 + X160 +
        X161 + X162 + X163 + X164 + X165 + X166 + X167 + X168 + X169 + X170 + X171 + X172 + X173 + X174 + X175 + X176 + X177 + X178 + X179 + X180 +
        X181 + X182 + X183 + X184 + X185 + X186 + X187 + X188 + X189 + X190 + X191 + X192 + X193 + X194 + X195 + X196 + X197 + X198 + X199 + X200 +
        X201 + X202 + X203 + X204 + X205 + X206 + X207 + X208 + X209 + X210 + X211 + X212 + X213 + X214 + X215 + X216 + X217 + X218 + X219 + X220 +
        X221 + X222 + X223 + X224 + X225 + X226 + X227 + X228 + X229 + X230 + X231 + X232 + X233 + X234 + X235 + X236 + X237 + X238 + X239 + X240 +
        X241 + X242 + X243 + X244 + X245 + X246 + X247 + X248 + X249 + X250 + X251 + X252 + X253 + X254 + X255 + X256 + X257 + X258 + X259 + X260 +
        X261 + X262 + X263 + X264 + X265 + X266 + X267 + X268 + X269 + X270 + X271 + X272 + X273 + X274 + X275 + X276 + X277 + X278 + X279 + X280 +
        X281 + X282 + X283 + X284 + X285 + X286 + X287 + X288 + X289 + X290 + X291 + X292 + X293 + X294 + X295 + X296 + X297 + X298 + X299 + X300 +
        X301 + X302 + X303 + X304 + X305 + X306 + X307 + X308 + X309 + X310 + X311 + X312 + X313 + X314 + X315 + X316 + X317 + X318 + X319 + X320 +
        X321 + X322 + X323 + X324 + X325 + X326 + X327 + X328 + X329 + X330 + X331 + X332 + X333 + X334 + X335 + X336 + X337 + X338 + X339 + X340 +
        X341 + X342 + X343 + X344 + X345 + X346 + X347 + X348 + X349 + X350 + X351 + X352 + X353 + X354 + X355 + X356 + X357 + X358 + X359 + X360 +
        X361 + X362 + X363 + X364 + X365 + X366 + X367 + X368 + X369 + X370 + X371 + X372 + X373 + X374 + X375 + X376 + X377 + X378 + X379 + X380 +
        X381 + X382 + X383 + X384 + X385 + X386 + X387 + X388 + X389 + X390 + X391 + X392 + X393 + X394 + X395 + X396 + X397 + X398 + X399 + X400 +
        X401 + X402 + X403 + X404 + X405 + X406 + X407 + X408 + X409 + X410 + X411 + X412 + X413 + X414 + X415 + X416 + X417 + X418 + X419 + X420 +
        X421 + X422 + X423 + X424 + X425 + X426 + X427 + X428 + X429 + X430 + X431 + X432 + X433 + X434 + X435 + X436 + X437 + X438 + X439 + X440 +
        X441 + X442 + X443 + X444 + X445 + X446 + X447 + X448 + X449 + X450 + X451 + X452 + X453 + X454 + X455 + X456 + X457 + X458 + X459 + X460 +
        X461 + X462 + X463 + X464 + X465 + X466 + X467 + X468 + X469 + X470 + X471 + X472 + X473 + X474 + X475 + X476 + X477 + X478 + X479 + X480 +
        X481 + X482 + X483 + X484 + X485 + X486 + X487 + X488 + X489 + X490 + X491 + X492 + X493 + X494 + X495 + X496 + X497 + X498 + X499 + X500 +
        X501 + X502 + X503 + X504 + X505 + X506 + X507 + X508 + X509 + X510 + X511 + X512 + X513 + X514 + X515 + X516 + X517 + X518 + X519 + X520 +
        X521 + X522 + X523 + X524 + X525 + X526 + X527 + X528 + X529 + X530 + X531 + X532 + X533 + X534 + X535 + X536 + X537 + X538 + X539 + X540 +
        X541 + X542 + X543 + X544 + X545 + X546 + X547 + X548 + X549 + X550 + X551 + X552 + X553 + X554 + X555 + X556 + X557 + X558 + X559 + X560 +
        X561 + X562 + X563 + X564 + X565 + X566 + X567 + X568 + X569 + X570 + X571 + X572 + X573 + X574 + X575 + X576 + X577 + X578 + X579 + X580 +
        X581 + X582 + X583 + X584 + X585 + X586 + X587 + X588 + X589 + X590 + X591 + X592 + X593 + X594 + X595 + X596 + X597 + X598 + X599 + X600 +
        X601 + X602 + X603 + X604 + X605 + X606 + X607 + X608 + X609 + X610 + X611 + X612 + X613 + X614 + X615 + X616 + X617 + X618 + X619 + X620 +
        X621 + X622 + X623 + X624 + X625 + X626 + X627 + X628 + X629 + X630 + X631 + X632 + X633 + X634 + X635 + X636 + X637 + X638 + X639 + X640 +
        X641 + X642 + X643 + X644 + X645 + X646 + X647 + X648 + X649 + X650 + X651 + X652 + X653 + X654 + X655 + X656 + X657 + X658 + X659 + X660 +
        X661 + X662 + X663 + X664 + X665 + X666 + X667 + X668 + X669 + X670 + X671 + X672 + X673 + X674 + X675 + X676 + X677 + X678 + X679 + X680 +
        X681 + X682 + X683 + X684 + X685 + X686 + X687 + X688 + X689 + X690 + X691 + X692 + X693 + X694 + X695 + X696 + X697 + X698 + X699 + X700 +
        X701 + X702 + X703 + X704 + X705 + X706 + X707 + X708 + X709 + X710 + X711 + X712 + X713 + X714 + X715 + X716 + X717 + X718 + X719 + X720 +
        X721 + X722 + X723 + X724 + X725 + X726 + X727 + X728 + X729 + X730 + X731 + X732 + X733 + X734 + X735 + X736 + X737 + X738 + X739 + X740 +
        X741 + X742 + X743 + X744 + X745 + X746 + X747 + X748 + X749 + X750 + X751 + X752 + X753 + X754 + X755 + X756 + X757 + X758 + X759 + X760 +
        X761 + X762 + X763 + X764 + X765 + X766 + X767 + X768 + X769 + X770 + X771 + X772 + X773 + X774 + X775 + X776 + X777 + X778 + X779 + X780 +
        X781 + X782 + X783 + X784 + X785 + X786 + X787 + X788 + X789 + X790 + X791 + X792 + X793 + X794 + X795 + X796 + X797 + X798 + X799 + X800.
mk(0, Acc) -> Acc;
mk(N, Acc) -> mk(N - 1, [N | Acc]).

%% C15: the slow paths of Term + - * (CallRt BifAdd / BifSub / BifMul) on every operand class the
%% specification distinguishes: small overflow, bignums (both signs, the limit), floats, mixed,
%% non-finite float results and non-numbers (badarith), past the bignum size limit (system_limit),
%% and a product large enough to trap (BifMul's reduction trap, R-RT-SpecTrap).
spec_arith() ->
    Max = id(1 bsl 59 - 1), Min = id(-(1 bsl 59)),
    Big = id(1 bsl 200 + 12345), NBig = id(-(1 bsl 130)),
    Huge = id(1 bsl (64 * 65535 - 2)),
    Wide = id(1 bsl 400000 + 7),
    Ops = [fun(A, B) -> A + B end, fun(A, B) -> A - B end, fun(A, B) -> A * B end],
    Args = [{Max, 1}, {Min, -1}, {Max, Max}, {Min, Min}, {Big, NBig}, {NBig, Big}, {Big, Big},
            {1.5, 2}, {Big, 0.5}, {-0.0, 0.0}, {1.0e308, 1.0e308}, {-1.0e308, 1.0e308},
            {atom, 1}, {1, [x]}, {<<1>>, 2}, {#{}, 1}, {Huge, Huge}, {Wide, Wide}, {Huge, 2}],
    length([catch Op(id(A), id(B)) || Op <- Ops, {A, B} <- Args]).

%% C16 / C17 (U-RT-FUN-ROWS): CallRt MakeFun (closures with 0, 1 and 3 captures, a boxed and an
%% immediate capture) and CallRt ApplyFun through `id/1`, so the call is dynamic: a local closure
%% at its arity (captures appended after the arguments), at the wrong arity (badarity), a
%% non-fun (badfun), and an external fun (HDR_EXPORT: no behaviour in the row yet, counted).
fun_rows() ->
    K = id(5), S = id({a, [K]}), Z = id(3.5),
    F0 = fun() -> 7 end,
    F1 = fun(X) -> {X, K} end,
    F3 = fun(X, Y) -> {X, Y, K, S, Z} end,
    R0 = (id(F0))(),
    R1 = (id(F1))(id(1)),
    R3 = (id(F3))(id(x), [id(y)]),
    B1 = (catch (id(F1))(1, 2)),
    B2 = (catch (id(not_a_fun))(1)),
    EX = (catch (id(fun ?MODULE:id/1))(9)),
    %% export funs (C17's export arm, RowSem.applyFun on FullRepr.exportFun): an admitted builtin,
    %% a wrong arity, a missing function (undef)
    EB = (catch (id(fun erlang:get_module_info/1))(?MODULE)),
    EA = (catch (id(fun ?MODULE:id/1))(1, 2)),
    EU = (catch (id(fun sfrows_missing:nothing/0))()),
    %% x_extra (x registers from 16 on, `Proc.xExtra`): captures past x15 at a make_fun (C16) and
    %% an apply whose arguments and captures pass x15 (C17 local). A closure past CTX_X_MAX_ARGS
    %% = 256 (`resolve_local_fun`'s system_limit) cannot come from erlc, which refuses a lambda of
    %% more than 255 arguments and captures: test_fun_check.py covers that branch
    XF = xextra_rows(),
    %% functions of this module taken as values from a list (P3, #2417)
    [3, 2] = [(id(F))(1, 2) || F <- [fun lf_add/2, fun lf_mul/2]],
    %% `element/2` on the reasons returns a fun inside a cell: C9 on FullRepr.closure
    {R0, R1, element(4, R3), element(1, element(2, B1)), element(1, element(2, B2)), EX,
     length(EB), element(1, element(2, EA)), element(1, element(2, EU)), XF}.
%% C37 (U-RT-EXC-PRIMS): GetException and ReRaise, the start and the end of a handler. `after` re-raises whatever it is
%% given: each class; few return addresses and more than eight (a binary off the heap); the frame of a failing builtin; a
%% list given to erlang:raise/3; and a collection asked for (by the binary) when the handler starts.
exc_rows() ->
    %% more return addresses than the default eight are kept only when asked for
    D = erlang:system_flag(backtrace_depth, id(64)),
    L = [exc_shape(F) || F <- [fun() -> throw(id({t, [1]})) end,
                               fun() -> exc_deep(id(12)) end,
                               fun() -> atom_to_list(id(5)) end,
                               fun() -> erlang:raise(id(exit), id({r, 1.5}), id([{?MODULE, exc_rows, 0, []}])) end]],
    erlang:system_flag(backtrace_depth, D),
    %% a new process, whose binary limit no earlier binary has raised
    Me = self(),
    spawn(fun() -> Me ! {sf_exc_big, exc_shape(fun exc_big/0)} end),
    L ++ [receive {sf_exc_big, R} -> R end].
%% the binary asks for a collection, and nothing between it and the handler allocates: no heap check collects first
exc_big() ->
    N = byte_size(binary:copy(id(<<7>>), id(600000))),
    if N < 1 -> N end.
exc_shape(F) -> try exc_after(F) catch C:R -> {C, R} end.
exc_after(F) -> try F() after put(sf_exc, id(1)) end.
exc_deep(0) -> erlang:error({deep, [0]});
exc_deep(N) -> [N | exc_deep(N - 1)].
%% C26 (U-RT-APPLYMFA-TERMS): CallRt ApplyMfa, the dynamic M:F(Args) (`id/1` hides the module
%% and the function from erlc): an export of this module, an admitted builtin, a missing export
%% (undef), a non-atom module and a non-atom function (badarg, before the arity), and a call to a
%% module outside the image and an erlang:* function that does not exist (undef through the resolver). `try` without the stacktrace, as halt_badarg.
mfa_rows() ->
    X = (id(?MODULE)):id(id(5)),
    B = length((id(erlang)):get_module_info(id(?MODULE))),
    U = try (id(?MODULE)):nothing_here(id(1)) catch error:R1 -> R1 end,
    A = try (id(42)):id(1) catch error:R2 -> R2 end,
    F = try ?MODULE:(id(7))(1) catch error:R3 -> R3 end,
    P = try sfrows_missing:nothing() catch error:R4 -> R4 end,
    %% an erlang:* function that is neither a builtin nor an export: beamc emits the dynamic
    %% thunk here too (`pack_apply_mfa` packs only immediate M / F / Arity operands), error:undef
    N = try erlang:sfrows_no_such_function(id(1)) catch error:R5 -> R5 end,
    {X, B, U, A, F, P, N}.
%% C26, `erlang:apply/2,3` at CallRt ApplyMfa (APPLY-ERLANG-STUB, U-RT-CALLS): the resolver unwraps it, level by level.
%% `uw/1` makes the call with a module, a function and an argument count erlc cannot see. Every case of check.py
%% UNWRAP_CASES, each answer written out here (as OTP 29 gives them): an export, a local fun with and without captures, past
%% x15 too, an export fun, builtins (some switched out part-way, alone and while another process sends messages and asks for
%% collections: the terms of the unwrapped call are its roots), nested calls, and every way to fail.
unwrap_rows() ->
    A = id(100), B = id([200]), C = id({300}),
    Id = fun ?MODULE:id/1, L1 = fun(X) -> {X, A, B, C} end, L22 = fun uw22/22,
    L17 = fun(V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12, V13, V14, V15, V16, V17) -> {V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11 + V12 + V13 + V14 + V15 + V16 + V17, A, B, C} end,
    5 = uw([?MODULE, id, [5]]),
    [6] = [uw([?MODULE, id, [6]])],
    153 = uw([?MODULE, uw17, us(17)]),
    {7, 100, [200], {300}} = uw([L1, [id(7)]]),
    253 = uw([L22, us(22)]),
    {153, 100, [200], {300}} = uw([L17, us(17)]),
    [8] = uw([Id, [[8]]]),
    true = length(uw([erlang, get_module_info, [?MODULE]])) > 0,
    9 = uw([erlang, apply, [?MODULE, id, [9]]]),
    {10, 100, [200], {300}} = uw([erlang, apply, [erlang, apply, [L1, [10]]]]),
    153 = uw([fun erlang:apply/3, [?MODULE, uw17, us(17)]]),
    253 = uw([fun erlang:apply/2, [L22, us(22)]]),
    {error, undef} = uw_try([?MODULE, nothing_here, [1]]),
    {error, undef} = uw_try([sfrows_missing, nothing, []]),
    {error, {badarity, {L1, [1, 2]}}} = uw_try([L1, [1, 2]]),
    {error, {badarity, {Id, []}}} = uw_try([Id, []]),
    {error, {badarity, {L1, []}}} = uw_try([erlang, apply, [L1, []]]),
    {error, {badfun, not_a_fun}} = uw_try([not_a_fun, [1]]),
    {error, badarg} = uw_try([42, id, [1]]),
    {error, badarg} = uw_try([?MODULE, 42, [1 | 2]]),
    {error, badarg} = uw_try([?MODULE, id, [1 | 2]]),
    {error, badarg} = uw_try([L1, foo]),
    {error, badarg} = uw_try([lists, member, [1, [2 | 3]]]),
    U256 = us(256), U1023 = us(1023), U1024 = us(1024),
    {error, undef} = uw_try([?MODULE, id, U256]),
    {error, undef} = uw_try([?MODULE, id, U1023]),
    {error, {badarity, {L1, U256}}} = uw_try([L1, U256]),
    {error, {badfun, not_a_fun}} = uw_try([not_a_fun, U256]),
    {error, badarg} = uw_try([42, id, U1024]),
    {error, system_limit} = uw_try([?MODULE, id, U1024]),
    {error, system_limit} = uw_try([L1, us(1024, improper)]),
    L = mk(3000, []), M = mk(3000, id(improper)), S = id([x]),
    Fs = [fun() -> hd(uw([lists, reverse, [L, S]])) end, fun() -> uw([lists, member, [none, L]]) end,
          fun() -> uw([erlang, apply, [lists, member, [none, M]]]) end, fun() -> uw([fun erlang:length/1, [L]]) end],
    Alone = [few_reductions(F) || F <- Fs],
    Me = self(),
    {P, Mon} = spawn_monitor(fun() -> bother(Me, 20) end),
    Alone = [few_reductions(F) || F <- Fs],
    receive {'DOWN', Mon, process, P, normal} -> ok end,
    {unwrap_rows, Alone, bothered(0)}.
uw([M, F, As]) -> (id(erlang)):(id(apply))(M, F, As);
uw([Fun, As]) -> (id(erlang)):(id(apply))(Fun, As).
uw_try(Call) -> try uw(Call) catch Class:R -> {Class, R} end.
us(N) -> us(N, []).
us(0, T) -> T;
us(N, T) -> us(N - 1, [N | T]).
uw17(V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12, V13, V14, V15, V16, V17) -> V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11 + V12 + V13 + V14 + V15 + V16 + V17.
uw22(V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12, V13, V14, V15, V16, V17, V18, V19, V20, V21, V22) -> V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11 + V12 + V13 + V14 + V15 + V16 + V17 + V18 + V19 + V20 + V21 + V22.
lf_add(A, B) -> A + B.
lf_mul(A, B) -> A * B.
xextra_rows() ->
    V1 = id(1), V2 = id(2), V3 = id(3), V4 = id(4), V5 = id(5), V6 = id(6), V7 = id(7), V8 = id(8), V9 = id(9), V10 = id(10), V11 = id(11), V12 = id(12), V13 = id(13), V14 = id(14), V15 = id(15), V16 = id(16), V17 = id(17), V18 = id(18), V19 = id(19), V20 = id(20),
    F20 = fun() -> {V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12, V13, V14, V15, V16, V17, V18, V19, V20} end,
    F12 = fun(A1, A2, A3, A4, A5, A6) -> {A1, A2, A3, A4, A5, A6, V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12} end,
    R20 = tuple_size((id(F20))()),
    R12 = tuple_size((id(F12))(1, 2, 3, 4, 5, 6)),
    {R20, R12}.

%% U-MODULE-INFO-ETF: run.sh rewrites this module's Attr chunk (etf_attr.py) to one attribute whose
%% ETF uses every tag the certified build admits; module_info(attributes) decodes it through
%% beamrt's module_info_etf (C9 on the call; the printed value is compared with OTP's).
%% C38 (R-RT-ROW-DATA, bs_match): exercises beamrt_bs_start_match_thunk, beamrt_bs_match_thunk, and
%% the 8 OP_BS_* prims (35, 37, 38, 41, 42, 44, 45, 46) across ok, fail, sub-binary, float, utf,
%% backtracking (BsSetPosition), skip, equal, and tail extraction paths.
bs_match_rows() ->
    B1 = id(<<1:8, 2:8, 3:8, 4:8, 100:16/little, -5:8/signed, 1.5:32/float, "ok"/utf8, 9, 8, 7>>),
    Ok1 = bs_parse_complex(B1),
    FailNonBin = bs_start_fail(id(not_a_bin)),
    FailShort = bs_parse_complex(id(<<1:8>>)),
    Bt1 = bs_backtrack(id(<<1:8, 3:8, 9:8, 10:8>>)),
    Bt2 = bs_backtrack(id(<<1:8, 2:8, 7:8>>)),
    Eq1 = bs_exact_eq(id(<<42:8, 99:8>>)),
    Eq2 = bs_exact_eq(id(<<42:8, 0:8>>)),
    Skip1 = bs_skip_tail(id(<<0:16, 55:8, 1, 2, 3, 4>>)),
    Big = binary:copy(id(<<7>>), id(600000)),
    BigTail = bs_big_tail(id(Big)),
    FixFail = bs_fixed_slice_fail(id(<<1:8>>)),
    VarFail = bs_var_slice_fail(id(<<1:8, 2:8>>), id(10)),
    Esc = [bs_esc_entry(id(B)) || B <- [<<1:8, 0:16, 2:8, 7, 8>>, <<1:8, 0:16, 99:8>>, <<5:8>>, <<>>, <<1:8, 0:16, 3:8>>]],
    VarSkip = bs_skip_var(id(<<1, 2, 3, 4>>), id(2)),
    NonInline = [bs_prim_web(id(B)) || B <- [<<1:8, "a"/utf8, 0:16, 2:8, 7:8>>, <<1:8, "a"/utf8, 0:16, 99:8>>, <<1:8, "a"/utf8, 0:16, 3:8>>, <<0:24>>]],
    ExactBt = [bs_prim_exact_bt(id(B)) || B <- [<<1:8, "a"/utf8>>, <<1:8, "a"/utf8, 5:8, 6:8>>, <<1:8, "a"/utf8, 5:8, 99:8>>]],
    {Ok1, FailNonBin, FailShort, Bt1, Bt2, Eq1, Eq2, Skip1, BigTail, FixFail, VarFail, Esc, VarSkip, NonInline, ExactBt}.

%% Disqualified web (utf8 skip) that hits OP_BS_ENSURE_EXACTLY (42) and OP_BS_SET_POSITION (37)
%% via beamrt_prim_thunk.
bs_prim_exact_bt(<<1:8, _/utf8>>) ->
    exact_utf;
bs_prim_exact_bt(<<1:8, _/utf8, 5:8, 99:8>>) ->
    exact_pair;
bs_prim_exact_bt(<<1:8, _/utf8, 5:8, X:8, Y:8>>) ->
    {backtrack_exact, X, Y};
bs_prim_exact_bt(_) ->
    other.

%% Uses a non-power-of-two unit (unit:3) and utf8 skip on the same match context so `bs_op_inline_ok`
%% disqualifies the whole web (`BS_WEB_NONE`) and routes 35/37/38/41/42/44/45/46 through beamrt_prim_thunk.
bs_prim_web(<<1:8, _/utf8, _:16, 99:8>>) ->
    exact_skip;
bs_prim_web(<<1:8, _/utf8, _:16, 2:8, Rest/binary>>) ->
    {tail_skip, byte_size(Rest)};
bs_prim_web(<<1:8, _/utf8, _:16, X:8, _/binary>>) ->
    {get_skip, X};
bs_prim_web(<<_:0/binary-unit:3, R/binary-unit:3>>) ->
    {unit3, bit_size(R)};
bs_prim_web(_) ->
    other.

bs_fixed_slice_fail(<<A:4/binary, _/binary>>) -> {ok, byte_size(A)};
bs_fixed_slice_fail(_) -> too_short.

bs_var_slice_fail(Bin, N) ->
    case Bin of
        <<A:N/binary, _/binary>> -> {ok, byte_size(A)};
        _ -> too_short
    end.

bs_skip_var(Bin, N) ->
    case Bin of
        <<_:N/binary, Rest/binary>> -> byte_size(Rest);
        _ -> too_short
    end.

bs_esc_entry(Bin) ->
    bs_esc_loop(Bin, 0).

bs_esc_loop(<<1:8, _:16, 99:8>>, Acc) ->
    {exact_skip, Acc};
bs_esc_loop(<<1:8, _:16, 2:8, Rest/binary>>, Acc) ->
    bs_esc_loop(Rest, Acc + 1);
bs_esc_loop(<<X:8>>, Acc) ->
    {exact_one, X, Acc};
bs_esc_loop(<<X:8, Rest/binary>>, Acc) ->
    bs_esc_branch(Rest, X + Acc);
bs_esc_loop(<<>>, Acc) ->
    {done, Acc};
bs_esc_loop(_, Acc) ->
    {other, Acc}.

bs_esc_branch(Rest, Acc) ->
    case Rest of
        <<_:16, Y:8, Tail/binary>> -> bs_esc_loop(Tail, Acc + Y);
        <<Y:8, Tail/binary>> -> bs_esc_loop(Tail, Acc + Y);
        <<>> -> {branch_done, Acc};
        _ -> {branch_other, Acc}
    end.

bs_parse_complex(<<1:8, 2:8, A:8, _:8, B:16/little, S:8/signed, F:32/float, C/utf8, Rest/binary>>) ->
    {A, B, S, F, C, byte_size(Rest)};
bs_parse_complex(_) ->
    no_match.

bs_start_fail(<<_:8, _/binary>>) -> matched;
bs_start_fail(_) -> not_bin.

bs_backtrack(<<1:8, 2:8, X:8>>) -> {two, X};
bs_backtrack(<<1:8, 3:8, R/binary>>) -> {three, byte_size(R)};
bs_backtrack(_) -> other.

bs_exact_eq(<<42:8, 99:8>>) -> exact;
bs_exact_eq(_) -> miss.

bs_skip_tail(<<_:16, V:8, Rest/binary>>) -> {V, byte_size(Rest)};
bs_skip_tail(_) -> miss.

bs_big_tail(<<H:8, _/binary>>) -> H;
bs_big_tail(_) -> miss.

etf_tags() -> erlang:display(find_attr(sf_etf_tags, erlang:get_module_info(?MODULE, attributes))).
find_attr(K, [{K, _} = A | _]) -> A;
find_attr(K, [_ | T]) -> find_attr(K, T);
find_attr(_, []) -> none.
