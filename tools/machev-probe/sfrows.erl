-module(sfrows).
-export([main/0, loop/2, id/1, bifcmp_rows/0, csr_caller/2, csr_callee/2, spec_arith/0, fun_rows/0, etf_tags/0,
         xextra_rows/0, mfa_rows/0, arg_rows/0, ref_port_rows/0, entity_rows/0, ref_gc/1, relocfn_outer/1, relocfn_inner/2, exit_victim/2, self_exit_victim/1]).
-compile(nowarn_deprecated_catch).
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
    EN = entity_rows(),
    MR = mfa_rows(),
    BC = bifcmp_rows(),
    BD = bif_direct_rows(),
    AR = arg_rows(),
    etf_tags(),
    erlang:display({N, T, element(1, E), X, A, L, D, element(1, M), element(1, C), element(1, F), MI, MD, MA, G, SA, FR, RF, EX, RP, EN, MR, BC, BD, AR, WF}),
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
%% C9 maps (FullRepr.flatMap / .hamtMap): maps:from_list/1 returns a flat map of 3 keys (a binary
%% and a list among the values) and a HAMT map of 40 keys (more than 32), list_to_tuple/1 (bifDirect)
%% holds both inside a cell; run.sh stops with a probe error unless both kinds were accepted
map_rows() ->
    F = maps:from_list(id([{a, 1}, {b, <<"bin">>}, {c, [x]}])),
    H = maps:from_list(id([{K, {K}} || K <- seq(40)])),
    %% boxed keys (a binary, a sub-binary, a tuple, a float, a list, a bignum): `ks.Nodup` compared
    %% by value (probe.py key_canon)
    <<_, Sub:3/binary, _/binary>> = id(<<"xabdx">>),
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
    Ms = [#{}, Mixed, MixedBig, Grown, Shrunk, Edge, Updated, Lit, LitBig, maps:remove(id(33), Edge)],
    %% operands of beamrt_bif_cmp, which reads both maps
    _ = [cmpb(id(A), id(B)) || {A, B} <- [{Mixed, Shrunk}, {MixedBig, Grown}, {Grown, Updated}, {Lit, Edge}]],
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
     fun() -> erlang:process_flag(id({monitor_nodes, [nodedown_reason]}), id(true)) end].
%% try without the stacktrace (a catch would build one, whose error_info map has no FullRepr)
arg_call(F) ->
    try F() catch C:R -> {C, R} end.

bif_direct_rows() ->
    MT = is_integer(mono_tail(id(native))),
    %% try without the stacktrace (a catch would build one, whose error_info map has no FullRepr)
    MB = try mono_tail(id(not_a_unit)) catch error:R1 -> R1 end,
    MN = is_integer(erlang:monotonic_time(id(millisecond))),
    XT = try exit_tail(id({sf_exit_tail, 1})) catch exit:R2 -> R2 end,
    {bif_direct_rows, MT, MB, MN, XT, bif_direct_rows2()}.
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
ref_gc(R) ->
    T = {R, list_to_port(id("#Port<0.1>"))},
    erlang:garbage_collect(),
    {T, R}.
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
    %% `element/2` on the reasons returns a fun inside a cell: C9 on FullRepr.closure
    {R0, R1, element(4, R3), element(1, element(2, B1)), element(1, element(2, B2)), EX,
     length(EB), element(1, element(2, EA)), element(1, element(2, EU)), XF}.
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
etf_tags() -> erlang:display(find_attr(sf_etf_tags, erlang:get_module_info(?MODULE, attributes))).
find_attr(K, [{K, _} = A | _]) -> A;
find_attr(K, [_ | T]) -> find_attr(K, T);
find_attr(_, []) -> none.
