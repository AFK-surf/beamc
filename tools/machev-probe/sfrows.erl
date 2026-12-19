-module(sfrows).
-export([main/0, loop/2, id/1, bifcmp_rows/0, csr_caller/2, csr_callee/2, spec_arith/0, fun_rows/0, etf_tags/0,
         relocfn_outer/1, relocfn_inner/2, exit_victim/2, self_exit_victim/1]).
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
    G = csr_caller(id(7), 40),
    SA = spec_arith(),
    FR = fun_rows(),
    RF = relocfn_rows(),
    EX = exit_rows(),
    BC = bifcmp_rows(),
    etf_tags(),
    erlang:display({N, T, element(1, E), X, A, L, D, element(1, M), element(1, C), element(1, F), MI, MD, MA, G, SA, FR, RF, EX, BC}),
    %% ROW-UNPROBED-HALT-2: erlang:halt/2 under the probe, an illegal status (badarg, the call
    %% returns raised) and then a legal one, which ends the instance (status 0, so run.sh's run of
    %% the executable still succeeds)
    %% (try without the stacktrace: a catch would build one, whose error_info map has no FullRepr)
    erlang:display({halt_badarg, try erlang:halt(id(not_a_status), []) catch error:R -> R end}),
    erlang:halt(id(0), []).
%% C26 (R-RT-NC-VIEW): term comparisons the compiler sends to beamrt_bif_cmp (the B_BIFCMP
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
    {R1, R2, Q}.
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
%% parent traps exits over a link (no monitor: a reference is not FullRepr, C9) and no receive in
%% the loop (RecvPeek's fast path returns with an exit pending, A2, observed elsewhere).
exit_rows() ->
    Old = process_flag(trap_exit, true),
    P = spawn_link(?MODULE, exit_victim, [self(), 0]),
    receive {victim_started, P} -> ok end,
    exit(P, sf_exit_signal),
    R = receive {'EXIT', P, Why} -> Why end,
    %% the exit fetched inside an ApplyMfaPacked call: erlang:exit/2 to itself through
    %% erlang:apply/3 (a process not trapping exits takes its own signal and dies in the BIF)
    Q = spawn_link(?MODULE, self_exit_victim, [3]),
    R2 = receive {'EXIT', Q, Why2} -> Why2 end,
    process_flag(trap_exit, Old),
    {R, R2}.
%% a loop, not a tail call: a cold function's apply takes the ApplyMfa thunk, not ApplyMfaPacked
self_exit_victim(N) ->
    {F, A} = case N of 0 -> {exit, [self(), sf_self_exit]}; _ -> {phash2, [N]} end,
    _ = erlang:apply(id(erlang), id(F), A),
    self_exit_victim(N - 1).
exit_victim(Parent, 0) ->
    Parent ! {victim_started, self()},
    exit_victim(Parent, 1);
exit_victim(Parent, N) ->
    _ = erlang:apply(id(erlang), id(phash2), [{N, Parent}]),
    exit_victim(Parent, N + 1).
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
    %% `element/2` on the reasons returns a fun inside a cell: C9 on FullRepr.closure
    {R0, R1, element(4, R3), element(1, element(2, B1)), element(1, element(2, B2)), EX}.

%% U-MODULE-INFO-ETF: run.sh rewrites this module's Attr chunk (etf_attr.py) to one attribute whose
%% ETF uses every tag the certified build admits; module_info(attributes) decodes it through
%% beamrt's module_info_etf (C9 on the call; the printed value is compared with OTP's).
etf_tags() -> erlang:display(find_attr(sf_etf_tags, erlang:get_module_info(?MODULE, attributes))).
find_attr(K, [{K, _} = A | _]) -> A;
find_attr(K, [_ | T]) -> find_attr(K, T);
find_attr(_, []) -> none.
