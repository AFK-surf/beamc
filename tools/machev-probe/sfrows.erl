-module(sfrows).
-export([main/0, loop/2, id/1, csr_caller/2, csr_callee/2, spec_arith/0, fun_rows/0, spawn_rows/0, sp_child/2]).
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
    SP = spawn_rows(),
    erlang:display({N, T, element(1, E), X, A, L, D, element(1, M), element(1, C), element(1, F), MI, MD, MA, G, SA, FR, SP}),
    ok.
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

%% The spawn and registry builtins (Front C F2 step 6 / R-RT-SPAWN-START; K2's admission half):
%% each through the direct BIF slot and through apply (the module from `id/1`), so the rt-rows
%% report has their C9 / C11 / heap columns.
spawn_rows() ->
    Self = self(),
    E = id(erlang),
    P1 = erlang:spawn(?MODULE, sp_child, [Self, 1]),
    P2 = E:spawn(?MODULE, sp_child, [Self, 2]),
    P3 = E:spawn_link(?MODULE, sp_child, [Self, 3]),
    {P4, M4} = E:spawn_opt(?MODULE, sp_child, [Self, 4], [monitor]),
    P5 = E:spawn_opt(?MODULE, sp_child, [Self, 5], [link]),
    P6 = erlang:spawn_link(?MODULE, sp_child, [Self, 6]),
    P7 = (id(erts_internal)):spawn_system_process(?MODULE, sp_child, [Self, 7]),
    true = E:register(id(sf_reg), P1),
    W = E:whereis(id(sf_reg)),
    W2 = erlang:whereis(sf_reg),
    true = E:unregister(id(sf_reg)),
    U = E:whereis(id(sf_reg)),
    true = erlang:register(sf_reg2, P2),
    true = erlang:unregister(sf_reg2),
    B = (catch E:register(id(sf_reg), not_a_pid)),
    %% registering the caller itself (its own name: a relation, World) and a registered port
    %% (whereis returning a port)
    true = E:register(id(sf_self), self()),
    SW = E:whereis(id(sf_self)) =:= self(),
    true = erlang:unregister(sf_self),
    true = erlang:register(sf_self2, self()),
    true = E:unregister(id(sf_self2)),
    PW = case catch open_port({spawn, "cat"}, []) of
             Port when is_port(Port) ->
                 true = E:register(id(sf_port), Port),
                 R = E:whereis(id(sf_port)) =:= Port,
                 true = E:unregister(id(sf_port)),
                 catch port_close(Port),
                 R;
             Other2 -> {no_port, Other2}
         end,
    T = ets:new(sf_tab, [named_table]),
    TW = (id(ets)):whereis(id(sf_tab)),
    TW2 = ets:whereis(sf_tab),
    %% the raise paths of the registry rows: unregister of a name nobody holds, ets:whereis of a
    %% non-atom (both badarg)
    UB = (catch E:unregister(id(sf_nobody))),
    EB = (catch (id(ets)):whereis(id("not_an_atom"))),
    S = sp_wait(7, 0),
    [P ! stop || P <- [P1, P2, P3, P4, P5, P6, P7]],
    receive {'DOWN', M4, process, P4, _} -> ok end,
    %% `register/2` on a non-process: badarg on OTP (#1809 makes beamrt agree)
    BR = case B of {'EXIT', {badarg, _}} -> badarg; Other -> {accepted, Other} end,
    {S, W =:= P1, W2 =:= P1, U, is_pid(P3), is_pid(P6), is_pid(P7), SW, PW, BR, element(1, element(2, UB)), element(1, element(2, EB)), TW =:= TW2, is_reference(TW2) orelse TW2 =:= T}.
sp_wait(0, Acc) -> Acc;
sp_wait(K, Acc) -> receive {sp, N} -> sp_wait(K - 1, Acc + N) end.
%% the children stay alive until told to stop, so registering one is deterministic
sp_child(Parent, N) -> Parent ! {sp, N}, receive stop -> ok end.
