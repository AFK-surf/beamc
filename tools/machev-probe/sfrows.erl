-module(sfrows).
-export([main/0, loop/2, id/1, csr_caller/2, csr_callee/2, spec_arith/0, fun_rows/0, fun_slow/0]).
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
    FS = fun_slow(),
    erlang:display({N, T, element(1, E), X, A, L, D, element(1, M), element(1, C), element(1, F), MI, MD, MA, G, SA, FR, FS}),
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
%% MakeFun's slow paths (C16 `slow`): the first closure of each x-entry misses `PUB_FUN_CACHE`
%% (`@os_body` -> `make_fun_impl`), and 2000 three-capture closures kept live fill the young block,
%% so some `beamrt_make_fun_thunk` finds `heap_top + 5 words > heap_limit` and takes `make_fun_impl`
%% with `alloc_words` spilling to an overflow fragment. The captures are small integers and an
%% atom: a closure that captured `Acc` (the list of the earlier closures) made every capture a
%% tree of all earlier closures, which C16 decodes node by node through gdb (exponential in N:
%% the 100-closure run hit GitHub's 6-hour job limit, run 50047344945).
fun_slow() ->
    Fs = fun_slow(id(2000), id(a), []),
    call_all(Fs, 0).
%% sfrows is compiled alone (closed world: no `lists`), so the closures are applied by hand
call_all([], Acc) -> Acc;
call_all([G | Gs], Acc) -> call_all(Gs, Acc + G()).
fun_slow(0, _, Acc) -> Acc;
fun_slow(N, T, Acc) ->
    M = -N,
    fun_slow(N - 1, T, [fun() -> tuple_size({N, T, M}) end | Acc]).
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
