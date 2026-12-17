-module(sfrows).
-export([main/0, loop/2, id/1, csr_caller/2, csr_callee/2, spec_arith/0, fun_rows/0, bs_rows/0, bs_thunk_rows/0, tl1/1, tl2/1, bs_gc_rows/0, bs_gc_loop/4, sfdup/2, sftake/2]).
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
    BS = bs_rows(),
    BT = bs_thunk_rows(),
    BG = bs_gc_rows(),
    erlang:display({N, T, element(1, E), X, A, L, D, element(1, M), element(1, C), element(1, F), MI, MD, MA, G, SA, FR, BS, BT, BG}),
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
%% C18 / C19 (U-RT-BS-ROWS, #1846): bs_start_match on a heap binary, a sub-binary and a
%% non-binary; bs_match through the runtime (unaligned and wide integers, UTF-8 valid and invalid,
%% floats of 16 / 32 bits, a NaN and an infinity that must not match, a tail at an odd offset).
bs_rows() ->
    B = id(<<1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17>>),
    <<_:3, I:13, _/bits>> = B,
    <<Big:100, _/bits>> = B,
    <<U/utf8, _/binary>> = id(<<"\x{e9}"/utf8, "x">>),
    BadU = case id(<<16#C3, 16#28>>) of <<V/utf8, _/binary>> -> V; _ -> bad_utf8 end,
    <<F32:32/float, _/binary>> = id(<<1.0:32/float, 0>>),
    <<F16:16/float>> = id(<<1.5:16/float>>),
    NaN = case id(<<16#7FC00000:32>>) of <<Fn:32/float>> -> Fn; _ -> no_nan end,
    Inf = case id(<<16#7F800000:32>>) of <<Fi:32/float>> -> Fi; _ -> no_inf end,
    <<_:5, T/bits>> = B,
    Sub = id(binary_part(B, 3, 5)),
    <<S1:8, _/binary>> = Sub,
    NotBin = case id(42) of <<_/binary>> -> yes; _ -> no end,
    {I, Big, U, BadU, F32, F16, NaN, Inf, bit_size(T), S1, NotBin}.
%% C19 on the ops a constant-folding optimizer would otherwise take away (lead 12-17 03:01): the
%% binaries come from the process dictionary, so no match below is known at compile time. INTEGER
%% widths outside 8/16/32/64 (never inlined, `match_read::Read::for_get`), signed, little-endian,
%% 100 bits, an unaligned 32-bit read (the inline read's cold path); BINARY of a fixed byte size
%% (`always_copies`: always the runtime) aligned and not; SKIP of a constant and a variable size;
%% and each against a binary too short to match.
bs_thunk_rows() ->
    put(sf_bits, <<255,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17>>),
    put(sf_short, <<1>>),
    put(sf_n, 13),
    B = get(sf_bits), Sh = get(sf_short), N = get(sf_n),
    <<I13:13, _/bits>> = B,
    <<S13:13/signed, _/bits>> = B,
    <<L24:24/little, _/bits>> = B,
    <<LS40:40/little-signed, _/bits>> = B,
    <<Big:100, _/bits>> = B,
    <<_:1, W32:32, _/bits>> = B,
    IShort = case Sh of <<X13:13, _/bits>> -> X13; _ -> short end,
    IShort100 = case B of <<X200:200, _/bits>> -> X200; _ -> short end,
    <<Bin4:4/binary, _/binary>> = B,
    <<_:3, Bin5:5/binary, _/bits>> = B,
    BShort = case Sh of <<Y4:4/binary, _/binary>> -> Y4; _ -> short end,
    BShortU = case B of <<_:3, Y40:40/binary, _/bits>> -> Y40; _ -> short end,
    <<_:13, R13/bits>> = B,
    <<_:N, RN/bits>> = B,
    SShort = case Sh of <<_:N, Z/bits>> -> Z; _ -> short end,
    %% whole-binary patterns, the shapes hello88's own `bs_match` calls take (R3 12-17:
    %% `beam_lib:make_crypto_key/2` four 8-byte slices, `c:print_md5/1` one 128-bit integer)
    put(sf_16, <<1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16>>), put(sf_15, <<1,2,3,4,5,6,7,8,9,10,11,12,13,14,15>>),
    W16 = get(sf_16), W15 = get(sf_15),
    <<K1:8/binary, K2:8/binary>> = W16,
    <<N128:128>> = W16,
    <<A32:32, B32:32, C32:32, D32:32>> = W16,
    KShort = case W15 of <<Q1:8/binary, Q2:8/binary>> -> {Q1, Q2}; _ -> short end,
    NShort = case W15 of <<M128:128>> -> M128; _ -> short end,
    %% the integer shapes hello88's thunk sites have (R3 12-17, bsops4): hot widths 43 / 43 / 42
    %% (`rand:default_seed/0`), 1 / 11 / 52 (`rand:float2str/1`); cold 8 / 16 / 32 (the inline read's
    %% slow path: unaligned or short), one 32-bit with flags 0x04 (signed) (`beam_lib:extract_atoms/3`)
    <<H1:43, H2:43, H3:42>> = W16,
    put(sf_8, <<16#40091EB851EB851F:64>>), <<Sg:1, Ex:11, Mn:52>> = get(sf_8),
    put(sf_odd, <<1:1, 16#ABCD:16, 16#12345678:32, 7:7>>), Odd = get(sf_odd),
    <<_:1, C16:16, C32s:32/signed, _/bits>> = Odd,
    CShort8 = case Sh of <<_:1, E8:8, _/bits>> -> E8; _ -> short end,
    CShort16 = case Sh of <<E16:16, _/binary>> -> E16; _ -> short end,
    {I13, S13, L24, LS40, Big, W32, IShort, IShort100, Bin4, Bin5, BShort, BShortU,
     bit_size(R13), bit_size(RN), SShort, K1, K2, N128, A32, B32, C32, D32, KShort, NShort,
     H1, H2, H3, Sg, Ex, Mn, C16, C32s, CShort8, CShort16,
     %% GET_TAIL shapes across clauses: compiled inline (SF 12-17 on de4c41c4, no op 8 event);
     %% GET_TAIL reaches the thunk in hello88's `inet_gethost_native` (MACHEV_PROBE_BS_EXTRA)
     tl1(B), tl1(W16), tl2(B), tl2(Odd)}.
tl1(<<1, R/binary>>) -> {one, byte_size(R)};
tl1(<<255, R/binary>>) -> {ff, byte_size(R)};
tl1(<<_, R/binary>>) -> {other, byte_size(R)}.
tl2(Bin) ->
    case Bin of
        <<0, R/bits>> -> {zero, bit_size(R)};
        <<_:4, R/bits>> -> {nibble, bit_size(R)};
        _ -> none
    end.
%% G-GC-ROOTKIND (lead 12-17 03:12): a collection inside `bs_match` itself with the match state
%% live, on a heap binary (16 bytes) and on a ProcBin (200 bytes, off-heap): each iteration
%% allocates garbage and then reads a 128-bit integer (a bignum, allocated by the thunk) and a
%% 43-bit one from the same match context, so some calls collect; C19 then checks the state read
%% through the rebased `base` / `offset` / `end` (`c19-collected-*` counts).
bs_gc_rows() ->
    put(sf_gc_heap, <<1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16, 255,254,253,252,251,250>>),
    put(sf_gc_refc, list_to_binary(sfdup(200, 171))),
    {bs_gc_loop(get(sf_gc_heap), 3000, [], 0), bs_gc_loop(get(sf_gc_refc), 3000, [], 0)}.
bs_gc_loop(_, 0, _, Acc) -> Acc;
bs_gc_loop(Bin, N, Junk, Acc) ->
    J = [{N, [N, N + 1], <<N:64>>} | sftake(40, Junk)],
    <<Big:128, Mid:43, _/bits>> = Bin,
    bs_gc_loop(Bin, N - 1, J, (Acc + (Big rem 7) + Mid) rem 1000003).
%% local helpers: sfrows is compiled alone (no stdlib)
sfdup(0, _) -> [];
sfdup(N, X) -> [X | sfdup(N - 1, X)].
sftake(0, _) -> [];
sftake(_, []) -> [];
sftake(N, [H | T]) -> [H | sftake(N - 1, T)].
