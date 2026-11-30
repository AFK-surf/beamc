%% Track 7B F2: more than 16 x registers end to end (closures with 21 and 39 slots,
%% 30-argument local functions with rotating tail calls, apply/2,3, spawn/3), under GC
%% pressure. Expected output = OTP 29.1.2 `erl -noshell -s e2e_f2 main -s init stop`.
-module(e2e_f2).
-export([main/0, f30/30, spawned/25]).

%% Rotates its 30 arguments N times (tail call: a parallel move with a 30-cycle).
rot(0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30) -> [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30];
rot(N, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30) ->
    _ = lists:seq(1, 50),
    rot(N - 1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A1).

f30(A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30) ->
    L = [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30],
    {lists:sum([X || X <- L, is_integer(X)]), length(L), A30}.

spawned(A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25) ->
    receive {From, Ref} -> From ! {Ref, A1 + A25, length([A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25])} end.

garbage(0, Acc) -> length(Acc);
garbage(N, Acc) -> garbage(N - 1, [{N, [N, N]} | Acc]).

main() ->
    Vs = lists:seq(1, 40),
    [V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12, V13, V14, V15, V16, V17, V18, V19, V20, V21, V22, V23, V24, V25, V26, V27, V28, V29, V30, V31, V32, V33, V34, V35, V36, V37, V38 | _] = Vs,
    %% 1 user argument + 38 free variables (l4h `sbx@sandboxes` shape).
    F39 = fun(X) -> X + V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11 + V12 + V13 + V14 + V15 + V16 + V17 + V18 + V19 + V20 + V21 + V22 + V23 + V24 + V25 + V26 + V27 + V28 + V29 + V30 + V31 + V32 + V33 + V34 + V35 + V36 + V37 + V38 end,
    %% 20 user arguments + 1 free variable (OTP `dbg_ieval` shape).
    K = hd(Vs) * 1000,
    F21 = fun(B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20) -> K + B1 + B2 + B3 + B4 + B5 + B6 + B7 + B8 + B9 + B10 + B11 + B12 + B13 + B14 + B15 + B16 + B17 + B18 + B19 + B20 end,
    _ = garbage(20000, []),
    erlang:display(F39(5)),
    erlang:display(F21(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20)),
    erlang:display(apply(F21, lists:seq(1, 20))),
    erlang:display(erlang:apply(F39, [7])),
    erlang:display(rot(7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30)),
    erlang:display(f30(1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225, 256, 289, 324, 361, 400, 441, 484, 529, 576, 625, 676, 729, 784, 841, 900)),
    erlang:display(apply(e2e_f2, f30, lists:seq(101, 130))),
    erlang:display(erlang:apply(fun f30/30, lists:seq(1, 30))),
    Big = [lists:seq(1, I) || I <- lists:seq(1, 30)],
    erlang:display(lists:sum([length(L) || L <- tuple_to_list(f30_tuple(Big))])),
    Ref = make_ref(),
    P = spawn(e2e_f2, spawned, lists:seq(1, 25)),
    P ! {self(), Ref},
    erlang:display(receive {Ref, S, Len} -> {S, Len} after 5000 -> timeout end),
    done.

f30_tuple([A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30]) ->
    _ = garbage(5000, []),
    {A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30}.
