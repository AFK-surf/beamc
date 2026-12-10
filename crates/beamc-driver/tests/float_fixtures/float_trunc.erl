%% Track 11C fixture: `trunc/1` of a certain float (`PrimOp::FloatTrunc` on an unboxed F64 in an
%% FP register) against OTP: the fixnum boundary `[-2^59, 2^59 - 1]` on both sides (`-2^59`
%% stays on the fast path, `2^59` does not), `±2^63`, `±2^64`, `±DBL_MAX`, `-0.0`,
%% subnormals; bignum results on the cold path with unboxed floats live in FP registers
%% across it (GC included); `fasta`'s `select_random` shape.
-module(float_trunc).
-export([main/0, main/1, id/1]).

main(_) -> main().

id(X) -> X.

main() ->
    %% `X / 1` is certainly a float: FloatFromTerm + FloatArith(Div), then FloatTrunc.
    out([tf(?MODULE:id(X)) || X <- [3.9, -3.9, 0.0, -0.0, 0.5, -0.5, 1.0, -1.0, 2.9999999999999996,
                                    5.0e-324, -5.0e-324, 2.2250738585072014e-308, 123456789.987654321]]),
    out([tf(?MODULE:id(X)) || X <- [576460752303423424.0, -576460752303423424.0,
                                    576460752303423488.0, -576460752303423488.0,
                                    576460752303423616.0, -576460752303423616.0,
                                    288230376151711744.0, -288230376151711744.5,
                                    1152921504606846976.0, -1152921504606846976.0]]),
    out([tf(?MODULE:id(X)) || X <- [9223372036854775808.0, -9223372036854775808.0,
                                    9223372036854774784.0, -9223372036854774784.0,
                                    18446744073709551616.0, -18446744073709551616.0,
                                    1.0e30, -1.0e30, 1.0e308, -1.0e308,
                                    1.7976931348623157e308, -1.7976931348623157e308]]),
    %% Integers converted to floats (exact and rounded), then truncated.
    out([tf(?MODULE:id(X)) || X <- [0, 7, -7, 576460752303423487, -576460752303423488, 1 bsl 59,
                                    (1 bsl 63) - 1, -(1 bsl 63), 1 bsl 64, -(1 bsl 70)]]),
    %% Bignums rounded once, to nearest, ties to even (OTP `big_to_double`): above half an
    %% ulp, ties with an even and an odd mantissa, a sticky bit in a far word, negative, the
    %% largest finite, then rounding up to 2^1024 and 1025 bits (`badarith`).
    out([tf(?MODULE:id(X)) || X <- [(1 bsl 117) + (1 bsl 64) + 1, (1 bsl 117) + (1 bsl 64),
                                    (1 bsl 117) + (1 bsl 65) + (1 bsl 64),
                                    (1 bsl 600) + (1 bsl 547) + 1,
                                    -((1 bsl 117) + (1 bsl 64) + 1),
                                    (1 bsl 1024) - (1 bsl 970) - 1]]),
    out([try tf(?MODULE:id(X)) catch error:E -> E end
         || X <- [(1 bsl 1024) - (1 bsl 970), -((1 bsl 1024) - (1 bsl 970)), 1 bsl 1024]]),
    out(live_loop(?MODULE:id(3000), ?MODULE:id(0.5), 0.0, 0)),
    out(select(?MODULE:id(42), ?MODULE:id(200000), 0)),
    ok.

tf(X) -> trunc(X / 1).

%% Unboxed floats live across fast and slow (bignum, allocating) truncations.
live_loop(0, _, FAcc, IAcc) -> {FAcc, IAcc};
live_loop(N, F, FAcc, IAcc) ->
    A = N * F,
    B = A * 1.0e17,
    C = A + 0.25,
    T1 = trunc(B / 1),
    T2 = trunc(C * 3.0),
    T3 = trunc(-B * 7.0),
    live_loop(N - 1, F, FAcc + A + C * 0.5, IAcc + (T1 rem 1000003) + T2 + (T3 rem 999983)).

%% `fasta`'s generator: `trunc(Seed / IM * PREC)` per step.
-define(IM, 139968).
-define(IA, 3877).
-define(IC, 29573).
-define(PREC, 100000).
select(S, 0, Acc) -> {S, Acc};
select(S, N, Acc) ->
    S2 = (S * ?IA + ?IC) rem ?IM,
    R = trunc(S2 / ?IM * ?PREC),
    select(S2, N - 1, Acc + R).

out(T) -> io:put_chars([fmt(T), "\n"]).

fmt(X) when is_float(X) ->
    <<H:32, L:32>> = <<X/float>>,
    ["f:", integer_to_list(H), ":", integer_to_list(L)];
fmt(X) when is_integer(X) -> integer_to_list(X);
fmt(X) when is_atom(X) -> atom_to_list(X);
fmt(T) when is_tuple(T) -> ["{", join(tuple_to_list(T)), "}"];
fmt([]) -> "[]";
fmt(L) when is_list(L) -> ["[", join(L), "]"];
fmt(_) -> "?".

join([]) -> [];
join([X]) -> fmt(X);
join([X | T]) -> [fmt(X), "," | join(T)].
