%% Track 8C fixture: unboxed F64 pipeline (box/unbox cancellation, F64 Dual ABI params and
%% returns, loop-carried F64 phis, inline FloatBox/FloatUnbox) against OTP float semantics.
-module(float_opt).
-export([main/0, main/1]).

main(_) -> main().

main() ->
    %% Loop-carried float accumulator (F64 phi) through a local loop with an F64 param.
    out(acc(1000, 0.0)),
    out(acc(0, 0.0)),
    %% F64 return of a local function, used in arithmetic and in a list.
    out([half(float(I)) || I <- lists:seq(1, 5)]),
    out(half(3.0) * 2.0 + quarter(1.0)),
    %% Box/unbox across a BIF call (math:sqrt) and tuple-of-float construction.
    out(step({1.0, 2.0, 3.0}, 0.5)),
    out(dist({0.0, 0.0, 0.0}, {3.0, 4.0, 12.0})),
    %% OTP edge cases: badarith on division by zero and on overflow to infinity.
    out(catch_arith(fun() -> fdiv(1.0, zero()) end)),
    out(catch_arith(fun() -> fmul(1.0e308, ten()) end)),
    out(catch_arith(fun() -> fdiv(zero(), zero()) end)),
    out(catch_arith(fun() -> fsub(-1.0e308, 1.0e308) end)),
    %% -0.0 vs 0.0: exactly different (=:=), arithmetically equal (==).
    Neg = neg_zero(),
    out({Neg =:= +0.0, Neg == +0.0, Neg}),
    out([X * -1.0 || X <- [+0.0, 1.5]]),
    %% Many boxed floats live across GCs.
    L = [float(I) * 0.5 || I <- lists:seq(1, 20000)],
    erlang:garbage_collect(),
    out(sum(L, 0.0)),
    out(mean(L)),
    %% Mixed integer / float accumulation goes through the generic clone.
    out(mixed([1, 2.5, 3, 4.25], 0)),
    ok.

%% Output without `~w` (beamrt's `io_lib:write` is incomplete): floats as their exact
%% IEEE-754 bit patterns (two 32-bit halves).
out(T) -> io:put_chars([fmt(T), "\n"]).

fmt(X) when is_float(X) ->
    <<H:32, L:32>> = <<X/float>>,
    ["f:", integer_to_list(H), ":", integer_to_list(L)];
fmt(X) when is_integer(X) -> integer_to_list(X);
fmt(X) when is_atom(X) -> atom_to_list(X);
fmt(T) when is_tuple(T) -> ["{", join(tuple_to_list(T)), "}"];
fmt(L) when is_list(L) -> ["[", join(L), "]"].

join([]) -> [];
join([X]) -> fmt(X);
join([X | T]) -> [fmt(X), "," | join(T)].

acc(0, X) -> X;
acc(N, X) -> acc(N - 1, X + 1.0 / float(N)).

half(X) when is_float(X) -> X / 2.0.
quarter(X) when is_float(X) -> half(half(X)).

step({X, Y, Z}, Dt) when is_float(X), is_float(Y), is_float(Z), is_float(Dt) ->
    D = math:sqrt(X * X + Y * Y + Z * Z),
    {X + Dt * D, Y - Dt * D, Z * D}.

dist({X1, Y1, Z1}, {X2, Y2, Z2}) when is_float(X1), is_float(Y1), is_float(Z1),
                                      is_float(X2), is_float(Y2), is_float(Z2) ->
    Dx = X1 - X2, Dy = Y1 - Y2, Dz = Z1 - Z2,
    math:sqrt(Dx * Dx + Dy * Dy + Dz * Dz).

fdiv(A, B) when is_float(A), is_float(B) -> A / B.
fmul(A, B) when is_float(A), is_float(B) -> A * B.
fsub(A, B) when is_float(A), is_float(B) -> A - B.

zero() -> erlang:list_to_float("0.0").
ten() -> erlang:list_to_float("10.0").
neg_zero() -> erlang:list_to_float("-0.0").

catch_arith(F) ->
    try F() of
        V -> {ok, V}
    catch
        error:badarith -> badarith
    end.

sum([], A) -> A;
sum([X | T], A) when is_float(X), is_float(A) -> sum(T, A + X).

mean(L) -> sum(L, 0.0) / length(L).

mixed([], A) -> A;
mixed([X | T], A) -> mixed(T, A + X).
