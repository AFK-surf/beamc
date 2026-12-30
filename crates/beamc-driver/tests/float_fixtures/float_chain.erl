%% Track 12A fixture: finiteness-check elision. Float expressions written on one line (one
%% `line` marker) overflow to infinity / NaN at their first, middle or last operation; the
%% `badarith` must come out exactly as OTP raises it: same class and reason, same handler
%% (`try`, `catch`, guard fail edge to the next clause), and nothing that follows the
%% overflowing operation (a message send, a later line) may happen first. (Stack-trace
%% frames and lines are not printed: beamc's differ from OTP's for BIF frames and for code
%% before a block's first `line` marker, with or without the elision.)
-module(float_chain).
-export([main/0, main/1, id/1]).
-compile(nowarn_deprecated_catch).

main(_) -> main().

id(X) -> X.

-define(BIG, 1.0e308).

main() ->
    Xs = [?MODULE:id(X) || X <- [1.5, -2.25, 1.0e300, ?BIG, -?BIG, 1.0e-300, 0.0, -0.0]],
    out([t(fun() -> chain(X, Y) end) || X <- Xs, Y <- Xs]),
    out([t(fun() -> mixed(X, Y) end) || X <- Xs, Y <- Xs]),
    out([t(fun() -> divs(X, Y) end) || X <- Xs, Y <- Xs]),
    out([t(fun() -> sq(X) end) || X <- Xs]),
    out([catch_c(X, Y) || X <- Xs, Y <- Xs]),
    out([guard_g(X, Y) || X <- Xs, Y <- Xs]),
    out([effect(X) || X <- Xs]),
    out(t(fun() -> loop(?MODULE:id(1000), 1.0, 0.0) end)),
    out(t(fun() -> loop(?MODULE:id(1000), 1.0e300, 0.0) end)),
    ok.

%% `X * X` overflows first (Y irrelevant), or `+ Y * 1.0e10`, or the final `* 2.0`.
chain(X, Y) -> (X * X - Y + Y * 1.0e10) * 2.0 - X.

%% Two lines: the overflow of the first must report line A, not line B.
mixed(X, Y) ->
    A = X * 1.0e10 + Y,
    B = A * A - X * Y,
    B / 3.0.

%% Division: overflow in the dividend chain, division by zero, tiny divisor.
divs(X, Y) -> (X * 1.0e8 + 1.0) / (Y * 1.0e-8) - (X / (Y + 1.0)).

sq(X) -> math:sqrt(X * X * X + 1.0) * (2.0 - X).

catch_c(X, Y) ->
    case catch (X * Y * 1.0e300 + X) of
        {'EXIT', {R, [_ | _]}} -> {'EXIT', R};
        V -> V
    end.

guard_g(X, Y) when X * Y * 1.0e300 - X > 0.0 -> pos;
guard_g(X, Y) when (X + Y) * 1.0e300 * 1.0e10 =< 0.0 -> nonpos;
guard_g(_, _) -> neither.

%% A send after the overflowing multiply in the same line must not happen.
effect(X) ->
    Self = self(),
    R = t(fun() -> Self ! {sent, X * 1.0e300 * 1.0e10} end),
    receive {sent, V} -> {R, got, V} after 0 -> {R, none} end.

loop(0, X, Acc) -> {X, Acc};
loop(N, X, Acc) -> loop(N - 1, X * 1.0001 - 0.5 * X / 2.0, Acc + X * X + 1.0).

t(F) ->
    try F() of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end.

out(T) -> io:put_chars([fmt(T), "\n"]).

fmt(X) when is_float(X) ->
    <<H:32, L:32>> = <<X/float>>,
    ["f:", integer_to_list(H), ":", integer_to_list(L)];
fmt(X) when is_integer(X) -> integer_to_list(X);
fmt(X) when is_atom(X) -> atom_to_list(X);
fmt(T) when is_tuple(T) -> ["{", join(tuple_to_list(T)), "}"];
fmt(B) when is_bitstring(B) -> ["<<", integer_to_list(bit_size(B)), ">>"];
fmt([]) -> "[]";
fmt(L) when is_list(L) -> ["[", join(L), "]"];
fmt(_) -> "?".

join([]) -> [];
join([X]) -> fmt(X);
join([X | T]) -> [fmt(X), "," | join(T)].
