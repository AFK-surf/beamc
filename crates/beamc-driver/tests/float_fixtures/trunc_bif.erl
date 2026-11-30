%% Track 10A fixture: inline `erlang:trunc/1`, `rem/2` and `div/2` (small integer → itself, boxed float with
%% |x| < 2^59 → hardware truncation) against OTP semantics: signs, -0.0, the 2^59 fixnum
%% boundary on both sides, huge floats and bignums (slow path, bignum results), non-numbers
%% (`badarg` through `try`, `catch` and guard fail edges), and a loop with live values and
%% boxed results across the slow path (GC included).
-module(trunc_bif).
-export([main/0, main/1, id/1]).
-compile(nowarn_deprecated_catch).

main(_) -> main().

id(X) -> X.

main() ->
    out([t(?MODULE:id(X)) || X <- [3.9, -3.9, 0.0, -0.0, 0.5, -0.5, 1.0, -1.0, 2.9999999999999996,
                                   1.0e-300, -1.0e-300, 123456789.987654321]]),
    out([t(?MODULE:id(X)) || X <- [0, 42, -42, 576460752303423487, -576460752303423488]]),
    %% 2^59 boundary: largest double below 2^59 (fast), 2^59 itself and -2^59 (slow), above.
    out([t(?MODULE:id(X)) || X <- [576460752303423424.0, -576460752303423424.0,
                                   576460752303423488.0, -576460752303423488.0,
                                   576460752303423616.0, -576460752303423616.0,
                                   288230376151711744.0, -288230376151711744.5]]),
    out([t(?MODULE:id(X)) || X <- [1.0e30, -1.0e30, 1.7976931348623157e308, 9.0e18, -9.3e18]]),
    out([t(?MODULE:id(X)) || X <- [1 bsl 64, -(1 bsl 70), 1 bsl 59, -(1 bsl 59) - 1]]),
    out([try_any(fun() -> t(?MODULE:id(X)) end) || X <- [foo, <<1>>, [], {1.5}, "1.5", self()]]),
    out([catch_t(?MODULE:id(X)) || X <- [bar, 2.5, 7]]),
    out([guard_t(?MODULE:id(X)) || X <- [3.5, 2.9, -10.1, 1 bsl 80, baz, 4]]),
    out(sum_loop(?MODULE:id(200000), ?MODULE:id(0.75), 0, [])),
    out(mixed_loop(?MODULE:id(5000), 0)),
    divrem(),
    ok.

%% ---- rem / div (small fast path; zero / -1 divisors, bignums, floats: the BIF) ----
divrem() ->
    Ps = [{7, 2}, {-7, 2}, {7, -2}, {-7, -2}, {0, 5}, {5, 7}, {576460752303423487, 3},
          {-576460752303423488, 7}, {-576460752303423488, -1}, {576460752303423487, -1},
          {123456789012345678901234567890, 97}, {100, 1 bsl 70}, {-(1 bsl 80), -(1 bsl 3)}],
    out([{r(?MODULE:id(A), ?MODULE:id(B)), d(?MODULE:id(A), ?MODULE:id(B))} || {A, B} <- Ps]),
    out([try_any(fun() -> r(?MODULE:id(A), ?MODULE:id(B)) end) || {A, B} <- [{1, 0}, {1.0, 2}, {3, 2.0}, {a, 1}, {0, 0}]]),
    out([try_any(fun() -> d(?MODULE:id(A), ?MODULE:id(B)) end) || {A, B} <- [{1, 0}, {1.0, 2}, {3, 2.0}, {a, 1}]]),
    out(lcg(?MODULE:id(42), ?MODULE:id(300000), 0)).

r(A, B) -> A rem B.
d(A, B) -> A div B.

%% fasta's generator: rem in a hot loop with a live accumulator.
lcg(S, 0, Acc) -> {S, Acc};
lcg(S, N, Acc) ->
    S2 = (S * 3877 + 29573) rem 139968,
    lcg(S2, N - 1, Acc + S2 div 1000).

t(X) -> trunc(X).

catch_t(X) ->
    case catch trunc(X) of
        {'EXIT', {R, _}} -> {caught, R};
        V -> V
    end.

guard_t(X) when trunc(X) > 3 -> big;
guard_t(X) when trunc(X) =< 3 -> small;
guard_t(_) -> not_a_number.

%% Fast path in a loop, with a live list of boxed results and a float accumulator.
sum_loop(0, _, Acc, L) -> {Acc, length(L), lists:sum(L)};
sum_loop(N, F, Acc, L) ->
    X = N * F,
    T = trunc(X),
    L2 = case N rem 1000 of 0 -> [X | L]; _ -> L end,
    sum_loop(N - 1, F, Acc + T, L2).

%% Fast and slow paths interleaved (bignum results allocate) with values live across.
mixed_loop(0, Acc) -> Acc;
mixed_loop(N, Acc) ->
    Big = N * 1.0e20,
    Small = N / 3,
    A = trunc(Big),
    B = trunc(Small),
    C = trunc(N),
    mixed_loop(N - 1, Acc + (A rem 1000003) + B + C).

try_any(F) ->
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
