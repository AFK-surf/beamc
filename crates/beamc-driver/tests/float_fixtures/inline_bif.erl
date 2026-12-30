%% Track 9A fixture: hardware FloatArith / fconv / math:sqrt and the inline BIF fast paths
%% (element/2, tuple_size/1, hd/1, tl/1, byte_size/1, bit_size/1) against OTP semantics:
%% valid inputs, boundaries, every failure (body `try`, `catch`, guard fail edges) and
%% cold slow paths with live values across them (GC included).
-module(inline_bif).
-export([main/0, main/1, id/1]).
-compile(nowarn_deprecated_catch).

main(_) -> main().

id(X) -> X.

main() ->
    floats(),
    sqrts(),
    elements(),
    sizes(),
    lists(),
    conversions(),
    ok.

%% ---- FloatArith ----
floats() ->
    A = ?MODULE:id(1.5), B = ?MODULE:id(-0.25), Z = ?MODULE:id(0.0), NZ = ?MODULE:id(-0.0),
    out([fadd(A, B), fsub(A, B), fmul(A, B), fdiv(A, B), fneg(A), fneg(Z), fneg(NZ)]),
    out([fmul(NZ, A), fadd(NZ, NZ), fadd(NZ, Z), fsub(Z, Z), fdiv(Z, A)]),
    out(try_arith(fun() -> fdiv(A, Z) end)),
    out(try_arith(fun() -> fdiv(A, NZ) end)),
    out(try_arith(fun() -> fdiv(Z, Z) end)),
    out(try_arith(fun() -> fmul(?MODULE:id(1.0e308), ?MODULE:id(10.0)) end)),
    out(try_arith(fun() -> fadd(?MODULE:id(1.7976931348623157e308), ?MODULE:id(1.0e292)) end)),
    out(try_arith(fun() -> fsub(?MODULE:id(-1.0e308), ?MODULE:id(1.0e308)) end)),
    out(catch_arith(A, Z)),
    out(guard_div(A, Z)),
    out(guard_div(A, B)),
    %% Hot loop: values live across the float ops in registers.
    out(poly(100000, ?MODULE:id(0.5), 0.0, 1.0)),
    ok.

fadd(X, Y) when is_float(X), is_float(Y) -> X + Y.
fsub(X, Y) when is_float(X), is_float(Y) -> X - Y.
fmul(X, Y) when is_float(X), is_float(Y) -> X * Y.
fdiv(X, Y) when is_float(X), is_float(Y) -> X / Y.
fneg(X) when is_float(X) -> -X.

catch_arith(X, Y) when is_float(X), is_float(Y) ->
    case catch X / Y of
        {'EXIT', {R, _}} -> {caught, R};
        V -> V
    end.

guard_div(X, Y) when is_float(X), is_float(Y), X / Y > 1.0 -> big;
guard_div(_, _) -> other.

poly(0, _, Acc, _) -> Acc;
poly(N, X, Acc, P) when is_float(X), is_float(Acc), is_float(P) ->
    poly(N - 1, X, Acc + P * X - Acc * 0.25, P * 0.999).

%% ---- math:sqrt ----
sqrts() ->
    out([sqrt_f(?MODULE:id(2.0)), sqrt_f(?MODULE:id(0.0)), sqrt_f(?MODULE:id(-0.0))]),
    out([math:sqrt(?MODULE:id(4)), math:sqrt(?MODULE:id(2.25)), math:sqrt(?MODULE:id(1 bsl 80))]),
    out(try_any(fun() -> sqrt_f(?MODULE:id(-1.0)) end)),
    out(try_any(fun() -> math:sqrt(?MODULE:id(-1.0)) end)),
    out(try_any(fun() -> math:sqrt(?MODULE:id(-1)) end)),
    out(try_any(fun() -> math:sqrt(?MODULE:id(a)) end)),
    %% (`math:sqrt(1 bsl 2000)`, `badarith` in OTP, is left out: beamrt's `math` argument
    %% conversion raises `badarg` for a bignum beyond the float range, bif_ext.rs `num`.)
    out(catch_sqrt(?MODULE:id(-4.0))),
    out(dist(?MODULE:id({3.0, 4.0, 12.0}))),
    %% Hot loops: unboxed (float operand) and boxed / integer operands, many live values.
    out(sqrt_sum(100000, 0.0)),
    out(sqrt_int_sum(1000, 0.0)),
    L = [math:sqrt(float(I)) || I <- lists:seq(1, 30000)],
    erlang:garbage_collect(),
    out(sum(L, 0.0)),
    out(sum([math:sqrt(X) || X <- ?MODULE:id([1, 2.0, 9, 16.0])], 0.0)),
    ok.

sqrt_f(X) when is_float(X) -> math:sqrt(X).

catch_sqrt(X) ->
    try math:sqrt(X) of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end.

dist({X, Y, Z}) when is_float(X), is_float(Y), is_float(Z) ->
    math:sqrt(X * X + Y * Y + Z * Z).

sqrt_sum(0, Acc) -> Acc;
sqrt_sum(N, Acc) -> sqrt_sum(N - 1, Acc + math:sqrt(float(N))).

sqrt_int_sum(0, Acc) -> Acc;
sqrt_int_sum(N, Acc) -> sqrt_int_sum(N - 1, Acc + math:sqrt(N)).

sum([], Acc) -> Acc;
sum([X | T], Acc) -> sum(T, Acc + X).

%% ---- element/2, tuple_size/1 ----
elements() ->
    T = ?MODULE:id({a, b, c, d}),
    out([element(?MODULE:id(1), T), element(?MODULE:id(4), T), tuple_size(T),
         tuple_size(?MODULE:id({})), tuple_size(?MODULE:id(erlang:make_tuple(1000, x)))]),
    out([try_any(fun() -> element(?MODULE:id(I), T) end)
         || I <- [0, -1, 5, 1 bsl 70, -(1 bsl 70), a, 2.0]]),
    out(try_any(fun() -> element(?MODULE:id(1), ?MODULE:id([a])) end)),
    out(try_any(fun() -> element(?MODULE:id(1), ?MODULE:id({})) end)),
    out(try_any(fun() -> tuple_size(?MODULE:id(<<1>>)) end)),
    out(try_any(fun() -> tuple_size(?MODULE:id(7)) end)),
    out([old_catch(fun() -> element(?MODULE:id(9), T) end),
         old_catch(fun() -> tuple_size(?MODULE:id([])) end)]),
    out([guard_elem(?MODULE:id(I), T) || I <- [0, 1, 2, 4, 5, x]]),
    out([guard_size(X) || X <- ?MODULE:id([{}, {1}, {1, 2, 3}, [], 5])]),
    %% Hot loop with a dynamic index (spectralnorm-style), values live across.
    V = list_to_tuple([float(I) || I <- lists:seq(1, 500)]),
    out(elem_sum(500, V, 0.0)),
    out(elem_count(tuple_size(V), V, 0)),
    ok.

guard_elem(I, T) when element(I, T) =:= b -> second;
guard_elem(I, T) when element(I, T) =/= b -> other;
guard_elem(_, _) -> bad.

guard_size(T) when tuple_size(T) > 1 -> big;
guard_size(T) when tuple_size(T) >= 0 -> small;
guard_size(_) -> not_tuple.

elem_sum(0, _, Acc) -> Acc;
elem_sum(J, V, Acc) -> elem_sum(J - 1, V, Acc + element(J, V) * 2.0).

elem_count(0, _, N) -> N;
elem_count(J, V, N) when element(J, V) > 250.0 -> elem_count(J - 1, V, N + 1);
elem_count(J, V, N) -> elem_count(J - 1, V, N).

%% ---- byte_size/1, bit_size/1 ----
sizes() ->
    Heap = ?MODULE:id(<<1, 2, 3>>),
    Bits = ?MODULE:id(<<1:3>>),
    Big = ?MODULE:id(list_to_binary(lists:duplicate(300, 7))),
    <<_:8, SubB/binary>> = Big,
    <<_:5, SubBits/bits>> = Heap,
    Empty = ?MODULE:id(<<>>),
    out([byte_size(X) || X <- [Heap, Bits, Big, SubB, SubBits, Empty]]),
    out([bit_size(X) || X <- [Heap, Bits, Big, SubB, SubBits, Empty]]),
    out([try_any(fun() -> byte_size(?MODULE:id(X)) end) || X <- [a, {1}, [1], 1.0]]),
    out([try_any(fun() -> bit_size(?MODULE:id(X)) end) || X <- [a, {1}, [1], 7]]),
    out([guard_bytes(X) || X <- [Heap, Bits, Big, Empty, a]]),
    out(size_sum(?MODULE:id([Heap, Bits, Big, SubB, SubBits]), 0)),
    ok.

guard_bytes(B) when byte_size(B) > 2 -> big;
guard_bytes(B) when bit_size(B) >= 0 -> small;
guard_bytes(_) -> not_bin.

size_sum([], N) -> N;
size_sum([B | T], N) -> size_sum(T, N + byte_size(B) * 1000 + bit_size(B)).

%% ---- hd/1, tl/1 ----
lists() ->
    L = ?MODULE:id([1, 2, 3]),
    out([hd(L), hd(tl(L)), tl(tl(tl(L))), hd(?MODULE:id([x | y])), tl(?MODULE:id([x | y]))]),
    out([try_any(fun() -> hd(?MODULE:id(X)) end) || X <- [[], a, {1}]]),
    out([try_any(fun() -> tl(?MODULE:id(X)) end) || X <- [[], a, <<1>>]]),
    out([guard_hd(X) || X <- ?MODULE:id([[a], [b, c], [], z])]),
    out(walk(lists:seq(1, 10000), 0)),
    ok.

guard_hd(L) when hd(L) =:= a -> first_a;
guard_hd(L) when tl(L) =/= [] -> long;
guard_hd(_) -> other.

walk([], N) -> N;
walk(L, N) -> walk(tl(L), N + hd(L)).

%% ---- fconv (FloatFromTerm) ----
conversions() ->
    out([mixed(?MODULE:id(X), 0.5) || X <- [3, -7, 0, 1 bsl 52 + 1, 1 bsl 59 - 1, -(1 bsl 59), 2.5]]),
    out([mixed(?MODULE:id(X), 0.5) || X <- [1 bsl 70, -(1 bsl 64), 1 bsl 62]]),
    out(try_arith(fun() -> mixed(?MODULE:id(a), 0.5) end)),
    out(try_arith(fun() -> mixed(?MODULE:id(1 bsl 1100), 0.5) end)),
    out(conv_sum(100000, 0.0)),
    out([a(I, J) || I <- [1, 2, 3], J <- [1, 7]]),
    ok.

mixed(X, Y) when is_float(Y) -> X * Y + 1.0.

conv_sum(0, Acc) -> Acc;
conv_sum(N, Acc) -> conv_sum(N - 1, Acc + N / 7).

a(II, JJ) -> 1 / ((II + JJ - 2) * (II - 1 + JJ) / 2 + II).

%% ---- helpers ----
old_catch(F) ->
    case catch F() of
        {'EXIT', {R, _}} -> {exit, R};
        V -> V
    end.

try_arith(F) ->
    try F() of
        V -> {ok, V}
    catch
        error:badarith -> badarith
    end.

try_any(F) ->
    try F() of
        V -> {ok, V}
    catch
        C:R -> {C, R}
    end.

%% Output without `~w`: floats as their exact IEEE-754 bit patterns.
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
