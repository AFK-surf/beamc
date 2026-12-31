%% Track 12A fixture: inline `band`/`bor`/`bxor`/`bnot`/`bsl`/`bsr` (two small integers, or a
%% small shifted by a constant) against OTP semantics: signs, the 2^59 fixnum boundary on
%% both sides (bignum results from the slow path), shift amounts 0, 1, 59, 60, 63, 64, 100
%% and negative ones, variable shift amounts, bignum operands, non-integers (`badarith`
%% through `try`, `catch` and guard fail edges), and loops with live values and allocation
%% across the slow path (GC included).
-module(bitwise_bif).
-export([main/0, main/1, id/1]).
-compile(nowarn_deprecated_catch).

main(_) -> main().

id(X) -> X.

-define(MAXS, 576460752303423487).
-define(MINS, -576460752303423488).

ints() ->
    [0, 1, -1, 2, -2, 7, -7, 255, -256, 16#5555, 16#ABCD, 1 bsl 40, -(1 bsl 40),
     ?MAXS, ?MINS, ?MAXS - 1, ?MINS + 1, 1 bsl 58, -(1 bsl 58),
     ?MAXS + 1, ?MINS - 1, 1 bsl 64, -(1 bsl 70), (1 bsl 100) + 12345].

main() ->
    Is = [?MODULE:id(I) || I <- ints()],
    out([{A band B, A bor B, A bxor B} || A <- Is, B <- Is]),
    out([bnot A || A <- Is]),
    out([{A bsl 0, A bsl 1, A bsl 3, A bsl 17, A bsl 59, A bsl 60, A bsl 63, A bsl 64} || A <- Is]),
    out([{A bsl -1, A bsl -4, A bsl -59, A bsl -60, A bsl -100} || A <- Is]),
    out([{A bsr 0, A bsr 1, A bsr 3, A bsr 17, A bsr 58, A bsr 59, A bsr 60, A bsr 63,
          A bsr 64, A bsr 100} || A <- Is]),
    out([{A bsr -1, A bsr -2, A bsr -59, A bsr -64} || A <- Is]),
    out([{A bsl S, A bsr S} || A <- Is, S <- [?MODULE:id(X) || X <- [0, 1, 5, 58, 59, 60, -3, 70]]]),
    out([try_any(fun() -> F(?MODULE:id(X)) end)
         || X <- [foo, 1.5, <<1>>, [], {1}, 1 bsl 80],
            F <- [fun(Y) -> Y band 3 end, fun(Y) -> 3 bor Y end, fun(Y) -> Y bxor 1 end,
                  fun(Y) -> bnot Y end, fun(Y) -> Y bsl 2 end, fun(Y) -> Y bsr 2 end]]),
    out([try_any(fun() -> F(?MODULE:id(X)) end)
         || X <- [foo, 1.5, <<1>>, [], {1}],
            F <- [fun(Y) -> 1 bsl Y end, fun(Y) -> 1 bsr Y end]]),
    out([catch_b(?MODULE:id(X)) || X <- [bar, 2.5, 7, -8, 1 bsl 70]]),
    out([guard_b(?MODULE:id(X)) || X <- [3, 4, 2.0, baz, -5, 1 bsl 90, ?MAXS]]),
    out(bits_loop(?MODULE:id(200000), 0, 1, [])),
    out(pack_loop(?MODULE:id(5000), 0, 7, [])),
    ok.

catch_b(X) ->
    case catch (X bsl 1) + (X band 5) of
        {'EXIT', {R, _}} -> {'EXIT', R};
        V -> V
    end.

guard_b(X) when X band 1 =:= 1, X bsr 1 > 0 -> {odd_pos, X};
guard_b(X) when (X bxor 0) < 0 -> {neg, X};
guard_b(X) when is_integer(X bor 0) -> {other_int, X};
guard_b(X) -> {no, X}.

%% Live values across the inline ops and their slow paths: accumulates both small and bignum
%% results and keeps a list (allocation, GC).
bits_loop(0, Acc, H, L) -> {Acc, H, length(L), lists:sublist(L, 5)};
bits_loop(N, Acc, H, L) ->
    X = (N bsl 3) bxor (N bsr 2),
    Y = (X band 16#FFFF) bor (N band 1),
    H2 = (H bsl 1) bxor (H bsr 61) bxor Y,
    L2 = case N rem 1000 of 0 -> [H2 | L]; _ -> L end,
    bits_loop(N - 1, Acc + (Y bxor (bnot N)), H2 band ((1 bsl 200) - 1), L2).

%% `mandelbrot`'s pixel packing: `Bits bsl 1 + B` with a byte flushed every 8 bits.
pack_loop(0, Bits, _, Bytes) -> {Bits, length(Bytes), lists:sum(Bytes), lists:sublist(Bytes, 8)};
pack_loop(N, Bits, 0, Bytes) ->
    pack_loop(N - 1, 0, 7, [(Bits bsl 1) + (N band 1) | Bytes]);
pack_loop(N, Bits, C, Bytes) ->
    pack_loop(N - 1, (Bits bsl 1) + ((N bsr 1) band 1), C - 1, Bytes).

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
