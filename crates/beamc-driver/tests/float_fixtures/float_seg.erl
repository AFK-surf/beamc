%% `float` segments of binary construction and `float/1` against OTP: integers and floats
%% rounded once, to nearest, ties to even, to binary64, binary32 and binary16
%% (`erts_bs_put_float`, `big_to_double`). Values go through `id/1` so that the compiler
%% cannot fold them. Each line prints the segment bits in hex, or the error.
-module(float_seg).
-export([main/0, main/1, id/1]).

main(_) -> main().

id(X) -> X.

main() ->
    Big = (1 bsl 117) + (1 bsl 64) + 1,
    Carry = (1 bsl 1024) - (1 bsl 970),
    %% binary64: a bignum just above half an ulp, ties with an even and an odd mantissa, a
    %% sticky bit in a far word, negative, the largest finite, and past it (`badarg`).
    seg(64, [Big, (1 bsl 117) + (1 bsl 64), (1 bsl 117) + (1 bsl 65) + (1 bsl 64),
             (1 bsl 600) + (1 bsl 547) + 1, -Big, Carry - 1, Carry, -Carry, 1 bsl 1024,
             (1 bsl 59) - 1, 1.5, -0.0]),
    %% binary32: small integers round once; bignums go through binary64 first (so the
    %% second value rounds twice, as in OTP); past the largest finite is infinity.
    seg(32, [(1 bsl 54) + (1 bsl 30) + 1, (1 bsl 54) + (1 bsl 30),
             (1 bsl 54) + (1 bsl 31) + (1 bsl 30), -((1 bsl 54) + (1 bsl 30) + 1),
             (1 bsl 64) + (1 bsl 40) + 1, (1 bsl 64) + (1 bsl 40) + (1 bsl 20),
             1 bsl 200, -(1 bsl 200), 1 bsl 1024,
             3.4028234663852886e38, 3.4028235677973362e38, 3.4028235677973366e38, 1.0e300,
             -1.0e300, -1.5, 1.401298464324817e-45, 7.006492321624085e-46,
             2.1019476964872256e-45, 1.0e-300, -0.0]),
    %% binary16: from binary64 in one step.
    seg(16, [1.000732421875, 65520.0, 65519.99, 65504.0, -65520.0, 5.960464477539063e-8,
             2.9802322387695312e-8, 4.470348358154297e-8, 6.1005353927612305e-5, 1.0e-300,
             -0.0, 2049, 2051, 65520, 1 bsl 100, -(1 bsl 100), 1 bsl 1024]),
    %% Little-endian segments.
    out([le(64, ?MODULE:id(Big)), le(32, ?MODULE:id((1 bsl 54) + (1 bsl 30) + 1)),
         le(16, ?MODULE:id(1.000732421875))]),
    %% `float/1`.
    out([try float(?MODULE:id(X)) of F -> bits64(F) catch error:E -> E end
         || X <- [Big, (1 bsl 117) + (1 bsl 64), Carry - 1, Carry, -Big]]),
    ok.

seg(W, Xs) -> out([enc(W, ?MODULE:id(X)) || X <- Xs]).

enc(W, X) ->
    try <<X:W/float>> of <<B:W>> -> hex(B) catch error:E -> E end.

le(W, X) -> <<B:W>> = <<X:W/float-little>>, hex(B).

bits64(F) -> <<B:64>> = <<F/float>>, hex(B).

hex(B) -> "16#" ++ integer_to_list(B, 16).

out(T) -> io:put_chars([lists:join(",", [if is_atom(X) -> atom_to_list(X); true -> X end || X <- T]), "\n"]).
