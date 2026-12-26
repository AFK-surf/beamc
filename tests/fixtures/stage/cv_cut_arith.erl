%% `+`, `-` and `*`, which the lifter makes `Add`, `Sub` and `Mul` on terms. `check_narrow` accepts the module; the cut check refuses it, as
%% the selected code of each calls the runtime (`BifAdd`, `BifSub`, `BifMul`), a call `segprod::produce` has no row for (`CUT_NO_SEGMENTS`).
%% Regenerate: erlc +deterministic cv_cut_arith.erl (OTP 29).
-module(cv_cut_arith).
-export([add/2, sub/2, mul/2, inc/1, dec/1, dbl/1, mix/3]).

add(X, Y) -> X + Y.

sub(X, Y) -> X - Y.

mul(X, Y) -> X * Y.

inc(X) -> X + 1.

dec(X) -> X - 1.

dbl(X) -> X * 2.

mix(X, Y, Z) -> (X + Y) * Z - X.
