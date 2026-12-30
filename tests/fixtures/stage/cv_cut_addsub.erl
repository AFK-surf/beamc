%% The slow path of `+` and `-` on terms in the cut check (`segprod::arith_call`), one function for each shape of its check
%% for an exception: `add/2` checks right after the call, `sub_kept/2` first loads the registers again from the
%% frame (both operands live past the call).
%% Regenerate: erlc +deterministic cv_cut_addsub.erl (OTP 29).
-module(cv_cut_addsub).
-export([add/2, sub_kept/2]).

add(X, Y) -> X + Y.

sub_kept(X, Y) -> {X - Y, X, Y}.
