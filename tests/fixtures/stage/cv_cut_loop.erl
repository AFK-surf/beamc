%% The cut check on what only programs it refuses since #2384 ran: a loop (`certcheck_mach::path_check::{block_params, label0_ok}`), two
%% clauses with one body (`branch_join`, `join_row`), the answer of a call that may raise (`segprod::one_term`), and a function of more
%% than 512 nodes (`ssa_sym::sym::Arena::grow`).
%% Regenerate: erlc +deterministic cv_cut_loop.erl (OTP 29).
-module(cv_cut_loop).
-export([len/2, tag/1, seq/2, only/1, bin/2]).

len([_ | T], N) -> len(T, N);
len([], N) -> N.

tag({a, X}) -> X;
tag({b, X}) -> X;
tag(X) -> X.

seq(X, Y) -> only(X), Y.

only(a) -> b.

bin(X, Y) when is_binary(X), Y =:= b -> X;
bin(_, Y) -> Y.
