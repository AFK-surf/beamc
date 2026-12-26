%% The cut check on a value kept across a call after a decision (`path_check::unborn_results`), and on a changed program that has a
%% constant in the register it is kept in (`is_immediate_word`): `stage-diff.py` changes the first function (`--certs`).
-module(cv_cut_keep).
-export([f/1]).

f(X) when X =:= a -> b;
f(X) -> erlang:monotonic_time(X), X.
