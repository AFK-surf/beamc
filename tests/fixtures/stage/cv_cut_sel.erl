%% The cut check on certificates `stage-diff.py` changes (`--certs`) for a function without a frame, and on operations before its return
%% that no program of the certified build has (`segprod::{setcc_cond_ok, float_un}`, `cert::{int_cond, float_commutes}`, `low_mask`).
-module(cv_cut_sel).
-export([f/1]).

f(X) when X =:= a -> b;
f(X) -> X.
