%% The cut check on type tests (`path_check::binary_rule` and what it calls, `certcheck_derive::shape`).
-module(cv_cut_bin).
-export([f/1]).

f(X) when is_binary(X) -> a;
f(X) when is_atom(X) -> c;
f(_) -> b.
