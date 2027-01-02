%% One direct tail call of an argument-row builtin (`ARG_ADMITTED`), which `packed_tail_apply_ok` refuses in the cut check
%% (`ERR_PACKED_MFA_TAIL` -> `CUT_NO_SEGMENTS`, 70). `cv_admitted.erl` is the same with an `ADMITTED` builtin.
-module(cv_refused).
-export([f/2]).

f(X, Y) -> erlang:process_flag(X, Y).
