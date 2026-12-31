%% `select_val` with a key that is no 32-bit immediate: the strict linear check refuses it.
-module(cv_switch_wide).
-export([a/1]).
a(1) -> one;
a(1099511627776) -> wide;
a(_) -> other.
