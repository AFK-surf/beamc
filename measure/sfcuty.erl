%% CUT-RT-EVIDENCE probe program (SF, 12-19): a local tail loop that never ends (call_only, no
%% frame). Certified builds take no arithmetic or test, so a terminating loop is not expressible;
%% the probe runs it under a timeout and records the Yield calls (one per slice of reductions).
-module(sfcuty).
-export([main/0]).
main() -> loop(sfcuty).
loop(X) -> loop(X).
