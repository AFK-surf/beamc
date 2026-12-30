%% cutrt.sh's program for a builtin whose return goes on in compiled code, which only --cut-switch takes. The certified build
%% admits a builtin only as a function's last call (CERTIFIED_OPCODES has call_ext_only, not call_ext or call_ext_last), so
%% clock/0 and show/1 end in one and are called from a frame that holds a value. By the direct thunk and by the packed one.
-module(cutret).
-export([main/0]).
-compile(no_type_opt).
main() -> direct(a).
direct(A) -> T = clock(), packed(A, T).
packed(A, T) -> R = show(A), keep(A, T, R).
clock() -> erlang:monotonic_time(millisecond).
show(A) -> erlang:display(A).
keep(A, _, _) -> A.
