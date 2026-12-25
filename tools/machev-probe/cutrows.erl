%% cutrt.sh's program for the rows a certified image can call and return from. The certified build takes no arithmetic, so it
%% counts with atoms, and no register with a type hint, hence no_type_opt.
-module(cutrows).
-export([main/0]).
-compile(no_type_opt).
main() -> spin(a, a, a, a, a).
%% 1,024 tail calls: Yield
spin(d, d, d, d, d) -> deep(a, a, a, a, a), stop();
spin(d, d, d, d, E) -> spin(a, a, a, a, next(E));
spin(d, d, d, D, E) -> spin(a, a, a, next(D), E);
spin(d, d, C, D, E) -> spin(a, a, next(C), D, E);
spin(d, B, C, D, E) -> spin(a, next(B), C, D, E);
spin(A, B, C, D, E) -> spin(next(A), B, C, D, E).
next(a) -> b; next(b) -> c; next(c) -> d.
%% 1,024 calls that are not the last, so as many frames: GrowStack
deep(d, d, d, d, d) -> d;
deep(A, B, C, D, E) -> keep(step(A, B, C, D, E)).
step(d, d, d, d, E) -> deep(a, a, a, a, next(E));
step(d, d, d, D, E) -> deep(a, a, a, next(D), E);
step(d, d, C, D, E) -> deep(a, a, next(C), D, E);
step(d, B, C, D, E) -> deep(a, next(B), C, D, E);
step(A, B, C, D, E) -> deep(next(A), B, C, D, E).
keep(X) -> X.
%% halt/2 has no direct key: ApplyMfaPacked, which does not return
stop() -> erlang:halt(0, []).
