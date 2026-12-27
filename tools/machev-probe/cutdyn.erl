%% cutrt.sh's program for a dynamic tail call M:F(Args) (ApplyMfa) that returns: into this module's exports with no, one and
%% four arguments, and into two builtins, one of which builds its answer. Each call is made from a frame that holds a value.
%% Only --cut-switch takes it. A call with two or three arguments has no certificate (segprod.rs, apply_mfa_tail).
-module(cutdyn).
-export([main/0, none/0, one/1, four/4]).
-compile(no_type_opt).
main() -> exports(cutdyn, a).
exports(M, A) ->
    none = call(M, none),
    [_] = call(M, one, A),
    {d, _, b, c} = call(M, four, A, b, c, d),
    builtins(erlang, A).
builtins(M, A) ->
    true = call(M, display, A),
    [_ | _] = call(M, get_module_info, cutdyn),
    A.
none() -> none.
one(A) -> [A].
four(A, B, C, D) -> {A, B, C, D}.
call(M, F) -> M:F().
call(M, F, A) -> M:F(A).
call(M, F, A, B, C, D) -> M:F(D, A, B, C).
