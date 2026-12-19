-module(sfxx_t).
%% U-APPLY-MFA-XEXTRA (C25): the target of sfxx's calls. Its -on_load makes it a deferred module
%% under the OTP boot entry (`defer_on_load`, beamc-driver main.rs), so a call into it from another
%% module resolves at run time (`resolve_import` -> Callee::Apply) and, with constant M / F and a
%% static arity, goes through `beamrt_apply_mfa_packed_thunk` (mach.rs `pack_apply_mfa`): the only
%% way to an ApplyMfaPacked call of packed arity past x15 (a single-module program such as sfrows
%% resolves every such call to a direct call). Each function checks its arguments (badmatch).
-on_load(init/0).
-export([a17/17, a20/20]).
init() -> ok.
a17(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, {t, 1} = T, [2, 3] = L) -> {a17, T, L}.
a20(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, [2, 3] = L, {t, 1} = T, <<"sf">> = B, Bg, 20)
  when Bg =:= 1 bsl 70 -> {a20, L, T, B}.
