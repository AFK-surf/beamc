%% Opt-in probe shim (--erts-debug-init-shim, disabled by default) for suites whose
%% init_per_suite calls erts_debug:set_internal_state(available_internal_state, true)
%% or (ets_force_trap, true). All other erts_debug calls still fail so no semantic test
%% can silently pass.
-module(erts_debug).
-export([set_internal_state/2]).

set_internal_state(available_internal_state, Bool) when is_boolean(Bool) -> true;
set_internal_state(ets_force_trap, Bool) when is_boolean(Bool) -> notsup.
