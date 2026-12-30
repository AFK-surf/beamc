%% A module `code` that exports `ensure_loaded/1`: only the certified build shadows that export
%% (`abi_names::is_certified_shadowed`). In the certified fragment.
-module(code).
-export([ensure_loaded/1, id/1]).

ensure_loaded(X) -> X.
id(X) -> X.
