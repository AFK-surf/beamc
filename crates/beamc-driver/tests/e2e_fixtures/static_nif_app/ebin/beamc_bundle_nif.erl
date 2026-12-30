%% A module of the application `beamc_bundle_app` that loads its NIF library the way OTP's
%% crypto and asn1rt_nif do: from the application's priv directory. The executable has no
%% such directory: the library is static, found by module name (ebin/beamc_bundle_app.app
%% beside this module is what makes the application part of the executable's bundle).
%% Compiled with OTP 29.1.3 `erlc +deterministic`.
-module(beamc_bundle_nif).
-export([main/0, add/2]).
-nifs([add/2]).
-on_load(init/0).

init() ->
    PrivDir = code:priv_dir(beamc_bundle_app),
    erlang:load_nif(filename:join(PrivDir, "beamc_bundle_nif"), 0).

main() ->
    erlang:display(code:lib_dir(beamc_bundle_app)),
    erlang:display(code:priv_dir(beamc_bundle_app)),
    erlang:display(code:priv_dir(beamc_bundle_nif)),
    erlang:display(add(40, 2)).

add(_, _) ->
    erlang:nif_error(not_loaded).
