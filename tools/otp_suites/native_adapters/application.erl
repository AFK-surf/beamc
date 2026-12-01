%% Standalone closed-world adapter for beamc executables (never loaded on stock OTP).
%% beamc_ct_inventory omits OTP's kernel application_controller boot tree; suites whose
%% init_per_suite starts sasl (as an optional logger prereq for os_mon, e.g. file_SUITE
%% which only matches ok | {error, {already_started, sasl}}) proceed cleanly while
%% crypto uses its linked BEAM and pinned application defaults. Other applications
%% report {error, {closed_world, App}}.
-module(application).
-export([start/1, start/2, stop/1, load/1, ensure_all_started/1, ensure_all_started/2,
         get_env/2, get_env/3, get_all_env/1, which_applications/0]).

start(sasl) -> {error, {already_started, sasl}};
start(crypto) ->
    case code:is_loaded(crypto) of
        false -> {error, {closed_world, crypto}};
        _ -> ok
    end;
start(App) -> {error, {closed_world, App}}.
start(sasl, _Type) -> {error, {already_started, sasl}};
start(crypto, _Type) -> start(crypto);
start(App, _Type) -> {error, {closed_world, App}}.
stop(_App) -> ok.
load(crypto) ->
    case code:is_loaded(crypto) of
        false -> {error, {closed_world, crypto}};
        _ -> {error, {already_loaded, crypto}}
    end;
load(App) -> {error, {closed_world, App}}.
ensure_all_started(App) -> {error, {closed_world, App}}.
ensure_all_started(App, _Type) -> {error, {closed_world, App}}.
get_env(crypto, fips_mode) -> {ok, false};
get_env(crypto, rand_cache_size) -> {ok, 896};
get_env(_App, _Key) -> undefined.
get_env(crypto, fips_mode, _Default) -> false;
get_env(crypto, rand_cache_size, _Default) -> 896;
get_env(_App, _Key, Default) -> Default.
get_all_env(crypto) -> [{fips_mode, false}, {rand_cache_size, 896}];
get_all_env(_App) -> [].
which_applications() -> [].
