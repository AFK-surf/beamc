%% Standalone closed-world adapter for beamc executables (never loaded on stock OTP).
%% beamc_ct_inventory omits OTP's kernel application_controller boot tree; suites whose
%% init_per_suite opportunistically calls application:start(sasl|os_mon) handle {error, _}
%% gracefully and proceed to execute their test cases.
-module(application).
-export([start/1, start/2, stop/1, ensure_all_started/1, ensure_all_started/2,
         get_env/2, get_env/3, which_applications/0]).

start(App) -> {error, {closed_world, App}}.
start(App, _Type) -> {error, {closed_world, App}}.
stop(_App) -> ok.
ensure_all_started(App) -> {error, {closed_world, App}}.
ensure_all_started(App, _Type) -> {error, {closed_world, App}}.
get_env(_App, _Key) -> undefined.
get_env(_App, _Key, Default) -> Default.
which_applications() -> [].
