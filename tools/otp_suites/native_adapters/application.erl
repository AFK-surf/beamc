%% Standalone closed-world adapter for beamc executables (never loaded on stock OTP).
%% beamc_ct_inventory omits OTP's kernel application_controller boot tree; suites whose
%% init_per_suite starts sasl (as an optional logger prereq for os_mon, e.g. file_SUITE
%% which only matches ok | {error, {already_started, sasl}}) proceed cleanly while
%% crypto uses its linked BEAM and pinned application defaults. Runtime env mutations
%% via set_env/3,4 and unset_env/2,3 are persisted in persistent_term so OTP services
%% such as global can configure and query kernel parameters honestly. Other applications
%% report {error, {closed_world, App}}.
-module(application).
-export([start/1, start/2, stop/1, load/1, ensure_started/1, ensure_started/2,
         ensure_all_started/1, ensure_all_started/2,
         get_env/2, get_env/3, get_all_env/0, get_all_env/1,
         set_env/3, set_env/4, unset_env/2, unset_env/3,
         get_application/0, get_application/1,
         which_applications/0, loaded_applications/0]).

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

ensure_started(App) -> ensure_started(App, temporary).
ensure_started(sasl, _Type) -> ok;
ensure_started(crypto, _Type) ->
    case start(crypto) of
        ok -> ok;
        {error, {already_started, crypto}} -> ok;
        Err -> Err
    end;
ensure_started(App, _Type) -> {error, {closed_world, App}}.

ensure_all_started(App) -> ensure_all_started(App, temporary).
ensure_all_started(sasl, _Type) -> {ok, []};
ensure_all_started(crypto, _Type) ->
    case start(crypto) of
        ok -> {ok, [crypto]};
        {error, {already_started, crypto}} -> {ok, []};
        Err -> Err
    end;
ensure_all_started(App, _Type) -> {error, {closed_world, App}}.

get_env(App, Key) ->
    case persistent_term:get({beamc_app_env, App, Key}, '$beamc_env_missing') of
        '$beamc_env_missing' -> default_env(App, Key);
        '$beamc_env_unset' -> undefined;
        Val -> {ok, Val}
    end.

get_env(App, Key, Default) ->
    case get_env(App, Key) of
        {ok, Val} -> Val;
        undefined -> Default
    end.

get_all_env() -> [].

get_all_env(App) ->
    Defaults = maps:from_list(default_all_env(App)),
    Keys = persistent_term:get({beamc_app_env_keys, App}, []),
    Merged = lists:foldl(fun(Key, Acc) ->
        case persistent_term:get({beamc_app_env, App, Key}, '$beamc_env_missing') of
            '$beamc_env_missing' -> Acc;
            '$beamc_env_unset' -> maps:remove(Key, Acc);
            Val -> Acc#{Key => Val}
        end
    end, Defaults, Keys),
    maps:to_list(Merged).

set_env(App, Key, Val) ->
    set_env(App, Key, Val, []).

set_env(App, Key, Val, _Opts) ->
    persistent_term:put({beamc_app_env, App, Key}, Val),
    Keys = persistent_term:get({beamc_app_env_keys, App}, []),
    case lists:member(Key, Keys) of
        true -> ok;
        false -> persistent_term:put({beamc_app_env_keys, App}, [Key | Keys])
    end,
    ok.

unset_env(App, Key) ->
    unset_env(App, Key, []).

unset_env(App, Key, _Opts) ->
    persistent_term:put({beamc_app_env, App, Key}, '$beamc_env_unset'),
    Keys = persistent_term:get({beamc_app_env_keys, App}, []),
    case lists:member(Key, Keys) of
        true -> ok;
        false -> persistent_term:put({beamc_app_env_keys, App}, [Key | Keys])
    end,
    ok.

get_application() -> undefined.
get_application(_PidOrModule) -> undefined.

which_applications() -> [].
loaded_applications() -> [].

default_env(crypto, fips_mode) -> {ok, false};
default_env(crypto, rand_cache_size) -> {ok, 896};
default_env(_App, _Key) -> undefined.

default_all_env(crypto) -> [{fips_mode, false}, {rand_cache_size, 896}];
default_all_env(_App) -> [].
