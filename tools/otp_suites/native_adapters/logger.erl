%% Standalone closed-world logger adapter for beamc executables (never loaded on stock OTP).
%% beamc_ct_inventory omits OTP's kernel logger supervision tree, so OTP modules such as
%% proc_lib, gen_server, and global that emit crash/info logs through logger:* need a
%% lightweight OTP-29-compatible logger implementation backed by persistent_term.
-module(logger).
-export([allow/2, macro_log/3, macro_log/4, log/2, log/3, log/4,
         emergency/1, emergency/2, emergency/3,
         alert/1, alert/2, alert/3,
         critical/1, critical/2, critical/3,
         error/1, error/2, error/3,
         warning/1, warning/2, warning/3,
         notice/1, notice/2, notice/3,
         info/1, info/2, info/3,
         debug/1, debug/2, debug/3,
         get_primary_config/0, set_primary_config/1, set_primary_config/2,
         update_primary_config/1,
         add_primary_filter/2, remove_primary_filter/1,
         get_module_level/0, get_module_level/1,
         set_module_level/2, unset_module_level/0, unset_module_level/1,
         compare_levels/2, timestamp/0,
         get_handler_config/0, get_handler_config/1, get_handler_ids/0,
         add_handler/3, add_handlers/1, remove_handler/1,
         set_handler_config/2, set_handler_config/3,
         update_handler_config/2, update_handler_config/3,
         get_process_metadata/0, set_process_metadata/1, update_process_metadata/1,
         unset_process_metadata/0,
         set_application_level/2, unset_application_level/1]).

-define(PRIMARY_KEY, beamc_logger_primary).
-define(MODULE_LEVELS_KEY, beamc_logger_module_levels).
-define(HANDLERS_KEY, beamc_logger_handlers).
-define(METADATA_KEY, '$logger_metadata$').

default_primary() ->
    #{level => notice, filter_default => log, filters => [], metadata => #{}}.

get_primary_config() ->
    persistent_term:get(?PRIMARY_KEY, default_primary()).

set_primary_config(Map) when is_map(Map) ->
    persistent_term:put(?PRIMARY_KEY, maps:merge(default_primary(), Map)),
    ok.

set_primary_config(Key, Val) ->
    Cfg = get_primary_config(),
    persistent_term:put(?PRIMARY_KEY, Cfg#{Key => Val}),
    ok.

update_primary_config(Map) when is_map(Map) ->
    Cfg = get_primary_config(),
    persistent_term:put(?PRIMARY_KEY, maps:merge(Cfg, Map)),
    ok.

add_primary_filter(FilterId, Filter) ->
    Cfg = get_primary_config(),
    Filters = maps:get(filters, Cfg, []),
    case lists:keymember(FilterId, 1, Filters) of
        true -> {error, {already_exist, FilterId}};
        false ->
            persistent_term:put(?PRIMARY_KEY, Cfg#{filters => Filters ++ [{FilterId, Filter}]}),
            ok
    end.

remove_primary_filter(FilterId) ->
    Cfg = get_primary_config(),
    Filters = maps:get(filters, Cfg, []),
    case lists:keymember(FilterId, 1, Filters) of
        true ->
            persistent_term:put(?PRIMARY_KEY, Cfg#{filters => lists:keydelete(FilterId, 1, Filters)}),
            ok;
        false -> {error, {not_found, FilterId}}
    end.

get_module_level() ->
    maps:to_list(persistent_term:get(?MODULE_LEVELS_KEY, #{})).

get_module_level(Modules) when is_list(Modules) ->
    Map = persistent_term:get(?MODULE_LEVELS_KEY, #{}),
    [{M, L} || M <- Modules, {ok, L} <- [maps:find(M, Map)]];
get_module_level(Module) when is_atom(Module) ->
    get_module_level([Module]).

set_module_level(Modules, Level) when is_list(Modules) ->
    Map = persistent_term:get(?MODULE_LEVELS_KEY, #{}),
    Updated = lists:foldl(fun(M, Acc) -> Acc#{M => Level} end, Map, Modules),
    persistent_term:put(?MODULE_LEVELS_KEY, Updated),
    ok;
set_module_level(Module, Level) when is_atom(Module) ->
    set_module_level([Module], Level).

unset_module_level() ->
    persistent_term:put(?MODULE_LEVELS_KEY, #{}),
    ok.

unset_module_level(Modules) when is_list(Modules) ->
    Map = persistent_term:get(?MODULE_LEVELS_KEY, #{}),
    Updated = lists:foldl(fun(M, Acc) -> maps:remove(M, Acc) end, Map, Modules),
    persistent_term:put(?MODULE_LEVELS_KEY, Updated),
    ok;
unset_module_level(Module) when is_atom(Module) ->
    unset_module_level([Module]).

allow(Level, Module) ->
    Cfg = get_primary_config(),
    ModMap = persistent_term:get(?MODULE_LEVELS_KEY, #{}),
    Threshold = maps:get(Module, ModMap, maps:get(level, Cfg, notice)),
    level_rank(Level) =< level_rank(Threshold).

compare_levels(L1, L2) ->
    R1 = level_rank(L1),
    R2 = level_rank(L2),
    if
        R1 =:= R2 -> eq;
        R1 < R2 -> gt;
        true -> lt
    end.

level_rank(none) -> -1;
level_rank(emergency) -> 0;
level_rank(alert) -> 1;
level_rank(critical) -> 2;
level_rank(error) -> 3;
level_rank(warning) -> 4;
level_rank(notice) -> 5;
level_rank(info) -> 6;
level_rank(debug) -> 7;
level_rank(all) -> 8;
level_rank(_) -> error(badarg).

timestamp() ->
    erlang:system_time(microsecond).

%% Handler registry: configuration is kept (Elixir's Logger.App and others read and
%% rewrite it at start-up) but no handler is invoked; log events are dropped as before.
%% No handler exists until one is added (there is no kernel `default` handler).
handlers() -> persistent_term:get(?HANDLERS_KEY, #{}).

get_handler_config() -> maps:values(handlers()).

get_handler_config(Id) ->
    case maps:find(Id, handlers()) of
        {ok, Cfg} -> {ok, Cfg};
        error -> {error, {not_found, Id}}
    end.

get_handler_ids() -> maps:keys(handlers()).

add_handler(Id, Module, Config) when is_atom(Id), is_atom(Module), is_map(Config) ->
    case maps:is_key(Id, handlers()) of
        true -> {error, {already_exist, Id}};
        false ->
            Cfg = maps:merge(#{level => all, filter_default => log, filters => [],
                               formatter => {logger_formatter, #{}}},
                             Config#{id => Id, module => Module}),
            persistent_term:put(?HANDLERS_KEY, (handlers())#{Id => Cfg}),
            ok
    end;
add_handler(_Id, _Module, _Config) -> {error, badarg}.

add_handlers(Handlers) when is_list(Handlers) ->
    lists:foldl(
      fun({handler, Id, Module, Config}, ok) -> add_handler(Id, Module, Config);
         (_, ok) -> ok;
         (_, Err) -> Err
      end, ok, Handlers);
add_handlers(_App) -> ok.

remove_handler(Id) ->
    case maps:is_key(Id, handlers()) of
        true -> persistent_term:put(?HANDLERS_KEY, maps:remove(Id, handlers())), ok;
        false -> {error, {not_found, Id}}
    end.

set_handler_config(Id, Config) when is_map(Config) ->
    case get_handler_config(Id) of
        {ok, Old} ->
            New = maps:merge(#{level => all, filter_default => log, filters => [],
                               formatter => {logger_formatter, #{}}},
                             Config#{id => Id, module => maps:get(module, Old)}),
            persistent_term:put(?HANDLERS_KEY, (handlers())#{Id => New}),
            ok;
        Err -> Err
    end.

set_handler_config(Id, Key, Val) -> update_handler_config(Id, #{Key => Val}).

update_handler_config(Id, Key, Val) -> update_handler_config(Id, #{Key => Val}).

update_handler_config(Id, Config) when is_map(Config) ->
    case get_handler_config(Id) of
        {ok, Old} ->
            persistent_term:put(?HANDLERS_KEY, (handlers())#{Id => maps:merge(Old, Config)}),
            ok;
        Err -> Err
    end.

get_process_metadata() ->
    case get(?METADATA_KEY) of
        undefined -> undefined;
        M -> M
    end.

set_process_metadata(Meta) when is_map(Meta) -> put(?METADATA_KEY, Meta), ok.

update_process_metadata(Meta) when is_map(Meta) ->
    Old = case get(?METADATA_KEY) of undefined -> #{}; M -> M end,
    put(?METADATA_KEY, maps:merge(Old, Meta)),
    ok.

unset_process_metadata() -> erase(?METADATA_KEY), ok.

set_application_level(App, Level) ->
    case application:get_key(App, modules) of
        {ok, Mods} -> set_module_level(Mods, Level);
        undefined -> {error, {not_loaded, App}}
    end.

unset_application_level(App) ->
    case application:get_key(App, modules) of
        {ok, Mods} -> unset_module_level(Mods);
        undefined -> {error, {not_loaded, App}}
    end.

macro_log(_Location, _Level, _StringOrReport) -> ok.
macro_log(_Location, _Level, _FormatOrFun, _ArgsOrMeta) -> ok.

log(_Level, _StringOrReport) -> ok.
log(_Level, _FormatOrReport, _ArgsOrMeta) -> ok.
log(_Level, _Format, _Args, _Meta) -> ok.

emergency(X) -> log(emergency, X).
emergency(X, Y) -> log(emergency, X, Y).
emergency(X, Y, Z) -> log(emergency, X, Y, Z).

alert(X) -> log(alert, X).
alert(X, Y) -> log(alert, X, Y).
alert(X, Y, Z) -> log(alert, X, Y, Z).

critical(X) -> log(critical, X).
critical(X, Y) -> log(critical, X, Y).
critical(X, Y, Z) -> log(critical, X, Y, Z).

error(X) -> log(error, X).
error(X, Y) -> log(error, X, Y).
error(X, Y, Z) -> log(error, X, Y, Z).

warning(X) -> log(warning, X).
warning(X, Y) -> log(warning, X, Y).
warning(X, Y, Z) -> log(warning, X, Y, Z).

notice(X) -> log(notice, X).
notice(X, Y) -> log(notice, X, Y).
notice(X, Y, Z) -> log(notice, X, Y, Z).

info(X) -> log(info, X).
info(X, Y) -> log(info, X, Y).
info(X, Y, Z) -> log(info, X, Y, Z).

debug(X) -> log(debug, X).
debug(X, Y) -> log(debug, X, Y).
debug(X, Y, Z) -> log(debug, X, Y, Z).
