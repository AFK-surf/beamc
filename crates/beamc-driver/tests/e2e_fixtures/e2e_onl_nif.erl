%% A module with a NIF stub and an on-load function, for `e2e_onl_main` (see there).
-module(e2e_onl_nif).
-export([f/0, g/0]).
-nifs([f/0]).
-on_load(init/0).

init() ->
    Main = whereis(e2e_onl_main),
    Callers = fun(When) ->
        [spawn(fun() -> Main ! {external, When, Kind, outcome(Call)} end)
         || {Kind, Call} <- [{direct, fun() -> e2e_onl_nif:f() end},
                             {apply, fun() -> apply(e2e_onl_nif, f, []) end},
                             {plain, fun() -> e2e_onl_nif:g() end}]],
        %% A fun of this module, in another process, calls the stub locally.
        spawn(fun() -> Main ! {local_fun, When, outcome(fun() -> f() end)} end)
    end,
    Callers(before_load_nif),
    timer:sleep(200),
    Main ! {loader, before_load_nif, outcome(fun() -> f() end)},
    ok = erlang:load_nif(os:getenv("E2E_ONL_NIF"), 0),
    Main ! {loader, after_load_nif, outcome(fun() -> f() end)},
    Callers(after_load_nif),
    timer:sleep(200),
    Main ! on_load_returns,
    ok.

outcome(Call) ->
    try Call() catch error:not_loaded -> not_loaded end.

f() -> erlang:nif_error(not_loaded).

g() -> plain.
