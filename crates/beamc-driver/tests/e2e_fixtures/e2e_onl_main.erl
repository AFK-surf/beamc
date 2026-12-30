%% Calls into a module while its on-load function runs (`e2e_onl_nif`, whose NIF library
%% `E2E_ONL_NIF` names). OTP 29.1.2: another process's external call to the module (direct,
%% `apply`, a plain export) waits until the on-load function returns; the loading process
%% reaches the stub body (`not_loaded`) before `erlang:load_nif/2` and the NIF after it; a fun
%% of the module running in another process calls the stub locally, and gets the NIF as soon
%% as it is loaded, before the on-load function returns.
%% `scripts/test-beamc-on-load-nif-window.py` runs it under OTP and beamc.
-module(e2e_onl_main).
-export([main/0]).

main() ->
    register(e2e_onl_main, self()),
    spawn(fun() -> e2e_onl_main ! {ensure_loaded, code:ensure_loaded(e2e_onl_nif)} end),
    Events = collect([], 12),
    Returned = index(on_load_returns, Events),
    [io:format("loader ~p: ~p~n", [W, R]) || W <- [before_load_nif, after_load_nif],
                                            {loader, W1, R} <- Events, W1 =:= W],
    [io:format("local fun ~p: ~p~n", [W, R]) || W <- [before_load_nif, after_load_nif],
                                               {local_fun, W1, R} <- Events, W1 =:= W],
    [io:format("external ~p ~p: ~p, after on_load returns ~p~n",
               [W, K, R, index({external, W, K, R}, Events) > Returned])
     || W <- [before_load_nif, after_load_nif], K <- [direct, apply, plain],
        {external, W1, K1, R} <- Events, W1 =:= W, K1 =:= K],
    [io:format("ensure_loaded ~p~n", [R]) || {ensure_loaded, R} <- Events],
    halt().

collect(Events, 0) ->
    lists:reverse(Events);
collect(Events, N) ->
    receive Event -> collect([Event | Events], N - 1)
    after 10000 -> lists:reverse([timeout | Events])
    end.

index(Event, Events) ->
    length(lists:takewhile(fun(E) -> E =/= Event end, Events)).
