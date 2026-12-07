%% ExUnit formatter for beamc crater (module name 'Elixir.BeamcCraterExUnitFormatter').
%% Counts per-test outcomes from ExUnit events and sends the totals to the registered
%% `beamc_crater_main` process on suite_finished.
-module('Elixir.BeamcCraterExUnitFormatter').
-behaviour(gen_server).

-export([init/1, handle_cast/2, handle_call/3, handle_info/2]).

init(_Opts) ->
    {ok, #{total => 0, passed => 0, failed => 0, skipped => 0, excluded => 0,
           invalid => 0, failures => []}}.

handle_cast({test_finished, Test}, St0) ->
    St = maps:update_with(total, fun(N) -> N + 1 end, St0),
    case maps:get(state, Test, nil) of
        nil -> {noreply, bump(passed, St)};
        {failed, Reason} -> {noreply, note(Test, Reason, bump(failed, St))};
        {skipped, _} -> {noreply, bump(skipped, St)};
        {excluded, _} -> {noreply, bump(excluded, St)};
        {invalid, Module} -> {noreply, note(Test, {invalid, Module}, bump(invalid, St))};
        Other -> {noreply, note(Test, Other, bump(failed, St))}
    end;
handle_cast({suite_finished, _Times}, St) ->
    report(St),
    {noreply, St};
handle_cast({suite_finished, _Run, _Load}, St) ->
    report(St),
    {noreply, St};
handle_cast(_Event, St) ->
    {noreply, St}.

handle_call(_Req, _From, St) -> {reply, ok, St}.
handle_info(_Msg, St) -> {noreply, St}.

report(St) ->
    case whereis(beamc_crater_main) of
        undefined -> ok;
        Pid -> Pid ! {beamc_crater_exunit, St}
    end.

bump(Key, St) -> maps:update_with(Key, fun(N) -> N + 1 end, St).

note(Test, Reason, #{failures := Fs} = St) when length(Fs) < 8 ->
    Line = lists:flatten(io_lib:format("~p.~p: ~0P",
                                       [maps:get(module, Test, '?'), maps:get(name, Test, '?'),
                                        Reason, 12])),
    St#{failures := Fs ++ [Line]};
note(_Test, _Reason, St) -> St.
