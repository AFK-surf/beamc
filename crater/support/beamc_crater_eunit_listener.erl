%% EUnit listener for beamc crater: counts every test outcome exactly and hands the
%% totals to the registered `beamc_crater_main` process (see beamc_crater_rt).
%% Pure BEAM, no tty output: the same module runs on stock OTP and in beamc executables.
-module(beamc_crater_eunit_listener).
-behaviour(eunit_listener).

%% Every failure is recorded (bounded) so large suites can be attributed case by case;
%% the list is kept newest-first and reversed when reported.
-define(MAX_FAILURES, 5000).
-define(MAX_LINE, 1000).

-export([start/0, start/1]).
-export([init/1, handle_begin/3, handle_end/3, handle_cancel/3, terminate/2]).

start() -> start([]).
start(Options) -> eunit_listener:start(?MODULE, Options).

init(_Options) ->
    #{passed => 0, failed => 0, skipped => 0, cancelled => 0, failures => []}.

handle_begin(_Kind, _Data, St) -> St.

handle_end(test, Data, St) ->
    case proplists:get_value(status, Data) of
        ok -> bump(passed, St);
        {skipped, _} -> bump(skipped, St);
        {error, Reason} -> note(Data, Reason, bump(failed, St));
        Other -> note(Data, Other, bump(failed, St))
    end;
handle_end(_Group, _Data, St) -> St.

%% A cancelled group (failed setup, timeout, aborted generator) is one cancellation;
%% a cancelled test is one more. Either keeps the run red.
handle_cancel(_Kind, Data, St) ->
    note(Data, proplists:get_value(reason, Data), bump(cancelled, St)).

terminate(Result, St) ->
    Summary = case Result of
                  {ok, Data} -> Data;
                  {error, Reason} -> [{error, Reason}]
              end,
    case whereis(beamc_crater_main) of
        undefined -> ok;
        Pid -> Pid ! {beamc_crater_eunit, St#{summary => Summary, failures := lists:reverse(maps:get(failures, St))}}
    end,
    ok.

bump(Key, St) -> maps:update_with(Key, fun(N) -> N + 1 end, St).

note(Data, Reason, #{failures := Fs} = St) when length(Fs) < ?MAX_FAILURES ->
    Where = case proplists:get_value(source, Data) of
                {M, F, A} -> io_lib:format("~p:~p/~p", [M, F, A]);
                _ -> io_lib:format("~p", [proplists:get_value(id, Data)])
            end,
    Line = lists:flatten(io_lib:format("~s: ~0P", [Where, Reason, 12])),
    St#{failures := [string:slice(Line, 0, ?MAX_LINE) | Fs]};
note(_Data, _Reason, St) -> St.
