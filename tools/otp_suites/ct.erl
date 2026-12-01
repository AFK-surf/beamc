%% Common Test calls used by the selected suites, in the isolated test program.
-module(ct).
-export([fail/1, fail/2, log/1, log/2, log/3, pal/1, pal/2, pal/3,
         comment/1, comment/2, sleep/1, timetrap/1, get_timetrap_info/0,
         get_progname/0, get_config/1, get_config/2]).

fail(Reason) -> exit({test_case_failed, Reason}).
fail(Format, Args) -> fail(lists:flatten(io_lib:format(Format, Args))).

log(Format) -> log(Format, []).
log(Format, Args) -> log(default, Format, Args).
log(Category, Format, Args) ->
    erlang:display({ct_log, Category, Format, Args}),
    ok.

pal(Format) -> log(Format).
pal(Format, Args) -> log(Format, Args).
pal(Category, Format, Args) -> log(Category, Format, Args).

comment(Comment) ->
    erlang:display({ct_comment, Comment}),
    ok.
comment(Format, Args) ->
    comment(lists:flatten(io_lib:format(Format, Args))).

sleep(Time) ->
    receive after beamc_ct_runner:milliseconds(Time) -> ok end.

timetrap(Time) -> beamc_ct_runner:timetrap(Time).
get_timetrap_info() -> beamc_ct_runner:timetrap_info().

get_progname() ->
    case init:get_argument(progname) of
        {ok, [[Prog | _] | _]} -> Prog;
        _ -> "erl"
    end.

get_config(_Key) -> undefined.
get_config(_Key, Default) -> Default.
