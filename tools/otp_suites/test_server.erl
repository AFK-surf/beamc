%% The selected baseline uses uninstrumented builds and unscaled timetraps.
-module(test_server).
-export([do_times/2, is_asan/0, is_valgrind/0, is_debug/0,
         timetrap/1, timetrap_cancel/1, timetrap_scale_factor/0,
         hours/1, minutes/1, seconds/1,
         sleep/1, lookup_config/2, timecall/3, m_out_of_n/3, temp_name/1,
         start_node/3, start_peer/2, start_peer/3, start_peer/5]).

do_times(0, _) -> ok;
do_times(N, Fun) when N > 0 ->
    Fun(),
    do_times(N - 1, Fun).

is_asan() -> memory_checker(asan).
is_valgrind() -> memory_checker(valgrind).

is_debug() ->
    try erlang:system_info(build_type) =:= debug
    catch error:badarg -> false
    end.

memory_checker(Checker) ->
    try erlang:system_info({memory_checker, running}) =:= Checker
    catch error:badarg -> false
    end.

timetrap(Time) -> beamc_ct_runner:timetrap(Time).
timetrap_cancel(_Handle) -> ok.
timetrap_scale_factor() -> 1.

hours(N) -> beamc_ct_runner:milliseconds({hours, N}).
minutes(N) -> beamc_ct_runner:milliseconds({minutes, N}).
seconds(N) -> beamc_ct_runner:milliseconds({seconds, N}).

sleep(Time) -> ct:sleep(Time).

lookup_config(Key, Config) ->
    proplists:get_value(Key, Config).

timecall(M, F, A) ->
    {Us, Val} = timer:tc(M, F, A),
    {Us / 1000000, Val}.

m_out_of_n(0, _, _) -> ok;
m_out_of_n(M, N, Fun) when M > 0, N >= M ->
    m_out_of_n(M, N, Fun, undefined).

m_out_of_n(0, _, _, _) -> ok;
m_out_of_n(M, N, _, LastErr) when M > N ->
    case LastErr of
        {Class, Reason, Stack} -> erlang:raise(Class, Reason, Stack);
        undefined -> ct:fail(m_out_of_n_failed)
    end;
m_out_of_n(M, N, Fun, _) ->
    try Fun() of
        _ -> m_out_of_n(M - 1, N - 1, Fun, undefined)
    catch
        Class:Reason:Stack ->
            m_out_of_n(M, N - 1, Fun, {Class, Reason, Stack})
    end.

temp_name(Stem) ->
    Stem ++ integer_to_list(erlang:unique_integer([positive])).

%% The runner cannot launch an OTP peer as part of a standalone native test.
start_node(_, _, _) -> throw({beamc_ct_closed_world, otp_peer}).
start_peer(_, _) -> throw({beamc_ct_closed_world, otp_peer}).
start_peer(_, _, _) -> throw({beamc_ct_closed_world, otp_peer}).
start_peer(_, _, _, _, _) -> throw({beamc_ct_closed_world, otp_peer}).
