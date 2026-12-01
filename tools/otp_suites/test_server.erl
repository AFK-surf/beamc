%% The selected baseline uses uninstrumented builds and unscaled timetraps.
-module(test_server).
-export([do_times/2, is_asan/0, is_valgrind/0, timetrap_scale_factor/0,
         start_peer/2, start_peer/3, start_peer/5]).

do_times(0, _) -> ok;
do_times(N, Fun) when N > 0 ->
    Fun(),
    do_times(N - 1, Fun).

is_asan() -> memory_checker(asan).
is_valgrind() -> memory_checker(valgrind).

memory_checker(Checker) ->
    try erlang:system_info({memory_checker, running}) =:= Checker
    catch error:badarg -> false
    end.

timetrap_scale_factor() -> 1.

%% The runner cannot launch an OTP peer as part of a standalone native test.
start_peer(_, _) -> throw({beamc_ct_closed_world, otp_peer}).
start_peer(_, _, _) -> throw({beamc_ct_closed_world, otp_peer}).
start_peer(_, _, _, _, _) -> throw({beamc_ct_closed_world, otp_peer}).
