-module(system_logger_flag).
-export([main/0]).

main() ->
    Initial = erlang:system_info(system_logger),
    Self = self(),
    Initial = erlang:system_flag(system_logger, Self),
    Self = erlang:system_info(system_logger),
    {Child, Ref} = spawn_monitor(fun() -> erlang:error(logger_fixture_error) end),
    receive
        {log, error, Format, [Child, {logger_fixture_error, Stack}],
         #{pid := Child, gl := Leader, time := Time,
           error_logger := #{emulator := true, tag := error}}}
            when is_list(Format), is_list(Stack), is_pid(Leader), is_integer(Time) -> ok
    after 2000 ->
        erlang:error(missing_emulator_log)
    end,
    receive {'DOWN', Ref, process, Child, {logger_fixture_error, _}} -> ok end,
    Self = erlang:system_flag(system_logger, undefined),
    undefined = erlang:system_info(system_logger),
    badarg = try erlang:system_flag(system_logger, invalid)
             catch error:Reason -> Reason end,
    undefined = erlang:system_flag(system_logger, Initial),
    erlang:display(ok).
