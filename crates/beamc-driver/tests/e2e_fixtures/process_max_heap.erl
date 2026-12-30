-module(process_max_heap).
-export([main/0]).

main() ->
    Default = erlang:system_info(max_heap_size),
    Default = erlang:process_flag(max_heap_size,
                                  #{size => 2097152, kill => true, error_logger => false}),
    #{size := 2097152, kill := true, error_logger := false,
      include_shared_binaries := false} = Limit = heap_limit(self()),
    {garbage_collection, [{max_heap_size, Limit} | _]} =
        erlang:process_info(self(), garbage_collection),
    Limit = erlang:process_flag(max_heap_size, 0),
    #{size := 0} = Unlimited = heap_limit(self()),
    Unlimited = erlang:process_flag(max_heap_size, Default),
    Default = heap_limit(self()),
    try erlang:process_flag(max_heap_size, 1) of
        _ -> error(expected_badarg)
    catch
        error:badarg -> ok
    end,
    Default = heap_limit(self()),
    verify_worker(true, killed),
    verify_worker(false, normal),
    verify_binaries(),
    erlang:display(ok).

heap_limit(Pid) ->
    {max_heap_size, Value} = erlang:process_info(Pid, max_heap_size),
    Value.

verify_worker(Kill, ExpectedExit) ->
    Flag = #{size => 1600, kill => Kill, error_logger => false},
    {Pid, Ref} = erlang:spawn_monitor(fun() ->
        _ = erlang:process_flag(max_heap_size, Flag),
        erlang:put(retained, grow(12000, [])),
        erlang:garbage_collect()
    end),
    receive
        {'DOWN', Ref, process, Pid, ExpectedExit} -> ok
    after 3000 ->
        error({heap_limit_missing, Kill})
    end.

verify_binaries() ->
    {Pid, Ref} = erlang:spawn_monitor(fun() ->
        _ = erlang:process_flag(max_heap_size, #{size => 4096, kill => true,
           error_logger => false, include_shared_binaries => true}),
        erlang:put(retained, binary:copy(<<0>>, 131072)),
        erlang:garbage_collect(),
        length(grow(1000, []))
    end),
    receive
        {'DOWN', Ref, process, Pid, killed} -> ok
    after 3000 ->
        error(shared_binary_not_charged)
    end.

grow(0, Acc) -> Acc;
grow(N, Acc) -> grow(N - 1, [N | Acc]).
