-module(process_memory).
-export([main/0]).

main() ->
    {memory, Before} = process_info(self(), memory),
    {total_heap_size, HeapWords} = process_info(self(), total_heap_size),
    true = Before >= HeapWords * erlang:system_info(wordsize),
    Parent = self(),
    {Pid, Ref} = spawn_monitor(fun() ->
        {memory, Initial} = process_info(self(), memory),
        erlang:put(retained, grow(6000, [])),
        erlang:garbage_collect(),
        Parent ! {self(), Initial},
        receive proceed -> ok end
    end),
    receive
        {Pid, Initial} ->
            {memory, After} = process_info(Pid, memory),
            true = After > Initial
    after 3000 ->
        error(worker_did_not_start)
    end,
    Pid ! proceed,
    receive
        {'DOWN', Ref, process, Pid, normal} ->
            undefined = process_info(Pid, memory)
    after 3000 ->
        error(worker_did_not_exit)
    end,
    erlang:display(ok).

grow(0, Acc) -> Acc;
grow(N, Acc) -> grow(N - 1, [{N,N + 1} | Acc]).
