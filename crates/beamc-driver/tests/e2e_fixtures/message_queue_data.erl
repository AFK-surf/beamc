-module(message_queue_data).
-export([main/0]).

main() ->
    on_heap = erlang:system_info(message_queue_data),
    {message_queue_data, on_heap} = process_info(self(), message_queue_data),
    queued_roundtrip(on_heap, off_heap),
    queued_roundtrip(off_heap, on_heap),
    badarg = try process_flag(message_queue_data, invalid) catch error:Reason -> Reason end,
    Parent = self(),
    Pid = spawn_opt(fun() ->
        {message_queue_data, off_heap} = process_info(self(), message_queue_data),
        Parent ! ready,
        receive stop -> ok end
    end, [{message_queue_data, off_heap}]),
    receive ready -> ok end,
    {message_queue_data, off_heap} = process_info(Pid, message_queue_data),
    Pid ! stop,
    erlang:display(ok).

queued_roundtrip(Old, New) ->
    Payload = {make_ref(), binary:copy(<<"payload">>, 200)},
    self() ! {queued, Payload},
    receive never -> erlang:error(unexpected) after 0 -> ok end,
    true = erlang:garbage_collect(),
    Old = process_flag(message_queue_data, New),
    {message_queue_data, New} = process_info(self(), message_queue_data),
    true = erlang:garbage_collect(),
    receive {queued, Payload} -> ok after 1000 -> erlang:error(lost_message) end.
