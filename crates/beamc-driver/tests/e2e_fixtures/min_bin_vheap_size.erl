-module(min_bin_vheap_size).
-export([main/0]).

main() ->
    Key = min_bin_vheap_size,
    {Key, 46422} = erlang:system_info(Key),
    {Key, 46422} = process_info(self(), Key),
    46422 = process_flag(Key, 50000),
    {Key, 75113} = process_info(self(), Key),
    75113 = process_flag(Key, 0),
    {Key, 46422} = process_info(self(), Key),
    ok = try process_flag(Key, -1) of
        _ -> unexpected_success
    catch
        error:badarg -> ok
    end,
    Parent = self(),
    46422 = process_flag(Key, 50000),
    Worker = spawn(fun() ->
        Parent ! {self(), process_info(self(), Key)}
    end),
    receive
        {Worker, {Key, 46422}} -> erlang:display(ok)
    after 1000 -> erlang:error(binary_heap_floor)
    end.
