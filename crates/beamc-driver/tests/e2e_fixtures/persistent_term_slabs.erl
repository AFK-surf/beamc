-module(persistent_term_slabs).
-export([main/0]).

main() ->
    exercise(false),
    exercise(true),
    erlang:display(ok).

exercise(EraseAll) ->
    Key = {persistent_term_slabs, #{1 => one, 2 => two}},
    RuntimeKey = {persistent_term_slabs, maps:from_list([{2, two}, {1, one}])},
    MissingKey = {persistent_term_slabs, #{1.0 => one, 2 => two}},
    #{count := InitialCount, memory := InitialBytes} = persistent_term:info(),
    missing = persistent_term:get(MissingKey, missing),
    Original = new_value(7),
    ok = persistent_term:put(Key, Original),
    #{count := PresentCount, memory := PresentBytes} = persistent_term:info(),
    true = PresentCount >= InitialCount + 1,
    true = PresentBytes > InitialBytes,
    ok = persistent_term:put(Key, Original),
    Original = persistent_term:get(RuntimeKey),
    Parent = self(),
    Workers = [spawn_monitor(fun() -> holder(Parent, Key, I) end)
               || I <- [1, 2, 3, 4, 5, 6]],
    await_ready(Workers),
    [Pid ! start || {Pid, _} <- Workers],
    publish_versions(42, Key),
    case EraseAll of
        true -> erts_internal:erase_persistent_terms();
        false -> true = persistent_term:erase(Key)
    end,
    gone = persistent_term:get(Key, gone),
    false = persistent_term:erase(Key),
    [Pid ! verify || {Pid, _} <- Workers],
    await_done(Workers),
    {7, {small, Small}, Ref, _, _} = Original,
    <<7:16>> = Small,
    6 = atomics:get(Ref, 1).

new_value(N) ->
    Ref = atomics:new(1, []),
    Big = append(binary:copy(<<N:16>>, 512), N),
    {N, {small, <<N:16>>}, Ref, Big,
     #{data => [binary:part(Big, 3, 251), {N, #{one => 1, two => 2}}]}}.

append(Bin, N) ->
    <<Bin/binary, N:16>>.

holder(Parent, Key, Index) ->
    V = persistent_term:get(Key),
    {7, _, _, Big, _} = V,
    <<7:16, Rest/binary>> = Big,
    undefined = put(saved_slabs, V),
    Parent ! {self(), ready},
    receive start -> ok after 5000 -> error(no_start) end,
    read_versions(72, Key, Index),
    receive verify -> ok after 5000 -> error(no_verify) end,
    V = erase(saved_slabs),
    check_value(V, Index),
    <<7:16>> = binary:part(Rest, 0, 2),
    {7, _, Ref, _, _} = V,
    ok = atomics:add(Ref, 1, 1),
    Parent ! {self(), done}.

read_versions(0, _, _) -> ok;
read_versions(Count, Key, Index) ->
    case persistent_term:get(Key, gone) of
        gone -> ok;
        Value -> check_value(Value, Index)
    end,
    true = erlang:garbage_collect(),
    erlang:yield(),
    read_versions(Count - 1, Key, Index).

check_value({N, {small, Small}, Ref, Big, #{data := [Slice, {N, M}]}}, Index) ->
    <<N:16>> = Small,
    #{one := 1, two := 2} = M,
    1026 = byte_size(Big),
    251 = byte_size(Slice),
    <<N:16>> = binary:part(Big, 1024, 2),
    Appended = append(Big, Index),
    <<Index:16>> = binary:part(Appended, 1026, 2),
    <<N:16>> = binary:part(Big, 1024, 2),
    true = is_integer(atomics:get(Ref, 1)),
    ok.

publish_versions(0, _) -> ok;
publish_versions(N, Key) ->
    ok = persistent_term:put(Key, new_value(8 + N)),
    case N rem 3 of
        0 -> true = persistent_term:erase(Key);
        _ -> ok
    end,
    erlang:yield(),
    publish_versions(N - 1, Key).

await_ready([]) -> ok;
await_ready([{Pid, _} | Rest]) ->
    receive {Pid, ready} -> await_ready(Rest) after 5000 -> error(no_ready) end.

await_done([]) -> ok;
await_done([{Pid, Monitor} | Rest]) ->
    receive
        {Pid, done} -> ok;
        {'DOWN', Monitor, process, Pid, Reason} -> error({worker_failed, Reason})
    after 10000 -> error(no_done)
    end,
    receive {'DOWN', Monitor, process, Pid, normal} -> await_done(Rest)
    after 5000 -> error(no_down)
    end.
