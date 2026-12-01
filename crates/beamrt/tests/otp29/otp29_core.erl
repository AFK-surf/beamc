-module(otp29_core).
-export([main/0]).

main() ->
    Terms = [0, -3, 1 bsl 37, -(1 bsl 128), 1.23, -0.0, [], atom, 'é漢',
             <<>>, <<1, 2, 3>>, <<1:3, 15:5, 4:4>>, "abcd", [1, a, 2 | foo],
             {name, <<"12345678901234567890123">>}, #{}, #{a => [1, 2], b => #{x => -3}},
             fun erlang:abs/1],
    Hashes = [{erlang:phash(T, 4294967296), erlang:phash2(T, 4294967296)} || T <- Terms],
    erlang:display({hashes, Hashes}),
    erlang:display({parse, erts_internal:list_to_integer("-0017xyz", 10),
                    erts_internal:list_to_integer("999999999999999999", 10),
                    erts_internal:binary_to_integer(<<"-000FF">>, 16),
                    erts_internal:binary_to_integer(<<"!00000000000000000">>, 10)}),
    erlang:display({format, erts_internal:term_to_string({a, 12345}, 3),
                    erts_internal:term_to_string(#{a => 1}, undefined)}),
    erlang:display({map, erts_internal:term_type(#{a => 1}),
                    lists:sort(tuple_to_list(erts_internal:map_to_tuple_keys(#{b => 1, a => 2, 3 => 1})))}),
    erlang:display({md5, erlang:md5_final(erlang:md5_update(erlang:md5_init(), [<<"some">>, " text"]))}),
    ports(),
    diagnostics().

ports() ->
    P = erts_internal:open_port({fd, 0, 1}, [binary, out]),
    true = is_port(P),
    true = erlang:port_set_data(P, {beamrt, <<1, 2>>}),
    {name, Name} = erts_internal:port_info(P, name),
    erlang:display({port, Name, erlang:port_get_data(P),
                    erts_internal:port_command(P, <<>>, [force]),
                    erts_internal:port_command(P, <<>>, [invalid]),
                    erts_internal:port_control(P, 0, <<>>)}),
    true = erts_internal:port_close(P),
    undefined = erts_internal:port_info(P),
    ok.

diagnostics() ->
    ok = erts_internal:system_check(schedulers),
    false = erts_internal:scheduler_wall_time(true),
    [H | _] = statistics(scheduler_wall_time),
    {Id, Active, Total} = H,
    true = is_integer(Id) andalso Active >= 0 andalso Total >= Active,
    true = erts_internal:scheduler_wall_time(false),
    undefined = statistics(scheduler_wall_time),
    erlang:display({diagnostics, true}).
