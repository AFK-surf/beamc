%% P1 (Track 7E): BIFs that real popular apps hit at run time (cowlib, jsx, jason, ra, plug,
%% ecto, Elixir stdlib) and that beamrt lacks; each line is one BIF with its OTP 29 result.
-module(pa_gap_bifs).
-export([main/0]).
t(F) -> try F() of V -> V catch C:R -> {C, R} end.
main() ->
    erlang:display(t(fun() -> erlang:apply(lists, reverse, [[1, 2]]) end)),
    erlang:display(t(fun() -> erlang:float_to_list(1.5, [short]) end)),
    erlang:display(t(fun() -> erlang:float_to_binary(0.1, [short]) end)),
    erlang:display(t(fun() -> erlang:float_to_binary(1.5, [{decimals, 2}]) end)),
    erlang:display(t(fun() -> erlang:convert_time_unit(1500, millisecond, second) end)),
    erlang:display(t(fun() -> X = id(5), is_integer(X, 1, 10) end)),
    erlang:display(t(fun() -> erlang:md5(<<"abc">>) end)),
    erlang:display(t(fun() -> erlang:module_loaded(pa_gap_bifs) end)),
    erlang:display(t(fun() -> erlang:system_info(os_type) end)),
    erlang:display(t(fun() -> maps:from_keys([a], 0) end)),
    erlang:display(t(fun() -> binary:referenced_byte_size(<<"abc">>) end)),
    erlang:display(t(fun() -> is_function(erlang:make_fun(lists, reverse, 1), 1) end)),
    erlang:display(t(fun() -> R = erlang:monitor(process, self(), [{alias, demonitor}]), is_reference(R) end)),
    erlang:display(t(fun() -> {{Y, _, _}, _} = erlang:universaltime(), Y > 2000 end)),
    erlang:display(t(fun() -> erlang:crc32(<<"abc">>) end)),
    erlang:display(t(fun() -> erlang:adler32(<<"abc">>) end)),
    erlang:display(t(fun() -> erlang:delete_element(1, {a, b}) end)),
    erlang:display(t(fun() -> erlang:insert_element(1, {b}, a) end)),
    erlang:display(t(fun() -> is_list(erlang:ref_to_list(make_ref())) end)),
    erlang:display(t(fun() -> is_list(erlang:pid_to_list(self())) end)),
    erlang:display(t(fun() -> erlang:nodes() end)),
    erlang:display(t(fun() -> {arity, 1} = erlang:fun_info(fun id/1, arity) end)),
    erlang:display(t(fun() -> erlang:cancel_timer(make_ref(), [{async, false}]) end)),
    erlang:display(t(fun() -> is_pid(erlang:group_leader()) end)),
    erlang:display(t(fun() -> is_binary(iolist_to_binary(erlang:term_to_iovec(abc))) end)),
    erlang:display(t(fun() -> erlang:bitstring_to_list(<<1, 2:3>>) end)),
    erlang:display(t(fun() -> erlang:decode_packet(line, <<"ab\ncd">>, []) end)),
    erlang:display(t(fun() -> is_integer(erlang:time_offset()) end)),
    erlang:display(t(fun() -> {Mega, _, _} = os:timestamp(), Mega > 0 end)),
    ok.
id(X) -> X.
