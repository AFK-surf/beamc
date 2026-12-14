%% Entry of a program that links OTP's prim_file and erl_tracer and does not boot OTP
%% (scripts/test-beamc-on-load.py). The runtime has called their on_load/0 functions, as
%% erl_init:start/2 does: prim_file's NIF library answers and its helper process (initial
%% call prim_file:start/0) runs, and erl_tracer's NIFs answer as erl_tracer_nif.c does.
%% main/0 returns: the helper, a system process, does not keep the program alive.
-module(ei_static_nifs).
-export([main/0]).
main() ->
    {ok, _} = prim_file:get_cwd(),
    Calls = [element(2, erlang:process_info(P, initial_call)) || P <- erlang:processes()],
    erlang:display([C || C <- Calls, C =:= {prim_file, start, 0}]),
    {Dead, Ref} = spawn_monitor(fun() -> ok end),
    receive {'DOWN', Ref, process, Dead, _} -> ok end,
    erlang:display(erl_tracer:enabled(trace_status, Dead, self())),
    erlang:display(erl_tracer:enabled(call, self(), self())),
    ok = erl_tracer:trace(call, self(), self(), {m, f, []}, #{extra => x}),
    Self = self(),
    receive Msg -> erlang:display(Msg =:= {trace, Self, call, {m, f, []}, x}) end,
    ok.
