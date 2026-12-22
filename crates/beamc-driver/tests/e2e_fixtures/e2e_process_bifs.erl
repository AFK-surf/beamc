%% Process BIFs against OTP 29.1.2: signal order after `exit(Pid, kill)`, monitors, aliases,
%% timers, and the options each BIF refuses. Every line is what OTP prints (undistributed node).
-module(e2e_process_bifs).
-export([main/0]).

show(Name, F) ->
    Result = try F() catch Class:Reason -> {Class, Reason} end,
    erlang:display({Name, Result}).

%% Messages received until 50 ms pass without one, oldest first.
flush() ->
    receive
        {'DOWN', _, process, _, Reason} -> [{down, Reason} | flush()];
        {'EXIT', _, Reason} -> [{exit, Reason} | flush()];
        {cancel_timer, _, Left} -> [{cancel_timer, Left} | flush()];
        M -> [M | flush()]
    after 50 -> []
    end.

idle() -> receive stop -> ok end.
busy() -> receive stop -> ok after 0 -> busy() end.

%% The one answer 40 fresh processes give right after they are killed.
killed(Body, F) ->
    Answers = [begin P = spawn(Body), exit(P, kill), F(P) end || _ <- lists_seq(40)],
    case Answers of
        [A | Rest] -> case [B || B <- Rest, B =/= A] of [] -> A; Other -> {mixed, A, Other} end
    end.
lists_seq(0) -> [];
lists_seq(N) -> [N | lists_seq(N - 1)].

ext_ref() -> binary_to_term(<<131,90,0,1,119,3,"a@b",0,0,0,1,0,0,0,9>>).
ext_pid() -> binary_to_term(<<131,88,119,3,"a@b",0,0,0,5,0,0,0,0,0,0,0,1>>).

main() ->
    S = self(),
    P = spawn(fun idle/0),
    {D, DM} = spawn_monitor(fun() -> ok end),
    receive {'DOWN', DM, _, _, _} -> ok end,
    %% Signals sent after the one that ends the process find it gone.
    Monitor = fun(Q) -> R = monitor(process, Q), receive {'DOWN', R, _, _, Why} -> Why end end,
    Link = fun(Q) -> link(Q), receive {'EXIT', Q, Why} -> Why end end,
    process_flag(trap_exit, true),
    show(killed_monitor, fun() -> {killed(fun idle/0, Monitor), killed(fun busy/0, Monitor)} end),
    show(killed_link, fun() -> {killed(fun idle/0, Link), killed(fun busy/0, Link)} end),
    process_flag(trap_exit, false),
    %% demonitor
    show(demonitor_twice, fun() -> R = monitor(process, P), {demonitor(R, [info]), demonitor(R, [info]), demonitor(R)} end),
    show(demonitor_at_once, fun() -> R = monitor(process, D), {demonitor(R, [info]), flush()} end),
    show(demonitor_flush, fun() -> R = monitor(process, D), receive after 20 -> ok end, self() ! x, {demonitor(R, [flush, info]), flush()} end),
    show(demonitor_no_monitor, fun() -> {demonitor(make_ref()), demonitor(make_ref(), [info])} end),
    [show({demonitor, O}, fun() -> demonitor(make_ref(), O) end) || O <- [[x], [info | x], info]],
    show(demonitor_external, fun() -> demonitor(ext_ref()) end),
    show(monitor_other_node, fun() -> monitor(process, {name, 'a@b'}) end),
    %% aliases
    show(alias, fun() -> A = alias(), A ! 1, A ! 2, {flush(), unalias(A), unalias(A)} end),
    show(alias_reply, fun() -> A = alias([reply]), A ! 1, A ! 2, {flush(), unalias(A)} end),
    show(alias_last_mode, fun() -> A = alias([reply, explicit_unalias]), A ! 1, A ! 2, {flush(), unalias(A)} end),
    show(alias_demonitor, fun() -> A = alias([reply]), R = {demonitor(A), demonitor(A, [info])}, A ! 1, {R, flush()} end),
    show(monitor_alias_reply, fun() -> R = monitor(process, P, [{alias, reply_demonitor}]), R ! 1, R ! 2, {flush(), demonitor(R, [info])} end),
    [show({alias, O}, fun() -> alias(O) end) || O <- [[x], [reply | x], reply]],
    show(unalias, fun() -> {unalias(make_ref()), unalias(ext_ref())} end),
    show(unalias_atom, fun() -> unalias(x) end),
    %% arguments
    [show({unlink, X}, fun() -> unlink(X) end) || X <- [x, 1]],
    [show({send, O}, fun() -> {erlang:send(S, m, O), flush()} end) || O <- [[], [priority], [x], [nosuspend | x], nosuspend]],
    [show({spawn_opt, O}, fun() -> is_pid(spawn_opt(fun() -> ok end, [O])) end)
     || O <- [x, {x, 1}, {link, true}, {scheduler, 0}, {scheduler, 1}, {scheduler, -1}, {scheduler, 1000000}, {async_dist, x}]],
    show(async_dist, fun() -> spawn_opt(fun() -> S ! process_info(self(), async_dist) end, [{async_dist, true}]), flush() end),
    %% timers end with their process
    show(timer_dead, fun() -> erlang:cancel_timer(erlang:send_after(5000, D, m)) end),
    show(timer_dies, fun() ->
        Q = spawn(fun idle/0), T = erlang:send_after(5000, Q, m), Left = is_integer(erlang:read_timer(T)),
        exit(Q, kill), is_process_alive(Q), receive after 50 -> ok end, {Left, erlang:read_timer(T), erlang:cancel_timer(T)} end),
    show(timer_external_pid, fun() -> erlang:send_after(1, ext_pid(), m) end),
    show(timer_external_ref, fun() -> {erlang:read_timer(ext_ref()), erlang:cancel_timer(ext_ref()), erlang:cancel_timer(ext_ref(), [{async, true}]), flush()} end),
    %% group_leader/2 waits for its target: two processes setting each other's, and a suspended one.
    show(group_leader_mutual, fun() ->
        Q = spawn(fun() -> receive go -> [group_leader(self(), S) || _ <- lists_seq(200)], S ! done end end),
        Q ! go, Mine = [ok || true <- [group_leader(S, Q) || _ <- lists_seq(200)]], {length(Mine), flush()} end),
    show(group_leader_suspended, fun() -> erlang:suspend_process(P), R = group_leader(S, P), erlang:resume_process(P), R end),
    P ! stop.
