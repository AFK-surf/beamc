%% The exit signals of a port. Expected = OTP 29.1.2.
%% - A port that ends `normal`, however it ends, tells a linked process that traps exits and no other.
%% - A message that is no request, or names a process the port is not connected to, leaves the port open
%%   and sends the connected process, whoever sent the message and linked or not, the signal `badsig`.
%% - The end of a linked process closes the port, a `normal` one only that of the connected process.
-module(e2e_port_signals).
-export([main/0]).

main() ->
    [ends(L, F) || {L, F} <-
        [{close_message, fun(P) -> P ! {self(), close} end},
         {port_close, fun(P) -> port_close(P) end},
         {exit_normal, fun(P) -> exit(P, normal) end},
         {exit_normal_by_other, fun(P) -> other(fun() -> exit(P, normal) end) end},
         {exit_foo, fun(P) -> exit(P, foo) end},
         {unlinked, fun(P) -> unlink(P), P ! {self(), close} end}]],
    ends(program_ends, fun(P) -> P ! {self(), {command, "\n"}} end, "read x"),
    Other = spawn(fun() -> receive never -> ok end end),
    [bad(M, fun(P) -> P ! M end)
     || M <- [junk, {}, {a, b}, {a, b, c}, 1, []]],
    [bad({own, C}, fun(P) -> {_, C} = P ! {self(), C} end)
     || C <- [junk, {command}, {command, foo}, {command, [300]}, {command, <<1:3>>}, {connect, 1}, {connect, foo}]],
    [bad({other_pid, C}, fun(P) -> {Other, C} = P ! {Other, C} end)
     || C <- [close, {command, "x"}, junk]],
    bad(by_other, fun(P) -> other(fun() -> P ! junk end) end),
    bad(by_other_its_pid, fun(P) -> other(fun() -> P ! {self(), close}, sent end) end),
    bad(unlinked, fun(P) -> unlink(P), P ! junk end),
    bad(send_3, fun(P) -> erlang:send(P, junk, [nosuspend]) end),
    bad(named, fun(P) -> register(e2e_port, P), e2e_port ! junk end),
    [other_ends(L, How, Why) || L <- [linked, not_linked], How <- [owner, connected_later, not_owner], Why <- [normal, shutdown, foo]],
    erlang:display(done).

%% A process that ends, linked to the port or not, and the port's connected process or not: is the port
%% still open, and what does its opener, linked and trapping exits, get?
other_ends(L, How, Why) ->
    {_, Ref} =
        spawn_monitor(
          fun() ->
                  process_flag(trap_exit, true),
                  S = self(),
                  {Q, R} = spawn_monitor(fun() ->
                                                 P = case How of
                                                         owner -> open_port({spawn, "cat"}, []);
                                                         _ -> receive {port, P0} -> P0 end
                                                     end,
                                                 case L of linked -> link(P); not_linked -> unlink(P) end,
                                                 S ! {port, P},
                                                 receive go -> exit(Why) end
                                         end),
                  case How of
                      owner -> ok;
                      not_owner -> Q ! {port, open_port({spawn, "cat"}, [])};
                      connected_later -> P1 = open_port({spawn, "cat"}, []), P1 ! {S, {connect, Q}}, receive {P1, connected} -> ok end, Q ! {port, P1}
                  end,
                  P2 = receive {port, X} -> X end,
                  Q ! go,
                  receive {'DOWN', R, process, Q, Why} -> ok end,
                  receive after 50 -> ok end,
                  erlang:display({ends, L, How, Why, port_open, erlang:port_info(P2, id) =/= undefined, flush(P2)}),
                  catch port_close(P2)
          end),
    receive {'DOWN', Ref, process, _, normal} -> ok end.

ends(L, F) -> ends(L, F, "cat").
ends(L, F, Command) ->
    [erlang:display({L, trap_exit, Trap,
                     run(Trap, fun(P) ->
                                       Ref = monitor(port, P),
                                       F(P),
                                       receive {'DOWN', Ref, port, P, Why} -> {Why, flush(P)} end
                               end, Command)}) || Trap <- [false, true]].

bad(L, F) ->
    [erlang:display({bad, L, trap_exit, Trap,
                     run(Trap, fun(P) ->
                                       R = F(P),
                                       Got = receive {'EXIT', P, Why} -> Why end,
                                       {_, Me} = erlang:port_info(P, connected),
                                       case R of {Q, C} when is_pid(Q) -> {{pid, C}, Got, Me =:= self()}; _ -> {R, Got, Me =:= self()} end
                               end, "cat")}) || Trap <- [false, true]].

%% `F(Port)` in a process of its own, which opened the port: its result or its exit reason.
run(Trap, F, Command) ->
    {Pid, Ref} = spawn_monitor(fun() ->
                                       process_flag(trap_exit, Trap),
                                       exit({result, F(open_port({spawn, Command}, []))})
                               end),
    receive {'DOWN', Ref, process, Pid, {result, R}} -> R; {'DOWN', Ref, process, Pid, Why} -> {died, Why} end.

other(F) ->
    {Pid, Ref} = spawn_monitor(fun() -> exit({result, F()}) end),
    receive {'DOWN', Ref, process, Pid, {result, R}} -> R end.

flush(P) -> receive {'EXIT', P, Why} -> [{exit, Why} | flush(P)]; {P, closed} -> [closed | flush(P)]; M -> [M | flush(P)] after 20 -> [] end.
