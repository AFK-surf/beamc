%% beamc runtime probe for the CLBG suite (NOT upstream code): standalone-executable
%% semantics the CLBG programs rely on, each checked against OTP 29.1.2 `erl`.
-module(rt_probe).
-export([main/1]).

%% G5: main/1 returns while another process still works; it prints and halts later.
main(["late"]) ->
    spawn(fun() -> receive after 100 -> ok end, io:put_chars("late\n"), halt(0) end),
    ok;
%% G5: main/1 returns, the other processes finish on their own (no halt): the beamc
%% executable exits once they are done (`erl -noshell` would keep running until killed).
main(["chain"]) ->
    P = spawn(fun() -> receive {go, N} -> io:format("chain ~b~n", [N]) end end),
    spawn(fun() -> receive after 50 -> P ! {go, 3} end end),
    ok;
%% A process blocked forever in receive: `erl` would hang; beamc exits once nothing can
%% wake it (no timer, no port input, no runnable process).
main(["stuck"]) ->
    spawn(fun() -> receive never -> ok end end),
    io:put_chars("stuck\n"),
    ok;
%% A BIF error caught with its stacktrace, then re-raised and caught again: the stacktrace
%% is a list of `{M, F, A, Loc}` frames that includes this function, both times (beamc
%% symbolizes it lazily, only when the catch clause uses it).
main(["st"]) ->
    S1 = try binary_to_atom(id(1)) catch error:badarg:S0 -> S0 end,
    S2 = try
             try binary_to_atom(id(2)) catch error:E:S3 -> erlang:raise(error, E, S3) end
         catch error:badarg:T -> T
         end,
    Ok = fun(St) -> is_list(St) andalso lists:keymember(rt_probe, 1, St)
                        andalso lists:all(fun(F) -> tuple_size(F) =:= 4 end, St) end,
    io:format("~s ~s~n", [Ok(S1), Ok(S2)]),
    halt(0);
%% P3: the first frame of `undef` is the missing function with its arguments.
main(["undef"]) ->
    try (list_to_atom("no_such_module")):f(1, two) of
        _ -> ok
    catch
        error:undef:St ->
            %% (~s only: quoting atoms with ~p/~w needs erl_scan, not in this world.)
            [{M, F, Args, Loc} | _] = St,
            io:format("~s:~s ~b args, ~s, ~b loc~n",
                      [M, F, length(Args), Args =:= [1, two], length(Loc)])
    end,
    halt(0);
%% G1: group leaders and the io protocol.
main(["gl"]) ->
    GL = group_leader(),
    User = whereis(user),
    Self = self(),
    spawn(fun() -> Self ! {child_gl, group_leader()} end),
    Child = receive {child_gl, G} -> G end,
    io:format("~s ~s~n", [GL =:= User, Child =:= GL]),
    io:put_chars(standard_io, [<<"io:">>, "put_chars", $\n]),
    io:fwrite("~s|~w|~.3f~n", ["fmt", {1, [2]}, 2.5]),
    ok = io:setopts([binary]),
    io:format("~p~n", [io:get_line('')]),
    ok = io:setopts([list]),
    io:format("~p~n", [io:get_line('')]),
    io:format("~p~n", [io:get_chars('', 3)]),
    io:format("~p~n", [io:get_line('')]),
    halt(0).

id(X) -> X.
