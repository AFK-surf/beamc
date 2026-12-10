%% The runtime's `standard_error` I/O server (scripts/test-beamc-standard-error.py).
%% main/0 links only stdlib; logger/0 also links kernel's logger modules and writes a
%% report through a logger_std_h handler whose device is standard_error.
-module(standard_error).
-export([main/0, logger/0, handover/0, first_writes/0, midrequest/0, slow_chars/0]).

main() ->
    Pid = whereis(standard_error),
    true = is_pid(Pid),
    Pid = whereis(standard_error),
    true = lists:member(standard_error, registered()),
    ok = io:format(standard_error, "format ~p~n", [1]),
    ok = io:put_chars(standard_error, <<"put_chars\n">>),
    ok = io:put_chars(standard_error, ["unicode ", 252, $\n]),
    ok = io:fwrite(standard_error, "~ts~n", [[10003]]),
    standard_error ! {io_request, self(), make_ref(), {put_chars, latin1, <<"raw request\n">>}},
    receive {io_reply, _, ok} -> ok end,
    {error, {request, {get_line, unicode, "> "}}} = request({get_line, unicode, "> "}),
    {error, {request, {get_chars, unicode, "", 1}}} = request({get_chars, unicode, "", 1}),
    {error, _} = io:get_line(standard_error, "> "),
    ok = io:setopts(standard_error, [{encoding, unicode}]),
    true = lists:member({encoding, unicode}, io:getopts(standard_error)),
    %% The program takes the name, as kernel's standard_error server does. The runtime's
    %% server keeps running without the name and still answers its old pid.
    Own = spawn(fun() -> receive stop -> ok end end),
    true = register(standard_error, Own),
    Own = whereis(standard_error),
    true = is_process_alive(Pid),
    [] = erlang:process_info(Pid, registered_name),
    ok = io:put_chars(Pid, "late\n"),
    %% As in OTP, nothing answers under the name once the program's own server is gone.
    Ref = monitor(process, Own),
    Own ! stop,
    receive {'DOWN', Ref, process, Own, normal} -> ok end,
    undefined = whereis(standard_error),
    {'EXIT', {badarg, _}} = catch io:format(standard_error, "gone~n", []),
    io:format("stdout~n"),
    erlang:halt(0).

%% Writers keep writing while the program takes the name over from the runtime's server
%% (on the host target with several schedulers): every write succeeds, and every line
%% reaches stderr, whichever server answered it (the test's own server passes them on).
handover() ->
    Self = self(),
    Runtime = whereis(standard_error),
    Own = spawn(fun() -> own_server(Runtime) end),
    Writers = [spawn(fun() -> Self ! {self(), write(W, 300, 0)} end) || W <- lists:seq(1, 8)],
    true = register(standard_error, Own),
    0 = lists:sum([receive {W, Failed} -> Failed end || W <- Writers]),
    Own = whereis(standard_error),
    io:format("stdout~n"),
    erlang:halt(0).

%% Processes that start at once and write to standard_error for the first time (on the host
%% target with several schedulers): every first write finds the name.
first_writes() ->
    Self = self(),
    Writers = [spawn(fun() -> Self ! {self(), write(W, 20, 0)} end) || W <- lists:seq(1, 16)],
    0 = lists:sum([receive {W, Failed} -> Failed end || W <- Writers]),
    io:format("stdout~n"),
    erlang:halt(0).

%% The program takes the name while the runtime's server runs a request's callback: that
%% request is still answered and written, then the server ends.
midrequest() ->
    Self = self(),
    true = register(standard_error_test_main, Self),
    Pid = whereis(standard_error),
    Ref = monitor(process, Pid),
    Writer = spawn(fun() ->
        Self ! {self(), io:request(standard_error, {put_chars, unicode, ?MODULE, slow_chars, []})}
    end),
    receive {in_callback, _} -> ok end,
    Own = spawn(fun() -> own_server(Pid) end),
    true = register(standard_error, Own),
    receive {Writer, ok} -> ok end,
    true = is_process_alive(Pid),
    false = receive {'DOWN', Ref, process, Pid, _} -> true after 0 -> false end,
    io:format("stdout~n"),
    erlang:halt(0).

%% Runs inside the runtime's server; waits until the program has taken the name.
slow_chars() ->
    main_process() ! {in_callback, self()},
    receive after 200 -> ok end,
    "slow\n".

main_process() -> whereis(standard_error_test_main).

%% Writes lines `w<Writer>:<N>`; counts writes that raised (any exception).
write(_, 0, Failed) -> Failed;
write(W, N, Failed) ->
    try io:format(standard_error, "w~b:~b~n", [W, N]) of
        ok -> write(W, N - 1, Failed)
    catch
        _:_ -> write(W, N - 1, Failed + 1)
    end.

%% The program's own I/O server in these tests: passes every request on to the runtime's
%% server (by pid), which answers the writer and writes the line.
own_server(Runtime) ->
    receive Request -> Runtime ! Request end,
    own_server(Runtime).

request(Req) ->
    Ref = make_ref(),
    standard_error ! {io_request, self(), Ref, Req},
    receive {io_reply, Ref, Reply} -> Reply end.

logger() ->
    %% What a booted kernel would have started: the application controller and logger's
    %% server, plus logger_sup, which a handler process is started under.
    Kernel = {application, kernel, [{description, "kernel"}, {vsn, "0"}, {modules, []},
                                    {registered, []}, {applications, []}, {env, []}]},
    {ok, _} = application_controller:start(Kernel),
    {ok, _} = logger_server:start_link(),
    {ok, _} = logger_sup:start_link(),
    %% Replaces the primordial handler, which prints to standard_io.
    ok = logger:remove_handler(simple),
    ok = logger:add_handler(stderr_h, logger_std_h, #{config => #{type => standard_error},
                                                      formatter => {logger_formatter, #{single_line => true, template => [msg, "\n"]}}}),
    logger:error("logged ~p", [42]),
    ok = logger_std_h:filesync(stderr_h),
    io:format("stdout~n"),
    erlang:halt(0).
