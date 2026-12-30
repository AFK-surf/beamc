%% The runtime's `standard_error` I/O server (scripts/test-beamc-standard-error.py).
%% main/0 links only stdlib; logger/0 also links kernel's logger modules and writes a
%% report through a logger_std_h handler whose device is standard_error; linked/0 links
%% kernel's standard_error module, which owns the name instead.
-module(stderr_io).
-compile(nowarn_deprecated_catch).
-export([main/0, logger/0, first_writes/0, linked/0]).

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
    %% The name is the runtime's server's for good: register/2 is `badarg`, as for any name
    %% that is taken.
    Own = spawn(fun() -> receive stop -> ok end end),
    {'EXIT', {badarg, _}} = catch register(standard_error, Own),
    Pid = whereis(standard_error),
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

%% Writes lines `w<Writer>:<N>`; counts writes that raised (any exception).
write(_, 0, Failed) -> Failed;
write(W, N, Failed) ->
    try io:format(standard_error, "w~b:~b~n", [W, N]) of
        ok -> write(W, N - 1, Failed)
    catch
        _:_ -> write(W, N - 1, Failed + 1)
    end.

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

%% Linked with kernel's standard_error module (not this module: its name would claim the
%% name too) and kernel not started: as in OTP, nothing is
%% registered under the name, and a write to it is `badarg`.
linked() ->
    undefined = whereis(standard_error),
    {'EXIT', {badarg, _}} = catch io:format(standard_error, "nobody~n", []),
    io:format("stdout~n"),
    erlang:halt(0).
