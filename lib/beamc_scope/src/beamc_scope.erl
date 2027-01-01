%% Runs the modules of an Island, each time in an execution scope of its own.
%%
%% Which modules are of which Island is said when the program is built:
%%
%%     beamc --emit exe --entry app:main --island plugins=plugin,plugin_* ... *.beam
%%
%% The processes of a scope hold no more memory than its limit, take no more of a processor than
%% one process does, and share nothing with the rest of the program: names, tables, atoms made at
%% run time and all else of theirs is their own, they reach no files, no network and no other
%% process than those whose pids they were given, and when the scope ends all of it is gone
%% but for messages it sent that are still to be received. That is meant to hold whatever the code of
%% an Island does, but every audit so far has found ways around it: see README.md before you run code
%% that you do not trust. What a scope sends, returns or is called with is copied, and must not hold
%% funs or ports, nor atoms that the program was not built with when it comes out of the scope.
%%
%% The entry of a scope is written where it is started, as `fun plugin:render/1': anywhere else the
%% compiler refuses a function of an Island.
-module(beamc_scope).

-export([run/3, start/3, stop/1, info/1, pid/1, result/1]).
-export([call/2]).
-export_type([scope/0, options/0, entry/0, failure/0]).

%% Milliseconds a process of a scope has to take the answer to what it printed. After that nothing
%% more is printed for the scope.
-define(ANSWER_TAKEN, 60000).

-record(scope, {runner :: pid(), first :: pid()}).

%% A scope that was started. It ends when its entry returns or raises, when it is stopped, when it
%% is out of memory, or when the process that started it ends.
-opaque scope() :: #scope{}.

%% `memory': the bytes the scope may hold, all told.
%% `timeout': the milliseconds `run/3' waits.
%% `output': is called, in a process outside the scope, with what the scope prints. Without it,
%% printing fails in the scope, as it does when the group leader has ended.
-type options() :: #{memory := pos_integer(), timeout => timeout(), output => fun((binary()) -> term())}.

-type entry() :: fun((term()) -> term()).
-type mfa_call() :: {module(), atom(), [term()]}.

%% `{crashed, crashed}' stands for a reason that is too large to tell, or not for this side.
%% `system_limit': there is no room for another scope.
-type failure() :: memory_exceeded | timed_out | stopped | system_limit | {crashed, term()}.

%% Calls `Entry' with `Input' in a new scope and waits until the scope has ended. The answer is what
%% `Entry' returned, which is whatever the Island likes: check it before use.
-spec run(options(), entry(), term()) -> {ok, term()} | {error, failure()}.
run(Options, Entry, Input) ->
    case open(Options, Entry, Input) of
        {ok, Scope, Monitor} ->
            receive
                {'DOWN', Monitor, process, _, Reason} -> result(Reason)
            after maps:get(timeout, Options, infinity) ->
                beamc_rt:scope_stop(Scope#scope.first),
                receive
                    {'DOWN', Monitor, process, _, {stopped, _}} -> {error, timed_out};
                    {'DOWN', Monitor, process, _, Reason} -> result(Reason)
                end
            end;
        Error -> Error
    end.

%% Calls `Entry' with `Input' in a new scope and does not wait. The two sides then send each other
%% messages, as any processes do, through the pids in `Input' and in what comes back.
-spec start(options(), entry(), term()) -> {ok, scope()} | {error, system_limit}.
start(Options, Entry, Input) ->
    case open(Options, Entry, Input) of
        {ok, Scope, Monitor} ->
            erlang:demonitor(Monitor, [flush]),
            {ok, Scope};
        Error -> Error
    end.

%% Ends the scope now. When `stop/1' returns, none of its processes runs any more and its memory is
%% free, except for messages it sent that are still to be received: the bytes of those are returned.
-spec stop(scope()) -> non_neg_integer().
stop(#scope{runner = Runner, first = First}) ->
    Monitor = erlang:monitor(process, Runner),
    ok = beamc_rt:scope_stop(First),
    receive
        {'DOWN', Monitor, process, _, {stopped, Left}} -> Left;
        {'DOWN', Monitor, process, _, _} -> 0
    end.

%% What the scope holds now, the most it has held (to within a 64th of its limit) and how many
%% processes it has, one of them its group leader.
-spec info(scope()) -> #{memory := non_neg_integer(), peak := non_neg_integer(), processes := non_neg_integer()} | undefined.
info(#scope{first = First}) ->
    case beamc_rt:scope_info(First) of
        {Memory, Peak, Processes} -> #{memory => Memory, peak => Peak, processes => Processes};
        undefined -> undefined
    end.

%% The process that ends when the scope has ended, to monitor. `result/1' reads the reason.
-spec pid(scope()) -> pid().
pid(#scope{runner = Runner}) -> Runner.

%% What the reason in the `DOWN' message of a scope's `pid/1' says.
-spec result(term()) -> {ok, term()} | {error, failure()}.
result({returned, Value}) -> {ok, Value};
result({stopped, _}) -> {error, stopped};
result({crashed, _} = Crashed) -> {error, Crashed};
result(memory_exceeded) -> {error, memory_exceeded};
result(_) -> {error, stopped}.

open(#{memory := Memory} = Options, Entry, Input) when is_function(Entry, 1) ->
    {type, external} = erlang:fun_info(Entry, type),
    {module, Module} = erlang:fun_info(Entry, module),
    {name, Name} = erlang:fun_info(Entry, name),
    Call = {Module, Name, [Input]},
    case Options of
        #{output := Output} ->
            Secret = make_ref(),
            Printer = printer(Output, Secret),
            try open(Memory, Module, Printer, Call) of
                Opened -> Printer ! {Secret, Opened}, Opened
            catch
                Class:Reason:Trace ->
                    Printer ! {Secret, none},
                    erlang:raise(Class, Reason, Trace)
            end;
        #{} -> open(Memory, Module, none, Call)
    end.

open(Memory, Module, Printer, Call) ->
    try beamc_rt:scope_start(Memory, Module, {?MODULE, call, [Printer, Call]}) of
        {Runner, Monitor, First} -> {ok, #scope{runner = Runner, first = First}, Monitor}
    catch
        error:system_limit -> {error, system_limit}
    end.

%% The process outside the scope that hands what the scope prints to `Output'. It takes text and
%% nothing else: a request to a real I/O server may name a function for that server to call.
%% An answer is the Mainland's memory until it is received, and who asks need not receive it. So
%% each text comes from a process of its own, which ends when it has its answer, and there is no
%% next answer before it has ended.
%% Any process of the scope may find out who this is and send it anything. It could send the same
%% to whomever it says it is, but not the `Secret'.
printer(Output, Secret) ->
    Owner = self(),
    spawn(fun() ->
        Monitor = erlang:monitor(process, Owner),
        receive
            {Secret, {ok, #scope{runner = Runner}, _}} -> print(Output, erlang:monitor(process, Runner));
            {Secret, _} -> ok;
            {'DOWN', Monitor, process, _, _} -> ok
        end
    end).

print(Output, Monitor) ->
    receive
        {print, From, Text} when is_pid(From), is_binary(Text) ->
            case unicode:characters_to_binary(Text) of
                Text ->
                    Output(Text),
                    Asked = erlang:monitor(process, From),
                    From ! {printed, self()},
                    receive
                        {'DOWN', Asked, process, _, _} -> print(Output, Monitor);
                        {'DOWN', Monitor, process, _, _} -> ok
                    after ?ANSWER_TAKEN -> ok
                    end;
                _ -> print(Output, Monitor)
            end;
        {'DOWN', Monitor, process, _, _} -> ok;
        _ -> print(Output, Monitor)
    end.

%% What the first process of a scope runs: calls the entry, with a group leader and with the tables
%% that the modules of OTP expect wherever they run.
-spec call(pid() | none, mfa_call()) -> term().
call(Printer, {Module, Name, Args}) ->
    First = self(),
    {Leader, Ready} = spawn_monitor(fun() ->
        tables(),
        First ! {ready, self()},
        lead(Printer)
    end),
    receive {ready, Leader} -> erlang:demonitor(Ready, [flush]) end,
    erlang:group_leader(Leader, First),
    apply(Module, Name, Args).

%% No application has settings in a scope, and what is logged there goes nowhere.
tables() ->
    ac_tab = ets:new(ac_tab, [named_table, public]),
    case erlang:function_exported(logger_config, create, 3) of
        true -> logger_config:create(logger_config:new(logger), primary, #{level => none});
        false -> ok
    end.

lead(Printer) ->
    receive
        {io_request, From, ReplyAs, Request} ->
            From ! {io_reply, ReplyAs, io_request(Request, Printer)},
            lead(Printer);
        _ -> lead(Printer)
    end.

io_request(_, none) -> {error, terminated};
io_request({put_chars, Encoding, Chars}, Printer) ->
    try unicode:characters_to_binary(Chars, Encoding) of
        <<>> -> ok;
        Text when is_binary(Text) -> hand(Text, Printer);
        _ -> {error, no_translation}
    catch
        _:_ -> {error, put_chars}
    end;
io_request({put_chars, Encoding, Module, Name, Args}, Printer) ->
    try apply(Module, Name, Args) of
        Chars -> io_request({put_chars, Encoding, Chars}, Printer)
    catch
        _:_ -> {error, Name}
    end;
io_request({requests, Requests}, Printer) when is_list(Requests) ->
    lists:foldl(fun
        (Request, ok) -> io_request(Request, Printer);
        (_, Error) -> Error
    end, ok, Requests);
io_request(_, _) -> {error, enotsup}.

%% Has `Text' printed, and waits until it is.
hand(Text, Printer) ->
    {_, Monitor} = spawn_monitor(fun() ->
        Gone = erlang:monitor(process, Printer),
        Printer ! {print, self(), Text},
        receive
            {printed, Printer} -> exit(printed);
            {'DOWN', Gone, process, _, _} -> ok
        end
    end),
    receive
        {'DOWN', Monitor, process, _, printed} -> ok;
        {'DOWN', Monitor, process, _, _} -> {error, terminated}
    end.
