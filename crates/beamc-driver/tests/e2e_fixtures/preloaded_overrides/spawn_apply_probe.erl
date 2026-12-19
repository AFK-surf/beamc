-module(spawn_apply_probe).
-export([main/0, worker/2, worker/3]).

%% Spawning erlang:apply/3 and erlang:apply/2 on this module's exports, in a program
%% that links OTP 29.1.2's own erlang module (META-LOAD's spawn-apply sentence): the
%% new process enters M:F/|Args| with Args, as OTP's does. The output cannot tell
%% whether erlang.beam's apply/2,3 stub ran first (it only tail-calls erlang:apply);
%% that beamrt unwraps erlang:apply/2,3 before any export lookup is argued from
%% exports.rs resolve_call, not tested here.
main() ->
    Parent = self(),
    recv(spawn(erlang, apply, [?MODULE, worker, [Parent, apply3]])),
    recv(spawn(erlang, apply, [?MODULE, worker, [Parent, apply3_arity3, {x, [1, 2]}]])),
    recv(spawn(erlang, apply, [fun ?MODULE:worker/2, [Parent, apply2]])),
    recv(spawn(erlang, apply, [fun ?MODULE:worker/3, [Parent, apply2_arity3, <<"bin">>]])),
    {Pid, Ref} = spawn_monitor(erlang, apply, [?MODULE, worker, [Parent, monitored]]),
    recv(Pid),
    receive
        {'DOWN', Ref, process, Pid, Reason} -> erlang:display({down, Reason})
    after 5000 -> erlang:error(down_timeout)
    end,
    erlang:display(ok).

recv(Pid) ->
    receive
        {Pid, Tag, Extra} -> erlang:display({Tag, Extra})
    after 5000 -> erlang:error({timeout, Pid})
    end.

worker(Parent, Tag) ->
    Parent ! {self(), Tag, self() =/= Parent}.

worker(Parent, Tag, Extra) ->
    Parent ! {self(), Tag, Extra}.
