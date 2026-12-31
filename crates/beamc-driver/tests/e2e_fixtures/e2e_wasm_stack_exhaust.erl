-module(e2e_wasm_stack_exhaust).
-export([main/0, try_child/1, catch_child/1, deep/1]).

%% Stack exhaustion ends the overflowing process with `system_limit` on both native and Wasm,
%% and cannot be caught by `try ... catch` or legacy `catch`. The instance continues.
main() ->
    Self = self(),
    {P1, M1} = spawn_monitor(?MODULE, try_child, [Self]),
    erlang:display({try_down, wait_down(P1, M1)}),
    {P2, M2} = spawn_monitor(?MODULE, catch_child, [Self]),
    erlang:display({catch_down, wait_down(P2, M2)}),
    erlang:display(after_overflow).

try_child(Parent) ->
    R = try deep(1 bsl 40) of
            V -> {returned, V}
        catch
            C:Reason -> {caught, C, Reason}
        end,
    Parent ! {unexpected, try_child, R}.

catch_child(Parent) ->
    R = (catch deep(1 bsl 40)),
    Parent ! {unexpected, catch_child, R}.

wait_down(Pid, Mon) ->
    receive
        {unexpected, Which, R} -> {unexpected, Which, R};
        {'DOWN', Mon, process, Pid, Reason} -> Reason
    after 60000 -> timeout
    end.

deep(0) -> [];
deep(N) -> [$a | deep(N - 1)].
