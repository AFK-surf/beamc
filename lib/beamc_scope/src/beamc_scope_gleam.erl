%% `beamc/scope' of Gleam in terms of `beamc_scope'.
-module(beamc_scope_gleam).

-export([limits/2, printing/2, memory/1, info/1]).

limits(Memory, Millis) -> #{memory => Memory, timeout => Millis}.

memory(Memory) -> #{memory => Memory}.

printing(Options, Print) -> Options#{output => Print}.

info(Scope) ->
    case beamc_scope:info(Scope) of
        #{memory := Memory, peak := Peak, processes := Processes} -> {ok, {info, Memory, Peak, Processes}};
        undefined -> {error, nil}
    end.
