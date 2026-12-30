-module(wasm_chunk_entry).
-export([main/1, count/2]).

%% A direct body pops its frame into the previous stack chunk exactly when the
%% frame starts its own chunk. Under stack stress every chunk holds one frame,
%% so a tail call that pops the only frame of a chunk enters its callee at that
%% chunk's link. Each entry from Scheme S must retire such an empty chunk first.
%%
%% Forced collections at every safepoint scan every live frame, so the
%% stress_gc builds run a shallower descent.
main([Arg]) ->
    Depth = list_to_integer(Arg),
    Before = stack_words(),
    Depth = deep(Depth),
    true = stack_words() < Before + 64,
    Sum = Depth * (Depth + 1) div 2,
    Sum = via_receive(Depth),
    Sum = via_apply(Depth),
    erlang:display({ok, Depth}).

%% Every level enters deep/1 through hop/1. The yield resumes hop/1 in its
%% Scheme S continuation, which pops the frame and tail-calls the direct body.
deep(0) -> 0;
deep(N) -> 1 + hop(N - 1).

hop(N) ->
    true = erlang:yield(),
    deep(N).

via_receive(N) ->
    receive
        never -> erlang:error(unexpected)
    after 0 -> count(N, 0)
    end.

via_apply(N) ->
    Module = binary_to_atom(atom_to_binary(?MODULE)),
    Module:count(N, 0).

count(0, Sum) -> Sum;
count(N, Sum) -> count(N - 1, Sum + N).

stack_words() ->
    {stack_size, Words} = process_info(self(), stack_size),
    Words.
