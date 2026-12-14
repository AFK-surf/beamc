-module(bif_errors).
-export([main/0]).
-compile([nowarn_deprecated_catch, nowarn_failed]).  % `catch` and a call that fails are the point.

%% Calls through apply/3 that fail in a BIF, or in a function OTP 29 defines in Erlang
%% that beamrt runs as a builtin. Each line prints the call, then its result or the
%% exception's class, reason and top stack frame, then erlang:is_builtin/3 and
%% erlang:function_exported/3 for it. The output must be OTP 29.1.2's, byte for byte
%% (scripts/test-beamc-bif-errors.py).
cases() ->
    [%% Erlang wrappers in OTP 29 that beamrt runs as builtins.
     {binary, bin_to_list, [[<<1,2,3>>], [<<1,2,3>>, {1,1}], [<<1,2,3>>, 1, 1], [foo], [<<1>>, {5,1}], [<<1>>, 5, 1]]},
     {erlang, atom_to_binary, [[abc], ["abc"]]},
     {erlang, binary_to_atom, [[<<"bif_errors_x">>], [foo], [<<255>>]]},
     {erlang, binary_to_existing_atom, [[<<"abc">>], [<<"bif_errors_no_such_atom">>], [foo]]},
     {erlang, binary_to_integer, [[<<"12">>], [<<"x">>], [foo], [<<"ff">>, 16], [<<"1">>, 99]]},
     {erlang, list_to_integer, [["12"], ["x"], [foo], ["ff", 16], ["1", 99]]},
     {erlang, system_monitor, [[], [undefined], [self(), [bogus]]]},
     {lists, reverse, [[[1,2,3]], [foo], [[1|x]]]},
     {lists, sort, [[[3,1,2]], [[1.0,1,1.0,1]], [[1,1.0]], [foo], [[2,1|x]], [[1|x]]]},
     {maps, get, [[a, #{a => 1}, d], [b, #{a => 1}, d], [a, foo, d]]},
     {maps, new, [[]]},
     {maps, size, [[#{a => 1}], [foo]]},
     {maps, to_list, [[#{1 => 2, 3 => 4}], [foo]]},
     %% BIFs in OTP 29 too.
     {erlang, atom_to_list, [[1]]},
     {erlang, element, [[5, {}]]},
     {lists, member, [[a, b]]},
     {lists, keyfind, [[a, x, []]]},
     {binary, part, [[<<>>, 5, 1]]},
     {erlang, list_to_atom, [[1]]},
     {os, getenv, [[1]]},
     {erlang, send, [[bif_errors_no_such_name, m]]},
     {math, sqrt, [[-1]]},
     {erlang, abs, [[a]]},
     {erlang, binary_to_term, [[<<1>>]]},
     {erlang, integer_to_list, [[a]]},
     {erlang, tuple_to_list, [[a]]},
     {lists, reverse, [[a, []]]},
     {erlang, setelement, [[9, {}, x]]},
     %% error/1,2,3 and throw/1 keep the caller's frame.
     {erlang, error, [[boom], [boom, [1]]]},
     {erlang, throw, [[ball]]}].

run(M, F, Args) ->
    try apply(M, F, Args) of
        R -> {ok, R}
    catch C:E:St -> {C, E, top(St)}
    end.

%% A BIF's own frame in full (it carries error_info). Of any other frame only what both
%% implementations give alike: beamrt frames carry no file, a function_clause frame has
%% the arity rather than the arguments, and beamc may inline this module's functions, so
%% a frame of this module is just `caller` (known differences, docs/OTP29_CONFORMANCE.md).
top([{M, F, Args, Location} | _]) ->
    case [I || {error_info, _} = I <- Location] of
        [] when M =:= ?MODULE -> caller;
        [] when is_list(Args) -> {M, F, length(Args), []};
        [] -> {M, F, Args, []};
        Info -> {M, F, Args, Info}
    end.

main() ->
    lists:foreach(fun({M, F, ArgSets}) ->
        lists:foreach(fun({I, Args}) ->
            io:format("~p:~p/~p #~p -> ~0p~n", [M, F, length(Args), I, mask(run(M, F, Args))])
        end, lists:enumerate(ArgSets)),
        lists:foreach(fun(Ar) ->
            io:format("  ~p is_builtin=~p function_exported=~p~n",
                      [Ar, erlang:is_builtin(M, F, Ar), erlang:function_exported(M, F, Ar)])
        end, lists:usort([length(Args) || Args <- ArgSets]))
    end, cases()),
    %% The BIF frame through `catch` and through a re-raise of a caught stack trace.
    {'EXIT', {badarg, Caught}} = (catch apply(erlang, atom_to_list, [1])),
    io:format("catch -> ~0p~n", [top(Caught)]),
    Reraised = try
                   try apply(lists, member, [a, b])
                   catch C:E:St -> erlang:raise(C, E, St)
                   end
               catch C2:E2:St2 -> {C2, E2, top(St2)}
               end,
    io:format("reraise -> ~0p~n", [Reraised]),
    erlang:halt(0).

%% Pids differ between runs.
mask(T) when is_pid(T) -> pid;
mask(T) when is_tuple(T) -> list_to_tuple(mask(tuple_to_list(T)));
mask([H | T]) -> [mask(H) | mask(T)];
mask(T) -> T.
