%% RAISE-ORACLE probe (STACKTRACE-NIL (4), proofs/BeamcProofs/Spec/StacktraceContract.lean).
%%
%% Which third arguments make OTP's erlang:raise/3 raise, and which make it return badarg.
%% Every `wf` case is a WfStacktrace and must raise; the `other` cases record what OTP does
%% outside WfStacktrace (the contract states nothing there). Run with OTP 29.1.2:
%%   erlc raise3_shapes.erl && erl -noshell -s raise3_shapes main -s init stop
%% Prints one line per case and `ok` last; exits with status 1 on any mismatch.
-module(raise3_shapes).
-export([main/0]).

cases() ->
    F = fun() -> ok end,
    Big = 1 bsl 70,
    Long = [{m, f, 0, []} || _ <- lists:seq(1, 100)],
    [%% WfStacktrace: must raise.
     {wf, nil, [], raises},
     {wf, arity, [{m, f, 0, []}], raises},
     {wf, args, [{m, f, [a], []}], raises},
     {wf, line_loc, [{m, f, 1, [{line, 42}]}], raises},
     {wf, file_line_loc, [{m, f, 1, [{file, "m.erl"}, {line, 42}]}], raises},
     {wf, beamrt_shape, [{lists, map, 2, [{line, 1}]}, {m, f, 255, [{line, 0}]}], raises},
     {wf, max_arity_u16, [{m, f, 65535, [{line, 4294967295}]}], raises},
     {wf, any_loc_entries, [{m, f, 0, [x, {y}, "z"]}], raises},
     {wf, long, Long, raises},
     {wf, bignum_arity, [{m, f, Big, []}], raises},
     %% Outside WfStacktrace: recorded, not part of the contract.
     {other, three_tuple, [{m, f, 0}], raises},
     {other, negative_arity, [{m, f, -1, []}], raises},
     {other, atom_arity, [{m, f, x, []}], raises},
     {other, improper_args, [{m, f, [a | b], []}], raises},
     {other, improper_loc, [{m, f, 0, [a | b]}], raises},
     {other, fun_frame, [{F, [], []}], raises},
     {other, fun_frame3, [{F, []}], raises},
     {other, atom_loc, [{m, f, 0, x}], badarg},
     {other, string_module, [{"m", f, 0, []}], badarg},
     {other, int_function, [{m, 1, 0, []}], badarg},
     {other, improper_outer, [{m, f, 0, []} | x], badarg},
     {other, not_list, x, badarg},
     {other, not_tuple, [x], badarg},
     {other, five_tuple, [{m, f, 0, [], x}], badarg},
     {other, two_tuple, [{m, f}], badarg},
     %% A first argument that is not error / exit / throw (RAISE3-BADARG-RETURN).
     {other, bad_class, {class, oops, []}, badarg}].

outcome({class, Class, Trace}) ->
    try erlang:raise(Class, probe, Trace) of
        badarg -> badarg;
        Other -> {returned, Other}
    catch
        _:probe -> raises
    end;
outcome(Trace) ->
    try erlang:raise(error, probe, Trace) of
        badarg -> badarg;
        Other -> {returned, Other}
    catch
        error:probe -> raises
    end.

main() ->
    Bad = lists:filter(
            fun({Kind, Name, Trace, Expect}) ->
                    Got = outcome(Trace),
                    io:format("~p ~p ~p~n", [Kind, Name, Got]),
                    Got =/= Expect
            end, cases()),
    case Bad of
        [] -> io:format("ok~n");
        _ -> io:format("MISMATCH ~p~n", [[N || {_, N, _, _} <- Bad]]), erlang:halt(1)
    end.
