#!/usr/bin/env escript
%%! +S 1:1

main([Source, Output]) ->
    {ok, wasm_emitter, {Mod, Exports, Attrs, Anno, Funs, Labels}} =
        compile:file(Source, [to_asm, binary, deterministic]),
    {ok, Beam} = beam_asm:module(
        {Mod, Exports, Attrs, Anno, [prepare(F) || F <- Funs], Labels}, [], [], [deterministic]),
    ok = file:write_file(Output, Beam).

%% A normal OTP program proves the term is a float before fmove. Keep the
%% fmove and omit its conversion only in this beamc-only error-path fixture.
prepare({function, unbox, 1, Label, Instructions}) ->
    Conversion = {gc_bif, float, {f,0}, 1, [{x,0}], {x,0}},
    true = lists:member(Conversion, Instructions),
    {function, unbox, 1, Label, lists:delete(Conversion, Instructions)};
prepare(Function) ->
    Function.
