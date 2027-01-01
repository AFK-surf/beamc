%% Minimal bs_match probe for cutrt.sh / C38: covers BsStartMatch (35), BsGetTail (38),
%% BsEnsureAtLeast (41), BsEqual (44), BsGet (45), and BsSkip (46).
%% A wrong answer ends in a clause that does not match: Raise.
-module(cutbs).
-export([main/0]).
-compile(no_type_opt).

main() ->
    %% Build binary at runtime from a list so we start a real match context.
    B = list_to_binary([16#41, 16#42, 16#00, 16#05, 16#AA, 16#BB, 16#CC, 16#DD]),
    ok = check_match(B),
    error = check_non_bin(not_a_bin),
    erlang:halt(0, []).

check_match(<<"AB", Len:16/big, _Skip:1/binary, Rest/binary>>) when Len =:= 5 ->
    check_rest(Rest);
check_match(_) ->
    error.

check_rest(<<16#BB, Tail/binary>>) ->
    check_tail(Tail);
check_rest(_) ->
    error.

check_tail(<<16#CC, 16#DD>>) ->
    ok;
check_tail(_) ->
    error.

check_non_bin(<<_/binary>>) ->
    ok;
check_non_bin(_) ->
    error.
