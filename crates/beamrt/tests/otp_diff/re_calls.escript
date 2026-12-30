#!/usr/bin/env escript
%% What OTP answers to calls of `re` made at random, as `src/re/tests.rs` reads them:
%% escript re_calls.escript SEED COUNT re_calls.etf (1 3000 for the file here, with OTP 29.1.2).
main([Seed, Count, File]) ->
    rand:seed(exsss, list_to_integer(Seed)),
    Cases = [one() || _ <- lists:seq(1, list_to_integer(Count))],
    %% That empty matches which differ only in what is not told are one is asked for, too.
    Once = length([Case || Case <- Cases, is_told_once(Case)]),
    io:format("~b calls, ~b with fewer matches than with all groups~n", [length(Cases), Once]),
    true = Once > 0,
    ok = file:write_file(File, term_to_binary(Cases, [compressed])).

is_told_once({run, [Subject, Pattern, Options], {match, [[_ | _] | _] = Matches}}) ->
    Lists = [O || O <- Options, is_tuple(O), element(1, O) =:= capture, is_list(element(2, O))],
    case lists:member(global, Options) andalso Lists of
        [_] -> length(Matches) < length(element(2, re:run(Subject, Pattern, one_capture([{capture, all, index} | Options]))));
        _ -> false
    end;
is_told_once(_) -> false.

n(N) -> rand:uniform(N).
pick(L) -> lists:nth(n(length(L)), L).

one() ->
    Function = pick([run, run, run, split, replace]),
    Subject = subject(),
    Unicode = n(5) =:= 1,
    %% One of `run` in eight may have empty matches at one place that differ in their groups.
    Twice = Function =:= run andalso n(8) =:= 1,
    %% `split` and `replace` fail where a match begins before the one before it ends.
    Pattern = case lists:flatten(if Twice -> twice(); true -> pattern(3) end) of
        Own when Function =/= run -> lists:flatten(string:replace(Own, "\\K", "", all));
        Own -> Own
    end,
    Said = case n(12) of 1 -> "(*NOTEMPTY)"; 2 -> "(*NOTEMPTY_ATSTART)"; 3 -> pick(["(*LF)(*CR)", "(*BSR_ANYCRLF)", "(*BSR_UNICODE)"]); _ -> "" end,
    %% Names that `(?J)` lets groups share are told as they are only with `dupnames`, and of two `capture`
    %% options something of the first may stay: OTP 29.1.2 is wrong there, and is not asked.
    Dupnames = [dupnames || Twice orelse string:find(Pattern, "(?J)") =/= nomatch],
    Options = Dupnames ++ [unicode || Unicode] ++ one_capture(
        [O || Twice, O <- [global, {capture, captured(), pick([index, list, binary])}]] ++ options(n(4) - 1, Function)),
    Text = if Unicode -> Subject; true -> [case C of 16#e9 -> 16#e9; 16#2028 -> $b; _ -> C end || C <- Subject] end,
    Given = given(Text, Unicode),
    Args = case Function of
        replace -> [Given, Said ++ Pattern, template(), [{return, pick([list, binary])} | Options]];
        _ -> [Given, Said ++ Pattern, Options]
    end,
    {Function, Args, answer(Function, Args)}.

one_capture(Options) ->
    {Captures, Others} = lists:partition(fun(O) -> is_tuple(O) andalso element(1, O) =:= capture end, Options),
    lists:sublist(Captures, 1) ++ Others.

given(Text, Unicode) ->
    Encode = fun(T) -> if Unicode -> unicode:characters_to_binary(T); true -> list_to_binary(T) end end,
    case n(4) of
        1 -> Text;
        2 -> {A, B} = lists:split(n(length(Text) + 1) - 1, Text), [A, Encode(B)];
        _ -> Encode(Text)
    end.

answer(Function, Args) ->
    try apply(re, Function, Args)
    catch error:badarg -> badarg
    end.

subject() -> [pick([$a, $a, $a, $b, $b, $b, $c, $c, $\n, $\r, $\s, 16#e9, 16#2028]) || _ <- lists:seq(1, n(12) - 1)].

options(0, _) -> [];
options(N, F) ->
    [case n(14) of
        1 -> notempty;
        2 -> notempty_atstart;
        3 -> {offset, n(4) - 1};
        4 -> firstline;
        5 -> {newline, pick([cr, lf, crlf, anycrlf, any, nul])};
        6 -> multiline;
        7 -> dotall;
        8 -> pick([anchored, caseless, ungreedy, extended]);
        9 -> pick([notbol, noteol, dollar_endonly, bsr_anycrlf, bsr_unicode, no_auto_capture]);
        10 -> dupnames;
        _ when F =:= run -> pick([global, global, {capture, capture()}, {capture, capture(), pick([index, list, binary])}]);
        _ when F =:= replace -> global;
        _ -> pick([trim, group, {parts, n(5) - 1}, {parts, infinity}, {return, pick([list, binary])}])
    end | options(N - 1, F)].

capture() ->
    pick([all, all_but_first, first, none, all_names, captured()]).

captured() -> [pick([0, 1, 2, 3, 9, x, "y", <<"x">>, <<"z">>, 'y']) || _ <- lists:seq(1, n(6) - 1)].

twice() ->
    Group = fun(P) -> [pick(["(", "(?<x>", "(?<y>"]), P, ")"] end,
    [Group(pick(["a", ".", "[ab]", pattern(1)])), pick(["", Group("")]), "\\K|", pick(["", Group(""), ["(?=", Group(pattern(0)), ")"]]), pick(["", "|(z)"])].

template() -> lists:flatten([pick(["a", "&", "\\1", "\\2", "\\g1", "\\g{2}", "\\g{0}", "\\\\", "\\&", "x", "\\0", "\\", "9", "\\12"]) || _ <- lists:seq(1, n(5) - 1)]).

pattern(0) -> pick(["a", "b", "c", ".", "[ab]", "[^a]", "\\w", "b?", "^", "$", "\\b", "a*", "", "c+?", "\\G", "\\R", "\\n", "\\K", "\\Z", "\\A", "\\N", "\\s"]);
pattern(D) ->
    P = fun() -> pattern(D - 1) end,
    case n(20) of
        N when N =< 3 -> pattern(0);
        N when N =< 8 -> [P(), P()];
        N when N =< 10 -> ["(", P(), "|", P(), ")"];
        N when N =< 12 -> ["(?<", pick(["x", "y"]), ">", P(), ")"];
        N when N =< 15 -> [pick(["(", "(?:"]), P(), ")", pick(["*", "+", "?", "{2}", "{1,2}", "*?", "+?", "??", "{0,2}?"])];
        16 -> ["(", P(), ")", pick(["\\g{-1}", "(?i)\\g{-1}"])];
        17 -> ["(?J)(?<x>", P(), ")|(?<x>", P(), ")", pick(["", "\\k<x>", "(?(<x>)a|b)"])];
        18 -> ["(?|(", P(), ")|(", P(), "))"];
        _ -> [pick(["(?=", "(?!", "(?>", "(?<=", "(?<!"]), P(), ")"]
    end.
