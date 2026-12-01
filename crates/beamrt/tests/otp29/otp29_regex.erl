-module(otp29_regex).
-export([main/0]).
-include("otp29_regex_export.hrl").

main() ->
    Pattern = re:import(?OTP_EXPORTED),
    {re_pattern, 2, _, _, Ref} = Pattern,
    erlang:display({reference, erlang:is_reference(Ref), node(Ref) =:= node(),
                    Ref =:= list_to_ref(ref_to_list(Ref)),
                    Ref =:= binary_to_term(term_to_binary(Ref))}),
    {namelist, Names} = re:inspect(Pattern, namelist),
    erlang:display({names, Names =:= [<<"a">>, <<"z">>]}),
    erlang:display({match, re:internal_run(<<"BBaA">>, Pattern, [], false)}),
    Bad = setelement(5, ?OTP_EXPORTED, <<0>>),
    try re:import(Bad)
    catch error:badarg -> erlang:display({crc, badarg})
    end,
    {ok, Exported} = re:compile("a+", [caseless, export]),
    erlang:display({portable, re:run(<<"AAA">>, re:import(Exported))}),
    Anchor = "\\A(\\d+)\\Z",
    erlang:display({final_line_feed, re:run(<<"12\n">>, Anchor)}),
    erlang:display({two_line_feeds, re:run(<<"12\n\n">>, Anchor)}),
    erlang:display({strict_end, re:run(<<"12\n">>, "\\A\\d+\\z")}),
    {ok, CompiledAnchor} = re:compile(Anchor),
    erlang:display({line_feed_in_replace,
                    re:replace(<<"12\n">>, CompiledAnchor, <<"x">>, [{return, binary}])}),
    erlang:display({empty_global, re:run(<<"\n">>, "\\Z", [global])}),
    erlang:display({other_branch, re:run(<<"x\n">>, "x\n|(x)\\Z")}),
    erlang:display({practical_ipv4, re:run("127.0.0.1", "\\A\\d+\\.\\d+\\.\\d+\\.\\d+\\Z",
                                         [{capture, none}])}),
    ok.
