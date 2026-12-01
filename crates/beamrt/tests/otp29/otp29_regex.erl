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
    erlang:display({portable, re:run(<<"AAA">>, re:import(Exported))}), ok.
