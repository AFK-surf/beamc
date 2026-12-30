-module(scope_runtime_text).
-export([main/0]).

main() ->
    {ok, Tokens, _} = erl_scan:string(io:get_line("")),
    {ok, Expressions} = erl_parse:parse_exprs(Tokens),
    {value, {42, if_ok, timeout, 42}, _} =
        erl_eval:exprs(Expressions, erl_eval:new_bindings()),

    Options = [{line_length, 10}],
    {<<"#{alpha =>\n      1,\n  beta =>\n      2,\n  gamma =>\n      3}">>, 39, 8} =
        io_lib_pretty:print_bin(#{alpha => 1, beta => 2, gamma => 3}, Options),
    {<<"<<1,2,3,4,\n  5,6,7,8>>">>, 20, 11} =
        io_lib_pretty:print_bin(<<1, 2, 3, 4, 5, 6, 7, 8>>, Options),
    Fields = fun(person, 2) -> [name, age]; (_, _) -> no end,
    {<<"#person{\n name =\n  alice,\n age =\n  31}">>, 34, 5} =
        io_lib_pretty:print_bin({person, alice, 31}, [{record_print_fun, Fields} | Options]),
    erlang:display(scope_runtime_text_ok).
