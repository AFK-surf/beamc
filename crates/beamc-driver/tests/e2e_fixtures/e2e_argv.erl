-module(e2e_argv).
-export([main/1]).

%% Entry with arity 1: the command-line arguments as a list of strings.
main(Args) ->
    erlang:display(Args),
    erlang:display(length(Args)),
    erlang:display_string("hello from display_string\n"),
    erlang:display(erlang:system_info(wordsize)),
    erlang:display(is_integer(erlang:system_info(schedulers))),
    erlang:display(binary:copy(<<"ab">>, 3)),
    erlang:display(try erlang:raise(throw, oops, []) catch throw:X -> {thrown, X} end),
    done.
