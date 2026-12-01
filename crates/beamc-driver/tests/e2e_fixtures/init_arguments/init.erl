-module(init).
-export([get_arguments/0, get_argument/1, get_plain_arguments/0, fetch_loaded/0]).

get_arguments() -> erlang:error(should_not_call_init_server).
get_argument(_) -> erlang:error(should_not_call_init_server).
get_plain_arguments() -> erlang:error(should_not_call_init_server).
fetch_loaded() -> erlang:error(should_not_call_init_server).
