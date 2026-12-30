-module(erlang).
-export([apply/2, apply/3]).

apply(_, _) -> erlang:error(should_not_call_apply_stub).
apply(_, _, _) -> erlang:error(should_not_call_apply_stub).
