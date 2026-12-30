%% One direct call of a builtin the certified build does not admit, and nothing else it refuses: `process_info/2` can read the length
%% of the message queue, which a row of `ADMITTED` must not (`fetch_local`). `cv_admitted.erl` is the same with an admitted builtin.
-module(cv_refused).
-export([f/2]).

f(X, Y) -> erlang:process_info(X, Y).
