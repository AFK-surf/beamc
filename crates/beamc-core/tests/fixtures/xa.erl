-module(xa).
-export([run/1, tail/1]).
run(X) -> {xb:double(X), xb:missing(X), erlang:self()}.
tail(X) -> xb:double(X).
