-module(cv_attr).
-export([a/0, b/1]).
-on_load(init/0).
-nifs([b/1]).
init() -> ok.
a() -> {'\x{e9}t\x{e9}', 1.5, "text"}.
b(_) -> erlang:nif_error(undef).
