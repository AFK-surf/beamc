-module(code).
-export([priv_dir/1, purge/1, fixture_export/0]).

priv_dir(_) -> erlang:error(should_not_call_code_server).
purge(_) -> erlang:error(should_not_call_code_server).
fixture_export() -> linked.
