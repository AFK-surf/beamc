-module(e2e_family_none).
-export([main/0]).
%% Names no BIF family's module and makes no atoms at run time.
main() -> erlang:display(hello).
