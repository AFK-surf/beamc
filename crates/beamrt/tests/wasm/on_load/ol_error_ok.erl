%% error(ok) fails: only the exit reason `ok` keeps the module, and an error's is {ok, Stack}.
-module(ol_error_ok).
-on_load(init/0).
init() -> error(ok).
