%% exit(ok) is a successful on-load function in OTP: the process's exit reason is `ok`.
-module(ol_exit_ok).
-on_load(init/0).
init() -> exit(ok).
