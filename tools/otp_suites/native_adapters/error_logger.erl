%% Standalone closed-world error_logger adapter for beamc executables (never loaded on stock OTP).
%% beamc_ct_inventory omits OTP's kernel error_logger module, which proc_lib crash_report/4
%% and kernel_test_global_sys_monitor invoke (get_format_depth/0, info_msg/2, warning_msg/2).
-module(error_logger).
-export([get_format_depth/0, limit_term/1, warning_map/0,
         info_msg/1, info_msg/2,
         warning_msg/1, warning_msg/2,
         error_msg/1, error_msg/2,
         format/2,
         info_report/1, info_report/2,
         warning_report/1, warning_report/2,
         error_report/1, error_report/2,
         add_report_handler/1, add_report_handler/2,
         delete_report_handler/1, which_report_handlers/0,
         tty/1, logfile/1]).

get_format_depth() ->
    case application:get_env(kernel, error_logger_format_depth) of
        {ok, Depth} when is_integer(Depth), Depth >= 10 -> Depth;
        {ok, Depth} when is_integer(Depth), Depth > 0 -> 10;
        _ -> unlimited
    end.

limit_term(Term) -> Term.

warning_map() ->
    case application:get_env(kernel, error_logger_warnings) of
        {ok, warning} -> warning;
        {ok, info} -> info;
        _ -> error
    end.

info_msg(_Format) -> ok.
info_msg(_Format, _Args) -> ok.

warning_msg(_Format) -> ok.
warning_msg(_Format, _Args) -> ok.

error_msg(_Format) -> ok.
error_msg(_Format, _Args) -> ok.

format(_Format, _Args) -> ok.

info_report(_Report) -> ok.
info_report(_Type, _Report) -> ok.

warning_report(_Report) -> ok.
warning_report(_Type, _Report) -> ok.

error_report(_Report) -> ok.
error_report(_Type, _Report) -> ok.

add_report_handler(_Handler) -> ok.
add_report_handler(_Handler, _Args) -> ok.
delete_report_handler(_Handler) -> ok.
which_report_handlers() -> [].

tty(_Flag) -> ok.
logfile(_Cmd) -> ok.
