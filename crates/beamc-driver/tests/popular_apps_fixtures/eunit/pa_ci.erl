%% beamc popular-apps audit (Track 7E): runs upstream eunit tests of real popular-app modules
%% (compiled with -DTEST from their Hex releases: cowlib 2.22.0, cowboy 2.21.0,
%% jsx 3.1.0, ra 3.3.0) through pa_eunit, one module per argv entry.
-module(pa_ci).
-export([main/1]).
main(Ms) -> pa_eunit:run([S || {M, _} = S <- specs(), lists:member(atom_to_list(M), Ms)]).
specs() -> [
{cow_base64url,[rfc7515_test]},
{cow_http1,[parse_headers_error_test_,parse_headers_test_,
            parse_request_line_error_test_,parse_request_line_test_,
            parse_status_line_error_test_,parse_status_line_test_,
            parse_version_test,version_test]},
{cow_http2,[parse_data_flow_length_test,parse_goaway_test,parse_ping_test,
            parse_push_promise_padded_test,parse_settings_test,
            parse_windows_update_test]},
{cow_iolists,[prop_split_test,split_test_]},
{cow_uri,[urldecode_identity_test_,urldecode_test_,urlencode_identity_test_,
          urlencode_test_]},
{jsx_config,[config_test_,config_to_list_test_]},
{jsx_encoder,[custom_error_handler_test_,error_test_,improper_lists_test_]},
{ra_li,[negative_elapsed_test,new_test,rate_test,rate_with_decay_test,
        read_empty_test,read_with_decay_test,reset_test,
        update_accumulates_test,update_first_test,update_with_decay_test]},
{ra_lol,[basic_test,foldl_test,foldr_test,large_uses_tuple_test,
         small_uses_list_test,upgrade_test]},
{ra_server,[agreed_commit_test,data_commit_quorum_size_test,
            index_machine_version0_test,required_quorum_count_test]},
{ra_log_segment,[cache_length_test]},
{cowboy_clock,[pad_int_test_,update_rfc1123_test_]},
{cowboy_http,[clean_value_ws_end_test_]},
{cowboy_req,[uri1_test,uri2_test]},
{cowboy_stream,[hide_cert_test]}
].
