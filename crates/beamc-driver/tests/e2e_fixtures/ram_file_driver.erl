-module(ram_file_driver).
-export([main/0]).

main() ->
    Port = open_port({spawn, "ram_file_drv"}, [binary]),
    {name, "ram_file_drv"} = erlang:port_info(Port, name),
    [3,0,0,0,0] = command(Port, <<1,3:32,"abc">>),
    [2,0,0,0,2 | <<"ab">>] = command(Port, <<2,2:32>>),
    [2,0,0,0,1 | <<"a">>] = command(Port, <<17,0:32,1:32>>),
    [3,0,0,0,1] = command(Port, <<18,5:32,$z>>),
    [2,0,0,0,2 | <<99,0>>] = command(Port, <<2,2:32>>),
    [2,0,0,0,0 | <<>>] = command(Port, <<2,0:32>>),
    [3,0,0,0,6] = command(Port, <<37>>),
    [2,0,0,0,6 | <<97,98,99,0,0,122>>] = command(Port, <<30>>),
    [3,0,0,0,5] = command(Port, <<3,-1:32,2:32>>),
    [0] = command(Port, <<14>>),
    [3,0,0,0,5] = command(Port, <<37>>),
    [0] = command(Port, <<9>>),
    [0] = command(Port, <<19>>),
    [0] = command(Port, <<38,0:64,0:64,0:32>>),
    [0] = command(Port, <<39,0:64,0:64>>),
    [1 | "einval"] = command(Port, <<17,-1:32,1:32>>),
    true = port_close(Port),
    undefined = erlang:port_info(Port, name),
    ReadOnly = open_port({spawn_driver, "ram_file_drv"}, []),
    [3,0,0,0,0] = command(ReadOnly, <<1,1:32,"abc">>),
    [2,0,0,0,3,$a,$b,$c] = command(ReadOnly, <<30>>),
    [1 | "ebadf"] = command(ReadOnly, <<4,$z>>),
    [1 | "eacces"] = command(ReadOnly, <<14>>),
    true = port_close(ReadOnly),
    erlang:display(ok).

command(Port, Bytes) ->
    true = erlang:port_command(Port, Bytes),
    receive
        {Port, {data, Reply}} -> Reply
    after 1000 ->
        error({missing_reply, Bytes})
    end.
