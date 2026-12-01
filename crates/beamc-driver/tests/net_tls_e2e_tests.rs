//! Wire-level loopbacks using the installed OTP 29.1.2 BEAM modules unchanged.
//! Run with BEAMC_OTP29 set to the OTP installation directory (with bin/ and lib/).

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const FIXTURE: &str = r#"
-module(net_loopback).
-export([aot_inet/0, run_socket/0, run_inet/0, aot_bench/0, run_bench/0]).

run_socket() ->
    socket_tcp(),
    socket_udp(),
    erlang:display(ok).

aot_inet() ->
    %% The stock application_controller reads this named table for defaults.
    %% A standalone executable has no Erlang VM boot script.
    ac_tab = ets:new(ac_tab, [named_table, public, set]),
    run_inet().

run_inet() ->
    tcp(),
    udp(),
    concurrent(),
    erlang:display(ok).

tcp() ->
    Opts = [inet,binary,{active,false},{packet,4},{exit_on_close,false}],
    {ok,L} = gen_tcp:listen(0, Opts),
    {ok,{{0,0,0,0},Port}} = inet:sockname(L),
    {error,timeout} = gen_tcp:accept(L, 0),
    {ok,C} = gen_tcp:connect({127,0,0,1}, Port, Opts, 5000),
    {ok,S} = gen_tcp:accept(L, 5000),
    {error,timeout} = gen_tcp:recv(S, 0, 1),
    ok = gen_tcp:send(C, <<"passive">>),
    {ok,<<"passive">>} = gen_tcp:recv(S, 0, 5000),
    ok = inet:setopts(S, [{active,once}]),
    ok = gen_tcp:send(C, <<"once">>),
    receive {tcp,S,<<"once">>} -> ok after 5000 -> error(active_once_timeout) end,
    {ok,[{active,false}]} = inet:getopts(S, [active]),
    ok = inet:setopts(S, [{active,2}]),
    ok = gen_tcp:send(C, <<"one">>),
    ok = gen_tcp:send(C, <<"two">>),
    receive {tcp,S,<<"one">>} -> ok after 5000 -> error(active_n_timeout) end,
    receive {tcp,S,<<"two">>} -> ok after 5000 -> error(active_n_timeout) end,
    receive {tcp_passive,S} -> ok after 5000 -> error(active_n_passive_timeout) end,
    ok = inet:setopts(C, [{packet,raw}]),
    ok = inet:setopts(S, [{packet,http_bin},{active,true}]),
    ok = gen_tcp:send(C, <<"GET /ping HTTP/1.1\r\nHost: local\r\n\r\n">>),
    receive {http,S,{http_request,'GET',{abs_path,<<"/ping">>},{1,1}}} -> ok
    after 5000 -> error(http_request_timeout) end,
    receive {http,S,{http_header,_,'Host',_,<<"local">>}} -> ok
    after 5000 -> error(http_header_timeout) end,
    receive {http,S,http_eoh} -> ok after 5000 -> error(http_eoh_timeout) end,
    ok = inet:setopts(S, [{packet,line}]),
    Parent = self(),
    Owner = spawn_link(fun() ->
        receive {tcp,S,<<"line\n">>} -> ok after 5000 -> error(line_timeout) end,
        ok = gen_tcp:controlling_process(S, Parent),
        Parent ! returned
    end),
    ok = gen_tcp:controlling_process(S, Owner),
    ok = gen_tcp:send(C, <<"li">>),
    ok = gen_tcp:send(C, <<"ne\n">>),
    receive returned -> ok after 5000 -> error(transfer_timeout) end,
    ok = inet:setopts(S, [{active,false},{packet,raw}]),
    ok = gen_tcp:shutdown(C, write),
    {error,closed} = gen_tcp:recv(S, 0, 5000),
    ok = gen_tcp:send(S, <<"ack">>),
    {ok,<<"ack">>} = gen_tcp:recv(C, 3, 5000),
    ok = gen_tcp:close(S),
    ok = gen_tcp:close(C),
    ok = gen_tcp:close(L).

udp() ->
    {ok,U} = gen_udp:open(0, [inet,binary,{active,false}]),
    {ok,Port} = inet:port(U),
    {ok,V} = gen_udp:open(0, [inet,binary,{active,false}]),
    {ok,Client} = inet:port(V),
    ok = gen_udp:send(V, {127,0,0,1}, Port, <<"udp">>),
    {ok,{{127,0,0,1},Client,<<"udp">>}} = gen_udp:recv(U, 0, 5000),
    ok = inet:setopts(U, [{active,once}]),
    ok = gen_udp:send(V, {127,0,0,1}, Port, <<"active">>),
    receive {udp,U,{127,0,0,1},Client,<<"active">>} -> ok
    after 5000 -> error(active_udp_timeout) end,
    ok = gen_udp:close(U),
    ok = gen_udp:close(V).

concurrent() ->
    Opts = [inet,binary,{active,false},{packet,4}],
    {ok,L} = gen_tcp:listen(0, [{backlog,128}|Opts]),
    {ok,Port} = inet:port(L),
    Parent = self(),
    Clients = [spawn_link(fun() ->
        {ok,C} = gen_tcp:connect({127,0,0,1}, Port, Opts, 5000),
        ok = gen_tcp:send(C, <<I:32>>),
        {ok,<<I:32>>} = gen_tcp:recv(C, 0, 5000),
        ok = gen_tcp:close(C),
        Parent ! {echoed,I}
    end) || I <- lists:seq(1,100)],
    [begin
        {ok,S} = gen_tcp:accept(L, 5000),
        {ok,Data} = gen_tcp:recv(S, 0, 5000),
        ok = gen_tcp:send(S, Data),
        ok = gen_tcp:close(S)
    end || _ <- Clients],
    [receive {echoed,I} -> ok after 5000 -> error(concurrency_timeout) end
     || I <- lists:seq(1,100)],
    ok = gen_tcp:close(L).

socket_tcp() ->
    {ok,[_|_]} = prim_net:getaddrinfo("127.0.0.1", undefined),
    {ok,L} = socket:open(inet, stream, tcp),
    ok = socket:setopt(L, socket, reuseaddr, true),
    {ok,true} = socket:getopt(L, socket, reuseaddr),
    {ok,Fd} = socket:getopt(L, otp, fd),
    {ok,Alias} = socket:open(Fd, #{dup => false}),
    ok = socket:close(Alias),
    ok = socket:bind(L, #{family => inet, addr => loopback}),
    {ok,Addr} = socket:sockname(L),
    ok = socket:listen(L),
    {ok,C} = socket:open(inet, stream, tcp),
    ok = socket:connect(C, Addr, 5000),
    {ok,S} = socket:accept(L, 5000),
    {select,Cancelled} = socket:recv(S, 3, nowait),
    ok = socket:cancel(S, Cancelled),
    {select,{select_info,recv,Handle}} = socket:recv(S, 3, nowait),
    ok = socket:send(C, <<"tcp">>),
    receive {'$socket',S,select,Handle} -> ok after 5000 -> error(select_timeout) end,
    {ok,<<"tcp">>} = socket:recv(S, 3, 5000),
    ok = socket:close(S),
    ok = socket:close(C),
    ok = socket:close(L).

socket_udp() ->
    {ok,U} = socket:open(inet, dgram, udp),
    {ok,V} = socket:open(inet, dgram, udp),
    ok = socket:bind(U, loopback),
    {ok,Addr} = socket:sockname(U),
    {select,{select_info,recvfrom,Handle}} = socket:recvfrom(U, 0, nowait),
    ok = socket:sendto(V, <<"datagram">>, Addr),
    receive {'$socket',U,select,Handle} -> ok after 5000 -> error(udp_select_timeout) end,
    {ok,{#{family := inet,addr := {127,0,0,1}},<<"datagram">>}} =
        socket:recvfrom(U, 0, 5000),
    ok = socket:close(V),
    ok = socket:close(U).

aot_bench() ->
    ac_tab = ets:new(ac_tab, [named_table, public, set]),
    run_bench().

run_bench() ->
    Requests = 12000,
    Chunks = 256,
    Chunk = binary:copy(<<42>>, 65536),
    Request = binary:copy(<<9>>, 64),
    Options = [inet,binary,{active,false},{packet,4},{nodelay,true}],
    {ok,L} = gen_tcp:listen(0, Options),
    {ok,Port} = inet:port(L),
    Parent = self(),
    spawn_link(fun() ->
        {ok,S} = gen_tcp:accept(L, 5000),
        echo(S, Requests + Chunks),
        ok = gen_tcp:close(S)
    end),
    {ok,C} = gen_tcp:connect({127,0,0,1}, Port, Options, 5000),
    Sampler = spawn_opt(fun() -> sample(Parent, []) end, [link,{priority,high}]),
    Beg = erlang:monotonic_time(microsecond),
    exchange(C, Request, Requests),
    Mid = erlang:monotonic_time(microsecond),
    exchange(C, Chunk, Chunks),
    End = erlang:monotonic_time(microsecond),
    Sampler ! stop,
    receive {samples,Samples} ->
        Sorted = lists:sort(Samples),
        Len = length(Sorted),
        erlang:display({high_priority_timer_us,Len,
                        lists:nth(max(1, Len div 2), Sorted),
                        lists:nth(max(1, Len * 99 div 100), Sorted),
                        lists:last(Sorted)})
    after 5000 -> error(timer_sample_timeout)
    end,
    erlang:display({requests,Requests,Mid-Beg}),
    erlang:display({echo_bytes,Chunks*byte_size(Chunk)*2,End-Mid}),
    ok = gen_tcp:close(C),
    ok = gen_tcp:close(L).

echo(_, 0) -> ok;
echo(S, N) ->
    {ok,Data} = gen_tcp:recv(S, 0, 5000),
    ok = gen_tcp:send(S, Data),
    echo(S, N-1).

exchange(_, _, 0) -> ok;
exchange(S, Data, N) ->
    ok = gen_tcp:send(S, Data),
    {ok,Data} = gen_tcp:recv(S, 0, 5000),
    exchange(S, Data, N-1).

sample(Parent, Samples) ->
    Start = erlang:monotonic_time(microsecond),
    receive stop -> Parent ! {samples,Samples} after 1 ->
        Delay = erlang:monotonic_time(microsecond) - Start,
        sample(Parent, [max(0,Delay-1000)|Samples])
    end.
"#;

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("beamc-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run(cmd: &mut Command) -> Output {
    let shown = format!("{cmd:?}");
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(90);
    loop {
        if child.try_wait().unwrap().is_some() {
            let out = child.wait_with_output().unwrap();
            assert!(
                out.status.success(),
                "{shown}\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            return out;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let out = child.wait_with_output().unwrap();
            panic!(
                "{shown} timed out\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        thread::sleep(Duration::from_millis(10));
    }
}

fn module(root: &Path, app: &str, name: &str) -> PathBuf {
    std::fs::read_dir(root.join("lib"))
        .unwrap()
        .filter_map(|entry| {
            let entry = entry.ok()?;
            let file = entry.file_name();
            if !file.to_str()?.starts_with(&format!("{app}-")) {
                return None;
            }
            let beam = entry.path().join("ebin").join(format!("{name}.beam"));
            beam.is_file().then_some(beam)
        })
        .next()
        .unwrap_or_else(|| panic!("OTP module {app}:{name} missing under {}", root.display()))
}

fn runtime_archive() -> PathBuf {
    if let Some(path) = std::env::var_os("BEAMRT_LIB") {
        return path.into();
    }
    let exe = std::env::current_exe().unwrap();
    let target = exe
        .ancestors()
        .find(|p| {
            matches!(
                p.file_name().and_then(|n| n.to_str()),
                Some("debug" | "release")
            )
        })
        .expect("Rust target directory");
    let mut dirs = vec![target.to_path_buf(), target.join("deps")];
    if let Ok(entries) = std::fs::read_dir(target.join("build").join("beamrt")) {
        dirs.extend(entries.flatten().map(|entry| entry.path().join("out")));
    }
    dirs.into_iter()
        .filter_map(|dir| std::fs::read_dir(dir).ok())
        .flatten()
        .filter_map(|entry| {
            let entry = entry.ok()?;
            let name = entry.file_name();
            let name = name.to_str()?;
            (name.starts_with("libbeamrt") && name.ends_with(".a")).then(|| entry.path())
        })
        .max_by_key(|file| file.metadata().and_then(|m| m.modified()).ok())
        .expect("libbeamrt.a missing (or set BEAMRT_LIB)")
}

fn run_pair(test: &str, aot_entry: &str, otp_entry: &str) -> (Output, Output) {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let dir = Scratch::new(test);
    let erl = dir.0.join("net_loopback.erl");
    std::fs::write(&erl, FIXTURE).unwrap();
    run(Command::new(otp.join("bin/erlc"))
        .env("ERL_FLAGS", "+S 2")
        .arg("-o")
        .arg(&dir.0)
        .arg(erl));

    let otp_result = run(Command::new(otp.join("bin/erl"))
        .args(["+S", "2", "-noshell", "-pa"])
        .arg(&dir.0)
        .args(["-s", "net_loopback", otp_entry, "-s", "erlang", "halt"])
        .env("ERL_CRASH_DUMP", "/dev/null"));
    let exe = dir.0.join("net_loopback");
    let mut cc = Command::new(env!("CARGO_BIN_EXE_beamc"));
    cc.args(["--emit", "exe", "--entry"])
        .arg(format!("net_loopback:{aot_entry}"))
        .arg("--runtime")
        .arg(runtime_archive())
        .arg("-o")
        .arg(&exe)
        .arg(dir.0.join("net_loopback.beam"));
    for (app, modules) in [
        (
            "erts",
            &["prim_net", "prim_socket", "prim_inet", "socket_registry"][..],
        ),
        (
            "kernel",
            &[
                "application",
                "application_controller",
                "gen_tcp",
                "gen_udp",
                "inet",
                "inet_tcp",
                "inet_udp",
                "inet_db",
                "socket",
                "os",
            ],
        ),
        ("stdlib", &["lists", "maps"]),
    ] {
        cc.args(modules.iter().map(|name| module(&otp, app, name)));
    }
    run(&mut cc);
    let native = run(Command::new(exe).env("BEAMRT_SCHEDULERS", "2"));
    (otp_result, native)
}

fn verify_loopback(test: &str, aot_entry: &str, otp_entry: &str) {
    let (otp, native) = run_pair(test, aot_entry, otp_entry);
    assert_eq!(otp.stdout.trim_ascii_end(), b"ok");
    assert_eq!(native.stdout.trim_ascii_end(), b"ok");
}

#[test]
#[ignore = "requires an installed OTP 29.1.2 (BEAMC_OTP29)"]
fn otp29_inet_loopback() {
    verify_loopback("inet-loopback", "aot_inet", "run_inet");
}

#[test]
#[ignore = "requires an installed OTP 29.1.2 (BEAMC_OTP29)"]
fn otp29_socket_loopback() {
    verify_loopback("socket-loopback", "run_socket", "run_socket");
}

#[test]
#[ignore = "manual performance measurement against OTP 29.1.2"]
fn otp29_network_benchmark() {
    let (otp, native) = run_pair("network-bench", "aot_bench", "run_bench");
    for (engine, out) in [("OTP", otp), ("beamrt", native)] {
        let stdout = String::from_utf8(out.stdout).unwrap();
        for tag in ["{high_priority_timer_us,", "{requests,", "{echo_bytes,"] {
            assert!(
                stdout.lines().any(|line| line.starts_with(tag)),
                "{engine}: {stdout}"
            );
        }
        eprintln!("{engine}\n{stdout}");
    }
}
