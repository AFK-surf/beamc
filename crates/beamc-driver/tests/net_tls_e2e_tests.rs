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
    acceptor_exit(1),
    acceptor_exit(2),
    control_options(),
    case os:type() of
        {unix,linux} ->
            passive_write_reset(false, infinity),
            passive_write_reset(false, 5000),
            passive_write_reset(true, infinity),
            passive_write_reset(true, 5000);
        _ -> ok
    end,
    erlang:display(ok).

control_options() ->
    Opts = [{inet_backend,inet},inet,binary,{active,false}],
    {ok,L} = gen_tcp:listen(0, Opts),
    {ok,Port} = inet:port(L),
    {ok,C} = gen_tcp:connect({127,0,0,1}, Port, Opts, 5000),
    {ok,S} = gen_tcp:accept(L, 5000),
    ok = inet:setopts(S, [{recbuf,16384},{sndbuf,24576}]),
    case os:type() of
        {unix,linux} ->
            {ok,[{recbuf,32768},{sndbuf,49152},{buffer,16384}]} =
                inet:getopts(S, [recbuf,sndbuf,buffer]),
            {error,einval} = inet:setopts(S, [{tclass,16}]);
        _ -> ok
    end,
    {ok,[{active,false},{read_ahead,true}]} =
        inet:getopts(S, [read_packets,active,read_ahead]),
    {ok,U} = gen_udp:open(0, Opts),
    ok = inet:setopts(U, [{nodelay,true}]),
    {ok,[{active,false}]} =
        inet:getopts(U, [active,nodelay,high_watermark,low_watermark,
                         send_timeout,send_timeout_close,delay_send,show_econnreset,read_ahead]),
    ok = gen_udp:close(U),
    ok = inet:setopts(S, [{packet,4}]),
    {error,einval} = gen_tcp:recv(S, 1, 0),
    ok = inet:setopts(S, [{packet,raw}]),
    {error,enomem} = gen_tcp:recv(S, 16#4000001, 0),
    {ok,Ref} = prim_inet:async_recv(S, 1, -1),
    {error,ealready} = gen_tcp:recv(S, 1, 0),
    ok = gen_tcp:send(C, <<1,2>>),
    receive {inet_async,S,Ref,{ok,<<1>>}} -> ok
    after 5000 -> error(pending_recv_timeout)
    end,
    {ok,<<2>>} = gen_tcp:recv(S, 1, 5000),
    {error,timeout} = gen_tcp:recv(S, 1, 0),
    ok = gen_tcp:close(S),
    ok = gen_tcp:close(C),
    ok = gen_tcp:close(L).

acceptor_exit(Count) ->
    Opts = [{inet_backend,inet},inet,binary,{active,false}],
    {ok,L} = gen_tcp:listen(0, Opts),
    {ok,Port} = inet:port(L),
    Dead = [begin
        {Pid,Ref} = spawn_monitor(fun() -> gen_tcp:accept(L) end),
        wait_for_accept(Pid, 500),
        {Pid,Ref}
    end || _ <- lists:seq(1,Count)],
    [begin
        exit(Pid, kill),
        receive {'DOWN',Ref,process,Pid,killed} -> ok
        after 5000 -> error(acceptor_exit_timeout)
        end
    end || {Pid,Ref} <- Dead],
    [begin
        Pid = spawn_link(fun() ->
            {ok,S} = gen_tcp:accept(L, 5000),
            ok = gen_tcp:send(S, <<I>>),
            ok = gen_tcp:close(S)
        end),
        wait_for_accept(Pid, 500)
    end || I <- [1,2]],
    [begin
        {ok,C} = gen_tcp:connect({127,0,0,1}, Port, Opts, 5000),
        {ok,<<I>>} = gen_tcp:recv(C, 1, 5000),
        ok = gen_tcp:close(C)
    end || I <- [1,2]],
    ok = gen_tcp:close(L).

wait_for_accept(_, 0) ->
    error(accept_not_waiting);
wait_for_accept(Pid, Attempts) ->
    case process_info(Pid, status) of
        {status,waiting} -> ok;
        _ -> receive after 10 -> wait_for_accept(Pid, Attempts - 1) end
    end.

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
    ok = gen_tcp:close(L),
    passive_peer_eof(true),
    passive_peer_eof(false).

passive_peer_eof(ExitOnClose) ->
    Opts = [{inet_backend,inet},inet,binary,{active,false},{exit_on_close,ExitOnClose}],
    {ok,L} = gen_tcp:listen(0, Opts),
    {ok,Port} = inet:port(L),
    {ok,C} = gen_tcp:connect({127,0,0,1}, Port, Opts, 5000),
    {ok,S} = gen_tcp:accept(L, 5000),
    ok = gen_tcp:send(C, <<1>>),
    ok = gen_tcp:shutdown(C, write),
    {ok,<<1>>} = gen_tcp:recv(S, 1, 5000),
    {error,closed} = gen_tcp:recv(S, 1, 5000),
    true = erlang:port_info(S) =/= undefined,
    case ExitOnClose of
        true ->
            {error,enotconn} = inet:peername(S),
            {error,enotconn} = prim_inet:unrecv(S, <<7>>),
            {error,closed} = gen_tcp:send(S, <<2>>),
            {error,enotconn} = gen_tcp:send(S, <<3>>),
            {error,enotconn} = gen_tcp:recv(S, 1, 0),
            {error,closed} = gen_tcp:recv(C, 1, 5000);
        false ->
            {ok,_} = inet:peername(S),
            ok = gen_tcp:send(S, <<2>>),
            {ok,<<2>>} = gen_tcp:recv(C, 1, 5000),
            {error,closed} = gen_tcp:recv(S, 1, 0)
    end,
    ok = inet:setopts(S, [{active,once}]),
    receive {tcp_closed,S} -> ok
    after 5000 -> error(missing_tcp_closed)
    end,
    ok = gen_tcp:close(S),
    ok = gen_tcp:close(C),
    ok = gen_tcp:close(L).

passive_write_reset(ShowReset, SendTimeout) ->
    Opts = [{inet_backend,inet},inet,binary,{active,false}],
    {ok,L} = gen_tcp:listen(0, Opts),
    {ok,Port} = inet:port(L),
    {ok,C} = gen_tcp:connect({127,0,0,1}, Port, Opts, 5000),
    {ok,S} = gen_tcp:accept(L, 5000),
    ok = inet:setopts(S, [{show_econnreset,ShowReset},{send_timeout,SendTimeout}]),
    ok = inet:setopts(C, [{linger,{true,0}}]),
    ok = gen_tcp:close(C),
    case ShowReset of
        false ->
            {error,closed} = send_until_reset(S, 500),
            {error,enotconn} = gen_tcp:send(S, <<1>>),
            {error,closed} = gen_tcp:recv(S, 0, 0),
            {error,enotconn} = gen_tcp:recv(S, 0, 0);
        true ->
            {error,econnreset} = send_until_reset(S, 500),
            {error,enotconn} = gen_tcp:send(S, <<1>>),
            ok = inet:setopts(S, [{active,once}]),
            receive
                {tcp_error,S,econnreset} -> ok;
                {tcp_closed,S} -> error(close_before_reset)
            after 5000 -> error(missing_tcp_error)
            end,
            receive {tcp_closed,S} -> ok after 5000 -> error(missing_tcp_closed) end
    end,
    ok = gen_tcp:close(S),
    ok = gen_tcp:close(L).

send_until_reset(_, 0) ->
    error(missing_write_reset);
send_until_reset(S, Attempts) ->
    case gen_tcp:send(S, <<1>>) of
        ok -> receive after 1 -> send_until_reset(S, Attempts - 1) end;
        Error -> Error
    end.

udp() ->
    {ok,U} = gen_udp:open(0, [inet,binary,{active,false}]),
    {ok, Hostname} = net:gethostname(),
    true = is_list(Hostname),
    {ok, Hostname} = inet:gethostname(U),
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

fn shared_cache_dir() -> Option<PathBuf> {
    if let Some(dir) = std::env::var_os("BEAMC_TEST_CACHE_DIR") {
        if !dir.is_empty() {
            let path = PathBuf::from(dir);
            std::fs::create_dir_all(&path).unwrap();
            return Some(path);
        }
    }
    option_env!("CARGO_TARGET_TMPDIR").map(|dir| {
        let path = PathBuf::from(dir).join("beamc-net-tls-cas");
        std::fs::create_dir_all(&path).unwrap();
        path
    })
}

fn add_cache_dir(cmd: &mut Command) {
    if let Some(dir) = shared_cache_dir() {
        cmd.arg("--cache-dir").arg(dir);
    }
}

fn hash_file_identity(hash: &mut u128, path: &Path) {
    let bytes = path.to_string_lossy();
    for b in bytes.as_bytes() {
        *hash ^= u128::from(*b);
        *hash = hash.wrapping_mul(0x0000000001000000000000000000013b);
    }
    let meta = std::fs::metadata(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    for v in [
        meta.len(),
        meta.modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_nanos() as u64),
    ] {
        for b in v.to_le_bytes() {
            *hash ^= u128::from(b);
            *hash = hash.wrapping_mul(0x0000000001000000000000000000013b);
        }
    }
}

fn compile_start_clean_boot(boot_file: &Path, runtime: &Path, beams: &[PathBuf], out: &Path) {
    let mut compiler = Command::new(env!("CARGO_BIN_EXE_beamc"));
    compiler
        .args(["--emit", "exe", "--entry", "init:boot/1", "--tree-shake", "--keep-boot"])
        .arg(boot_file)
        .arg("--runtime")
        .arg(runtime)
        .arg("-o")
        .arg(out)
        .args(beams);
    add_cache_dir(&mut compiler);
    run(&mut compiler);
}

fn start_clean_boot_exe(otp: &Path, dest: &Path) -> PathBuf {
    let boot_file = otp.join("releases/29/start_clean.boot");
    assert!(boot_file.is_file(), "missing {}", boot_file.display());
    let runtime = runtime_archive();
    let mut beams = Vec::new();
    for app in ["erts", "kernel", "stdlib"] {
        let mut modules: Vec<_> = std::fs::read_dir(app_ebin(otp, app))
            .unwrap()
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "beam"))
            .collect();
        modules.sort_unstable();
        beams.extend(modules);
    }

    #[cfg(unix)]
    if let Some(cache_root) = shared_cache_dir() {
        use std::os::unix::io::AsRawFd;
        extern "C" {
            fn flock(fd: i32, operation: i32) -> i32;
        }
        const LOCK_EX: i32 = 2;
        const EINTR: i32 = 4;

        let shared_dir = cache_root.join("shared-exes");
        std::fs::create_dir_all(&shared_dir).unwrap();
        let mut key: u128 = 0x6c62272e07bb014262b821756295c58d;
        hash_file_identity(&mut key, Path::new(env!("CARGO_BIN_EXE_beamc")));
        hash_file_identity(&mut key, &runtime);
        hash_file_identity(&mut key, &boot_file);
        for beam in &beams {
            hash_file_identity(&mut key, beam);
        }
        let cached = shared_dir.join(format!("start-clean-{key:032x}"));
        let lock_path = shared_dir.join(format!("start-clean-{key:032x}.lock"));
        let lock_file = std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(&lock_path)
            .unwrap();
        loop {
            let rc = unsafe { flock(lock_file.as_raw_fd(), LOCK_EX) };
            if rc == 0 {
                break;
            }
            if std::io::Error::last_os_error().raw_os_error() != Some(EINTR) {
                panic!("flock {} failed: {}", lock_path.display(), std::io::Error::last_os_error());
            }
        }
        if !cached.is_file() {
            let tmp = shared_dir.join(format!("start-clean-{key:032x}.tmp.{}", std::process::id()));
            compile_start_clean_boot(&boot_file, &runtime, &beams, &tmp);
            std::fs::rename(&tmp, &cached).unwrap();
        }
        std::fs::copy(&cached, dest).unwrap();
        return dest.to_path_buf();
    }

    compile_start_clean_boot(&boot_file, &runtime, &beams, dest);
    dest.to_path_buf()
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

fn app_ebin(root: &Path, app: &str) -> PathBuf {
    let prefix = format!("{app}-");
    std::fs::read_dir(root.join("lib"))
        .unwrap()
        .filter_map(Result::ok)
        .filter(|entry| entry.file_name().to_string_lossy().starts_with(&prefix))
        .map(|entry| entry.path().join("ebin"))
        .find(|path| path.join(format!("{app}.app")).is_file() || app == "erts")
        .unwrap_or_else(|| panic!("OTP application {app} missing under {}", root.display()))
}

fn module(root: &Path, app: &str, name: &str) -> PathBuf {
    let beam = app_ebin(root, app).join(format!("{name}.beam"));
    assert!(beam.is_file(), "OTP module missing at {}", beam.display());
    beam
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
    if let Ok(entries) = std::fs::read_dir(target.join("build").join("beamrt-static")) {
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
                "net",
                "socket",
                "os",
            ],
        ),
        ("stdlib", &["lists", "maps"]),
    ] {
        cc.args(modules.iter().map(|name| module(&otp, app, name)));
    }
    add_cache_dir(&mut cc);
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

const NATIVE_FIXTURE: &str = r#"
-module(otp_native_probe).
-export([run/0, check_registry/0]).
-on_load(bootstrap/0).

bootstrap() ->
    case whereis(application_controller) of
        undefined ->
            {ok,_} = application_controller:start(kernel_spec()),
            ok = application:load(crypto_spec());
        _ -> ok
    end.

run() ->
    {module,crypto} = code:ensure_loaded(crypto),
    {module,asn1rt_nif} = code:ensure_loaded(asn1rt_nif),
    Digest = crypto:hash(sha256, <<"abc">>),
    <<16#ba,16#78,16#16,16#bf,16#8f,16#01,16#cf,16#ea,
      16#41,16#41,16#40,16#de,16#5d,16#ae,16#22,16#23,
      16#b0,16#03,16#61,16#a3,16#96,16#17,16#7a,16#9c,
      16#b4,16#10,16#ff,16#61,16#f2,16#00,16#15,16#ad>> = Digest,
    {{2,<<42>>},<<0,0>>} = asn1rt_nif:decode_ber_tlv(<<2,1,42,0,0>>),
    erlang:display({Digest,ok}).

check_registry() ->
    true = lists:member(?MODULE, erlang:loaded()),
    true = lists:member(erlang, erlang:pre_loaded()),
    {file,preloaded} = code:is_loaded(erlang),
    {file,_} = code:is_loaded(?MODULE),
    {error,nofile} = code:ensure_loaded(no_such_fixture_module),
    false = code:is_loaded(no_such_fixture_module),
    {error,bad_name} = code:priv_dir(no_such_fixture_application),
    false = code:coverage_support(),
    none = code:get_coverage_mode(),
    none = code:get_coverage_mode(?MODULE),
    none = code:get_debug_info(?MODULE),
    run().
"#;

fn app_spec(root: &Path, app: &str) -> String {
    let spec = app_ebin(root, app).join(format!("{app}.app"));
    let spec = std::fs::read_to_string(spec).unwrap();
    spec.trim_end().strip_suffix('.').unwrap().to_owned()
}

#[test]
#[ignore = "requires an installed OTP 29.1.2 with crypto and ASN.1 (BEAMC_OTP29)"]
fn otp29_stock_nif_on_load() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let dir = Scratch::new("otp-native-on-load");
    let source = dir.0.join("otp_native_probe.erl");
    let app_terms = format!(
        "kernel_spec() -> {}.\ncrypto_spec() -> {}.\n",
        app_spec(&otp, "kernel"),
        app_spec(&otp, "crypto")
    );
    std::fs::write(&source, format!("{NATIVE_FIXTURE}\n{app_terms}")).unwrap();
    run(Command::new(otp.join("bin/erlc"))
        .env("ERL_FLAGS", "+S 2")
        .arg("-o")
        .arg(&dir.0)
        .arg(source));
    let reference = run(Command::new(otp.join("bin/erl"))
        .args(["+S", "2", "-noshell", "-pa"])
        .arg(&dir.0)
        .args(["-s", "otp_native_probe", "run", "-s", "erlang", "halt"])
        .env("ERL_CRASH_DUMP", "/dev/null"));
    let exe = dir.0.join("otp_native_probe");
    let mut cc = Command::new(env!("CARGO_BIN_EXE_beamc"));
    cc.args([
        "--emit",
        "exe",
        "--entry",
        "otp_native_probe:check_registry",
    ])
    .arg("--runtime")
    .arg(runtime_archive())
    .arg("-o")
    .arg(&exe)
    .arg(dir.0.join("otp_native_probe.beam"));
    for (app, names) in [
        ("crypto", &["crypto"][..]),
        ("asn1", &["asn1rt_nif"][..]),
        ("erts", &["init"][..]),
        (
            "kernel",
            &["application", "application_controller", "code", "file", "os"][..],
        ),
        (
            "stdlib",
            &[
                "gen",
                "gen_server",
                "proc_lib",
                "filename",
                "unicode",
                "maps",
                "lists",
                "erl_error",
            ][..],
        ),
    ] {
        cc.args(names.iter().map(|name| module(&otp, app, name)));
    }
    add_cache_dir(&mut cc);
    run(&mut cc);
    let native = run(Command::new(exe)
        .env("BEAMRT_SCHEDULERS", "2")
        .env("BEAMRT_RELEASE_ROOT", otp));
    assert_eq!(
        reference.stdout.trim_ascii_end(),
        native.stdout.trim_ascii_end()
    );
}

const TLS_FIXTURE: &str = r#"
-module(otp_tls_loopback).
-export([run/0, run_aot/0]).
-on_load(bootstrap/0).

bootstrap() ->
    case whereis(application_controller) of
        undefined ->
            {ok,_} = application_controller:start(kernel_spec()),
            lists:foreach(fun(Spec) -> ok = application:load(Spec) end, app_specs());
        _ -> ok
    end.

run_aot() ->
    run(),
    erlang:halt(0).

run() ->
    Logger = start_service(logger, fun logger_server:start_link/0),
    Inet = start_service(inet_db,
                         fun() -> gen_server:start_link({local,inet_db}, inet_db, [], []) end),
    Supervisor = start_service(ssl_sup, fun ssl_sup:start_link/0),
    Base = [inet,binary,{active,false},{versions,['tlsv1.3']}],
    Server = [{cert,cert_der()},{key,{'RSAPrivateKey',key_der()}}|Base],
    {ok,L} = ssl:listen(0, Server),
    {ok,{_,Port}} = ssl:sockname(L),
    Parent = self(),
    ServerPid = spawn_link(fun() ->
        {ok,T} = ssl:transport_accept(L, 5000),
        {ok,S} = ssl:handshake(T, 5000),
        {ok,[{protocol,'tlsv1.3'}]} = ssl:connection_information(S, [protocol]),
        {ok,<<"ping">>} = ssl:recv(S, 4, 5000),
        ok = ssl:send(S, <<"pong">>),
        receive finish -> ok after 5000 -> error(peer_timeout) end,
        ok = ssl:close(S),
        Parent ! tls_complete
    end),
    {ok,C} = ssl:connect({127,0,0,1}, Port, [{verify,verify_none}|Base], 5000),
    {ok,[{protocol,'tlsv1.3'}]} = ssl:connection_information(C, [protocol]),
    ok = ssl:send(C, <<"ping">>),
    {ok,<<"pong">>} = ssl:recv(C, 4, 5000),
    ServerPid ! finish,
    ok = ssl:close(C),
    ok = ssl:close(L),
    receive tls_complete -> ok after 5000 -> error(tls_complete) end,
    lists:foreach(fun stop_service/1, [Supervisor,Inet,Logger]),
    erlang:display({tlsv1_3,pong}).

start_service(Name, Start) ->
    case whereis(Name) of
        undefined ->
            {ok,Pid} = Start(),
            Pid;
        _ -> undefined
    end.

stop_service(undefined) -> ok;
stop_service(Pid) -> ok = gen_server:stop(Pid, normal, 5000).
"#;

fn bytes_literal(bytes: &[u8]) -> String {
    let fields = bytes.iter().map(u8::to_string).collect::<Vec<_>>();
    format!("<<{}>>", fields.join(","))
}

#[test]
#[ignore = "requires OTP 29.1.2 and OpenSSL for a local test certificate"]
fn otp29_tls13_loopback() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let dir = Scratch::new("otp-tls13-loopback");
    let cert = dir.0.join("cert.der");
    let pem = dir.0.join("key.pem");
    let key = dir.0.join("key.der");
    run(Command::new("openssl")
        .args([
            "req", "-x509", "-newkey", "rsa:2048", "-noenc", "-days", "1",
        ])
        .args(["-subj", "/CN=localhost", "-outform", "DER", "-out"])
        .arg(&cert)
        .arg("-keyout")
        .arg(&pem));
    run(Command::new("openssl")
        .args(["rsa", "-traditional", "-outform", "DER", "-in"])
        .arg(&pem)
        .arg("-out")
        .arg(&key));

    let specs: Vec<_> = ["stdlib", "crypto", "asn1", "public_key", "ssl"]
        .iter()
        .map(|app| app_spec(&otp, app))
        .collect();
    let elab = format!(
        "kernel_spec() -> {}.\napp_specs() -> [{}].\ncert_der() -> {}.\nkey_der() -> {}.\n",
        app_spec(&otp, "kernel"),
        specs.join(",\n"),
        bytes_literal(&std::fs::read(cert).unwrap()),
        bytes_literal(&std::fs::read(key).unwrap())
    );
    let source = dir.0.join("otp_tls_loopback.erl");
    std::fs::write(&source, format!("{TLS_FIXTURE}\n{elab}")).unwrap();
    run(Command::new(otp.join("bin/erlc"))
        .env("ERL_FLAGS", "+S 2")
        .arg("-o")
        .arg(&dir.0)
        .arg(source));
    let reference = run(Command::new(otp.join("bin/erl"))
        .args(["+S", "2", "-noshell", "-pa"])
        .arg(&dir.0)
        .args(["-s", "otp_tls_loopback", "run", "-s", "erlang", "halt"])
        .env("ERL_CRASH_DUMP", "/dev/null"));

    let exe = dir.0.join("otp_tls_loopback");
    let mut cc = Command::new(env!("CARGO_BIN_EXE_beamc"));
    cc.args(["--emit", "exe", "--entry", "otp_tls_loopback:run_aot"])
        .arg("--runtime")
        .arg(runtime_archive())
        .arg("-o")
        .arg(&exe)
        .arg(dir.0.join("otp_tls_loopback.beam"));
    for (app, names) in [
        ("crypto", &["crypto"][..]),
        ("asn1", &["asn1rt_nif"][..]),
        (
            "erts",
            &["prim_inet", "prim_net", "prim_socket", "socket_registry"][..],
        ),
        (
            "kernel",
            &[
                "application",
                "application_controller",
                "error_logger",
                "file",
                "gen_tcp",
                "gen_udp",
                "inet",
                "inet_tcp",
                "inet_udp",
                "inet_db",
                "logger",
                "logger_backend",
                "logger_config",
                "logger_filters",
                "logger_formatter",
                "logger_h_common",
                "logger_handler_watcher",
                "logger_olp",
                "logger_proxy",
                "logger_server",
                "logger_simple_h",
                "logger_std_h",
                "logger_sup",
                "os",
                "socket",
            ][..],
        ),
        (
            "stdlib",
            &[
                "array",
                "base64",
                "binary",
                "calendar",
                "dict",
                "digraph",
                "erl_error",
                "ets",
                "filename",
                "gb_sets",
                "gb_trees",
                "gen",
                "gen_server",
                "gen_statem",
                "io",
                "io_lib",
                "lists",
                "maps",
                "orddict",
                "ordsets",
                "proc_lib",
                "proplists",
                "queue",
                "rand",
                "sets",
                "string",
                "supervisor",
                "sys",
                "timer",
                "unicode",
                "unicode_util",
            ][..],
        ),
    ] {
        cc.args(names.iter().map(|name| module(&otp, app, name)));
    }
    for app in ["public_key", "ssl"] {
        let mut beams: Vec<_> = std::fs::read_dir(app_ebin(&otp, app))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|beam| beam.extension().is_some_and(|ext| ext == "beam"))
            .collect();
        beams.sort_unstable();
        cc.args(beams);
    }
    add_cache_dir(&mut cc);
    run(&mut cc);
    let native = run(Command::new(exe)
        .env("BEAMRT_SCHEDULERS", "2")
        .env("BEAMRT_RELEASE_ROOT", otp));
    assert_eq!(reference.stdout.trim_ascii_end(), b"{tlsv1_3,pong}");
    assert_eq!(
        native.stdout.trim_ascii_end(),
        reference.stdout.trim_ascii_end()
    );
}

#[test]
#[ignore = "requires an installed OTP 27 (BEAMC_OTP27)"]
fn otp27_socket_options_inventory() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP27").expect("set BEAMC_OTP27"));
    let scratch = Scratch::new("otp27-socket-options");
    let src = scratch.0.join("socket_options_probe.erl");
    let exe = scratch.0.join("native");
    std::fs::write(
        &src,
        r#"
-module(socket_options_probe).
-export([run/0]).
run() ->
    true = prim_socket:is_supported(options, {socket, reuseaddr}),
    true = prim_socket:is_supported(options, {tcp, nodelay}),
    erlang:display(ok),
    erlang:halt(0).
"#,
    )
    .unwrap();
    run(Command::new(otp.join("bin/erlc"))
        .arg("-o")
        .arg(&scratch.0)
        .arg(&src));
    let reference = run(Command::new(otp.join("bin/erl"))
        .args(["+S", "2:2", "-noshell", "-pa"])
        .arg(&scratch.0)
        .args(["-s", "socket_options_probe", "run"]));
    let mut cc = Command::new(env!("CARGO_BIN_EXE_beamc"));
    cc.args(["--emit", "exe", "--entry", "socket_options_probe:run/0", "--runtime"])
        .arg(runtime_archive())
        .arg("-o")
        .arg(&exe)
        .arg(src.with_extension("beam"))
        .arg(module(&otp, "erts", "prim_socket"))
        .arg(module(&otp, "stdlib", "maps"))
        .arg(module(&otp, "stdlib", "lists"));
    add_cache_dir(&mut cc);
    run(&mut cc);
    let native = run(Command::new(&exe).env("BEAMRT_RELEASE_ROOT", &otp));
    assert_eq!(reference.stdout.trim_ascii_end(), native.stdout.trim_ascii_end());
}

const RELEASE_FIXTURE: &str = r#"
-module(release_on_load_probe).
-export([build/0, ready/0]).

build() ->
    [Release] = init:get_plain_arguments(),
    Applications = [{App, version(App)} || App <- [kernel, stdlib, crypto]],
    Rel = {release, {"beamc-on-load-probe", "1"},
           {erts, erlang:system_info(version)}, Applications},
    ok = file:write_file(Release ++ ".rel", io_lib:format("~p.~n", [Rel])),
    {ok, _, _} = systools:make_script(Release, [silent, local]),
    {ok, [{script, Id, Commands}]} = file:consult(Release ++ ".script"),
    %% zstd is a statically linked OTP NIF outside this fixture's closure.
    Selected = lists:flatmap(
        fun({primLoad, Modules}) -> [{primLoad, lists:delete(zstd, Modules)}];
           ({progress, modules_loaded} = Step) ->
                [{primLoad, [?MODULE]}, Step];
           (Step) -> [Step]
        end, Commands),
    ok = file:write_file(Release ++ ".boot", term_to_binary({script, Id, Selected})),
    erlang:halt(0).

version(App) ->
    _ = application:load(App),
    {ok, Version} = application:get_key(App, vsn),
    Version.

ready() ->
    true = is_pid(whereis(application_controller)),
    true = erlang:module_loaded(crypto),
    true = lists:keymember(crypto, 1, application:which_applications()),
    <<16#ba,16#78,16#16,16#bf,16#8f,16#01,16#cf,16#ea,
      16#41,16#41,16#40,16#de,16#5d,16#ae,16#22,16#23,
      16#b0,16#03,16#61,16#a3,16#96,16#17,16#7a,16#9c,
      16#b4,16#10,16#ff,16#61,16#f2,16#00,16#15,16#ad>> = crypto:hash(sha256, <<"abc">>),
    erlang:display({otp_release_on_load, ok}),
    erlang:halt(0).
"#;

#[test]
#[ignore = "requires an installed OTP 29.1.2 with crypto (BEAMC_OTP29)"]
fn otp29_release_runs_on_load_after_application_controller() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let scratch = Scratch::new("otp-release-on-load");
    let fixture = scratch.0.join("release_on_load_probe.erl");
    let beam = fixture.with_extension("beam");
    let release = scratch.0.join("probe");
    let exe = scratch.0.join("native");
    let erl = otp.join("bin/erl");
    let bindir = std::fs::read_dir(&otp)
        .unwrap()
        .flatten()
        .map(|entry| entry.path().join("bin"))
        .find(|dir| dir.join("beam.smp").is_file())
        .expect("OTP ERTS bin directory");
    std::fs::write(&fixture, RELEASE_FIXTURE).unwrap();
    run(Command::new(otp.join("bin/erlc"))
        .arg("-o")
        .arg(&scratch.0)
        .arg(&fixture));
    run(Command::new(&erl)
        .args(["+S", "2:2", "-noshell", "-pa"])
        .arg(&scratch.0)
        .args(["-s", "release_on_load_probe", "build", "-extra"])
        .arg(&release));
    let reference = run(Command::new(&erl)
        .args([
            "+S", "2:2", "-noshell", "-nouser", "-mode", "embedded", "-pa",
        ])
        .arg(&scratch.0)
        .arg("-boot")
        .arg(&release)
        .args(["-s", "release_on_load_probe", "ready"]));
    let mut compiler = Command::new(env!("CARGO_BIN_EXE_beamc"));
    compiler
        .args(["--emit", "exe", "--entry", "init:boot/1", "--runtime"])
        .arg(runtime_archive())
        .arg("-o")
        .arg(&exe)
        .arg(&beam);
    for app in ["kernel", "stdlib", "erts", "crypto"] {
        let mut modules: Vec<_> = std::fs::read_dir(app_ebin(&otp, app))
            .unwrap()
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| {
                path.extension().is_some_and(|ext| ext == "beam")
                    && path.file_stem().is_some_and(|stem| stem != "zstd")
            })
            .collect();
        modules.sort_unstable();
        compiler.args(modules);
    }
    add_cache_dir(&mut compiler);
    run(&mut compiler);
    let native = run(Command::new(exe)
        .env("BEAMRT_RELEASE_ROOT", &otp)
        .env("BEAMRT_SCHEDULERS", "2")
        .args(["--", "-root"])
        .arg(&otp)
        .arg("-bindir")
        .arg(&bindir)
        .arg("-pa")
        .arg(&scratch.0)
        .arg("-boot")
        .arg(&release)
        .args([
            "-mode",
            "embedded",
            "-noshell",
            "-nouser",
            "-s",
            "release_on_load_probe",
            "ready",
        ]));
    let native = String::from_utf8(native.stdout).unwrap();
    assert_eq!(
        native
            .lines()
            .find(|line| line.starts_with("{otp_release_on_load,")),
        Some(
            std::str::from_utf8(&reference.stdout)
                .unwrap()
                .trim_ascii_end()
        )
    );
}

/// The stock `init` boots kernel and stdlib from the release tree inside the executable:
/// its boot script and `.app` files, with no OTP file on disk, no environment variable
/// and no argument. The kernel's native name resolver, a helper program beside a release
/// on disk, is the runtime's own.
#[test]
#[ignore = "requires an installed OTP 29 (BEAMC_OTP29)"]
fn otp29_boots_from_the_release_tree_in_the_executable() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let scratch = Scratch::new("otp-embedded-boot");
    let built = start_clean_boot_exe(&otp, &scratch.0.join("built"));

    // Alone in an empty directory, with an empty environment.
    let empty = scratch.0.join("empty");
    std::fs::create_dir_all(&empty).unwrap();
    let exe = empty.join("app");
    std::fs::copy(&built, &exe).unwrap();
    let kernel_dir = app_ebin(&otp, "kernel");
    let kernel_dir = kernel_dir.parent().unwrap().file_name().unwrap().to_str().unwrap();
    // The lookups go through inet_gethost_native, whose port is the runtime's resolver:
    // by name in both families, by address, a host that does not exist, and the port
    // closed and opened again.
    let eval = "Native = fun(F, A) -> apply(inet_gethost_native, F, A) end, \
        {ok, {hostent, _, _, inet, 4, V4}} = Native(gethostbyname, [\"localhost\"]), \
        V6 = case Native(gethostbyname, [\"localhost\", inet6]) of \
                 {ok, {hostent, _, _, inet6, 16, [_ | _]}} -> ok; \
                 {error, _} -> ok \
             end, \
        ByAddr = case Native(gethostbyaddr, [{127, 0, 0, 1}]) of \
                     {ok, {hostent, [_ | _], _, inet, 4, [{127, 0, 0, 1}]}} -> ok; \
                     {error, _} -> ok \
                 end, \
        {error, _} = Native(gethostbyname, [\"no-such-host.invalid\"]), \
        [Port] = [P || P <- erlang:ports(), \
                  erlang:port_info(P, name) =:= {name, \"/__beamrt__/bin/inet_gethost\"}], \
        true = exit(whereis(inet_gethost_native), kill), \
        timer:sleep(100), \
        {ok, _} = Native(gethostbyname, [\"localhost\"]), \
        io:format(\"~p~n\", [{code:root_dir(), code:lib_dir(kernel), \
        lists:sort([A || {A, _, _} <- application:which_applications()]), \
        logger:get_handler_ids(), is_pid(whereis(standard_error)), \
        element(1, file:read_file(filename:join(code:lib_dir(stdlib), \"ebin/stdlib.app\"))), \
        lists:sort(element(2, file:list_dir(\"/__beamrt__/bin\"))), \
        inet_db:res_option(lookup), lists:member({127, 0, 0, 1}, V4), V6, ByAddr, \
        erlang:port_info(Port), element(1, inet:gethostbyname(\"localhost\")), \
        element(1, inet:gethostbyaddr({127, 0, 0, 1}))}]), init:stop().";
    let out = run(Command::new(&exe)
        .current_dir(&empty)
        .env_clear()
        .args(["-noshell", "-eval", eval]));
    let out = String::from_utf8(out.stdout).unwrap();
    let out: String = out.split_whitespace().collect();
    // Before the result come the reports of the resolver process killed above.
    let result = out.rfind("{\"/__beamrt__\"").map_or(out.as_str(), |at| &out[at..]);
    assert_eq!(
        result,
        format!(
            "{{\"/__beamrt__\",\"/__beamrt__/lib/{kernel_dir}\",[kernel,stdlib],[default],true,ok,\
             [\"start.boot\",\"start_clean.boot\"],[native],true,ok,ok,undefined,ok,ok}}"
        )
    );
}

/// In an executable that boots from its own release tree: a module with an on-load
/// callback (here one that loads a static NIF library from its application's priv
/// directory) is activated by the stock loader although the tree has no object file of
/// it; arguments the executable was built with come before the command line's; and a
/// command line that begins with a plain argument stays plain.
#[test]
#[ignore = "requires an installed OTP 29 (BEAMC_OTP29)"]
fn otp29_embedded_boot_runs_on_load_callbacks_and_takes_built_in_arguments() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let scratch = Scratch::new("otp-embedded-on-load");
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/e2e_fixtures/static_nif_app");
    let nif_c = scratch.0.join("beamc_bundle_nif.c");
    let nif_o = scratch.0.join("beamc_bundle_nif.o");
    let archive = scratch.0.join("libbeamc_bundle_nif.a");
    std::fs::write(
        &nif_c,
        r#"#include <erl_nif.h>
static ERL_NIF_TERM add(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int a, b;
    if (argc != 2 || !enif_get_int(env, argv[0], &a) || !enif_get_int(env, argv[1], &b))
        return enif_make_badarg(env);
    return enif_make_int(env, a + b);
}
static ErlNifFunc funcs[] = {{"add", 2, add, 0}};
ERL_NIF_INIT(beamc_bundle_nif, funcs, NULL, NULL, NULL, NULL)
"#,
    )
    .unwrap();
    run(Command::new("cc")
        .args(["-c", "-O2", "-DSTATIC_ERLANG_NIF", "-I"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../beamrt/include"))
        .arg(&nif_c)
        .arg("-o")
        .arg(&nif_o));
    run(Command::new("ar").arg("rcs").arg(&archive).arg(&nif_o));

    let built = scratch.0.join("built");
    // What the command line gives is evaluated: the built-in arguments end in `-eval`.
    let eval = "Args = init:get_plain_arguments(), \
        io:format(\"~p~n\", [{Args, beamc_bundle_nif:add(40, 2), code:priv_dir(beamc_bundle_app), \
        erlang:module_loaded(beamc_bundle_nif), init:get_argument(noshell)}]), halt(0).";
    let mut compiler = Command::new(env!("CARGO_BIN_EXE_beamc"));
    compiler
        .args(["--emit", "exe", "--entry", "init:boot/1", "--tree-shake", "--keep-boot"])
        .arg(otp.join("releases/29/start_clean.boot"))
        .args(["--keep-module", "beamc_bundle_nif", "--link-extra"])
        .arg(&archive)
        .args(["--boot-arg", "-noshell", "--boot-arg", "-eval", "--boot-arg", eval])
        .arg("--runtime")
        .arg(runtime_archive())
        .arg("-o")
        .arg(&built)
        .arg(fixtures.join("ebin/beamc_bundle_nif.beam"));
    for app in ["erts", "kernel", "stdlib"] {
        let mut modules: Vec<_> = std::fs::read_dir(app_ebin(&otp, app))
            .unwrap()
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "beam"))
            .collect();
        modules.sort_unstable();
        compiler.args(modules);
    }
    add_cache_dir(&mut compiler);
    run(&mut compiler);

    let empty = scratch.0.join("empty");
    std::fs::create_dir_all(&empty).unwrap();
    let exe = empty.join("app");
    std::fs::copy(&built, &exe).unwrap();
    let expect = |plain: &str| {
        format!(
            "{{{plain},42,\"/__beamrt__/lib/beamc_bundle_app/priv\",true,{{ok,[[]]}}}}"
        )
    };
    // No argument at all: the executable's own are all there is.
    let out = run(Command::new(&exe).current_dir(&empty).env_clear());
    let out: String = String::from_utf8(out.stdout).unwrap().split_whitespace().collect();
    assert_eq!(out, expect("[]"));
    // A command line of plain arguments stays plain, also one that looks like a value.
    let out = run(Command::new(&exe).current_dir(&empty).env_clear().args(["version", "x y"]));
    let out: String = String::from_utf8(out.stdout).unwrap().split_whitespace().collect();
    assert_eq!(out, expect("[\"version\",\"xy\"]"));
}

/// An application the executable carries stays on the code path when the release root is
/// one on disk (`BEAMRT_RELEASE_ROOT`): after `application:unload/1` its `.app` is read
/// again from the executable's tree, as gproc's tests do (stop, unload, start). The disk
/// release's own applications still come first.
#[test]
#[ignore = "requires an installed OTP 29 (BEAMC_OTP29)"]
fn otp29_carried_application_reloads_with_a_release_root_on_disk() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let scratch = Scratch::new("otp-carried-app-reload");
    let ebin = scratch.0.join("beamc_reload_app/ebin");
    std::fs::create_dir_all(&ebin).unwrap();
    std::fs::write(
        ebin.join("beamc_reload_app.app"),
        "{application, beamc_reload_app, [{vsn, \"1\"}, {modules, [beamc_reload_app]}, \
         {registered, []}, {applications, [kernel, stdlib]}, {mod, {beamc_reload_app, []}}]}.\n",
    )
    .unwrap();
    let source = scratch.0.join("beamc_reload_app.erl");
    std::fs::write(
        &source,
        "-module(beamc_reload_app).\n-behaviour(application).\n-export([start/2, stop/1]).\n\
         start(_, _) -> {ok, spawn_link(fun() -> receive stop -> ok end end)}.\n\
         stop(_) -> ok.\n",
    )
    .unwrap();
    run(Command::new(otp.join("bin/erlc")).arg("-o").arg(&ebin).arg(&source));

    let exe = scratch.0.join("app");
    let mut compiler = Command::new(env!("CARGO_BIN_EXE_beamc"));
    compiler
        .args(["--emit", "exe", "--entry", "init:boot/1", "--tree-shake", "--keep-boot"])
        .arg(otp.join("releases/29/start_clean.boot"))
        // Only the application controller calls the callback module.
        .args(["--keep-module", "beamc_reload_app"])
        .arg("--runtime")
        .arg(runtime_archive())
        .arg("-o")
        .arg(&exe)
        .arg(ebin.join("beamc_reload_app.beam"));
    for app in ["erts", "kernel", "stdlib"] {
        let mut modules: Vec<_> = std::fs::read_dir(app_ebin(&otp, app))
            .unwrap()
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "beam"))
            .collect();
        modules.sort_unstable();
        compiler.args(modules);
    }
    add_cache_dir(&mut compiler);
    run(&mut compiler);

    let eval = "A = application:start(beamc_reload_app), \
        B = application:stop(beamc_reload_app), C = application:unload(beamc_reload_app), \
        D = application:start(beamc_reload_app), \
        io:format(\"RESULT ~0p~n\", [{A, B, C, D, code:where_is_file(\"beamc_reload_app.app\"), \
        filename:dirname(code:where_is_file(\"stdlib.app\"))}]), halt(0).";
    let stdlib = app_ebin(&otp, "stdlib");
    for (root, stdlib) in [
        (Some(&otp), stdlib.to_string_lossy().into_owned()),
        (None, format!("/__beamrt__/lib/{}/ebin", stdlib.parent().unwrap().file_name().unwrap().to_string_lossy())),
    ] {
        let mut command = Command::new(&exe);
        command.current_dir(&scratch.0).env_clear().args(["-noshell", "-eval", eval]);
        if let Some(root) = root {
            command.env("BEAMRT_RELEASE_ROOT", root);
        }
        // The application controller's reports go to standard output too.
        let out = String::from_utf8(run(&mut command).stdout).unwrap();
        let out = out.lines().find_map(|line| line.strip_prefix("RESULT ")).unwrap_or(&out);
        assert_eq!(
            out,
            format!(
                "{{ok,ok,ok,ok,\"/__beamrt__/lib/beamc_reload_app/ebin/beamc_reload_app.app\",\"{stdlib}\"}}"
            ),
            "release root {root:?}"
        );
    }
}

/// `gen_udp` on a connected socket, as `inet_res` uses it for DNS: `gen_udp:send/2` names
/// the address `{any, 0}`, which a connected socket must ignore. The same program on stock
/// OTP and in a beamc executable gives the same results, also for what an unconnected
/// socket is refused.
#[test]
#[ignore = "requires an installed OTP 29 (BEAMC_OTP29)"]
fn otp29_connected_udp_sends_to_its_peer() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let scratch = Scratch::new("otp-connected-udp");
    let exe = start_clean_boot_exe(&otp, &scratch.0.join("udp"));

    let eval = "Run = fun(Family, Loopback, Any) -> \
            {ok, Peer} = gen_udp:open(0, [binary, Family, {active, false}, {ip, Loopback}]), \
            {ok, Port} = inet:port(Peer), \
            {ok, S} = gen_udp:open(0, [binary, Family, {active, false}]), \
            Recv = fun() -> case gen_udp:recv(Peer, 0, 2000) of \
                                {ok, {_, _, Data}} -> Data; Other -> Other end end, \
            Unconnected = [gen_udp:send(S, Any, 0, <<\"x\">>), \
                           gen_udp:send(S, Loopback, Port, <<\"named\">>), Recv()], \
            ok = gen_udp:connect(S, Loopback, Port), \
            Connected = [gen_udp:send(S, <<\"send2\">>), Recv(), \
                         prim_inet:sendto(S, {any, 0}, [], <<\"any\">>), Recv(), \
                         prim_inet:sendto(S, {Any, 0}, [], <<\"zero\">>), Recv(), \
                         gen_udp:send(S, Loopback, Port, <<\"send4\">>), Recv()], \
            {Family, Unconnected, Connected} end, \
        io:format(\"~0p~n\", [[Run(inet, {127,0,0,1}, {0,0,0,0}), \
                              Run(inet6, {0,0,0,0,0,0,0,1}, {0,0,0,0,0,0,0,0})]]), halt(0).";
    let stock = run(Command::new(otp.join("bin/erl")).args(["-noshell", "-eval", eval]));
    let native = run(Command::new(&exe).env_clear().args(["-noshell", "-eval", eval]));
    let stock = String::from_utf8(stock.stdout).unwrap();
    let native = String::from_utf8(native.stdout).unwrap();
    assert_eq!(native.trim(), stock.trim());
    // What stock OTP does is what the test is about: in each address family, every send
    // on the connected socket arrives.
    for data in ["send2", "any", "zero", "send4", "named"] {
        assert_eq!(stock.matches(&format!("<<\"{data}\">>")).count(), 2, "{stock}");
    }
}

/// The `otp` level options of the `socket` NIF that `gen_tcp` with `{inet_backend, socket}`
/// sets (`{otp, iow}` on every listen and accept socket) and the others ERTS keeps
/// (`debug`, `rcvctrlbuf`, `sndctrlbuf`): set, read back and refused as on stock OTP, and a
/// socket-backend TCP echo works end to end. (`{otp, debug}` is only set to `false`: true
/// makes stock OTP trace every socket call to standard error, which beamc does not.)
#[test]
#[ignore = "requires an installed OTP 29 (BEAMC_OTP29)"]
fn otp29_socket_otp_level_options() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let scratch = Scratch::new("otp-socket-otp-options");
    let exe = start_clean_boot_exe(&otp, &scratch.0.join("sock"));

    let eval = "{ok, S} = socket:open(inet, stream, tcp), \
        Get = fun(O) -> socket:getopt(S, {otp, O}) end, \
        Set = fun(O, V) -> socket:setopt(S, {otp, O}, V) end, \
        Defaults = [Get(O) || O <- [debug, iow, rcvctrlbuf, sndctrlbuf]], \
        Sets = [Set(debug, false), Set(iow, true), Set(rcvctrlbuf, 4096), Set(sndctrlbuf, 2048)], \
        After = [Get(O) || O <- [debug, iow, rcvctrlbuf, sndctrlbuf]], \
        Reset = [Set(rcvctrlbuf, default), Get(rcvctrlbuf)], \
        Bad = [catch Set(iow, 1), catch Set(rcvctrlbuf, 0), catch Set(sndctrlbuf, x)], \
        socket:close(S), \
        {ok, L} = gen_tcp:listen(0, [{inet_backend, socket}, binary, {active, false}, \
                                     {ip, {127,0,0,1}}]), \
        {ok, Port} = inet:port(L), \
        Self = self(), \
        spawn(fun() -> {ok, A} = gen_tcp:accept(L), {ok, D} = gen_tcp:recv(A, 0), \
                       ok = gen_tcp:send(A, D), Self ! done end), \
        {ok, C} = gen_tcp:connect({127,0,0,1}, Port, [{inet_backend, socket}, binary, \
                                                     {active, false}]), \
        ok = gen_tcp:send(C, <<\"echo\">>), \
        Echo = gen_tcp:recv(C, 0, 2000), \
        receive done -> ok after 2000 -> ok end, \
        io:format(\"~0p~n\", [{Defaults, Sets, After, Reset, Bad, Echo}]), halt(0).";
    let stock = run(Command::new(otp.join("bin/erl")).args(["-noshell", "-eval", eval]));
    let native = run(Command::new(&exe).env_clear().args(["-noshell", "-eval", eval]));
    let stock = String::from_utf8(stock.stdout).unwrap();
    let native = String::from_utf8(native.stdout).unwrap();
    assert_eq!(native.trim(), stock.trim());
    assert!(stock.contains("{ok,<<\"echo\">>}"), "{stock}");
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires an installed OTP 29 (BEAMC_OTP29)"]
fn otp29_socket_io_counters() {
    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let scratch = Scratch::new("otp-socket-counters");
    let exe = start_clean_boot_exe(&otp, &scratch.0.join("socket-counters"));

    // A small send buffer and a peer that has not read yet force a short write.
    // The kernel's chosen fragment size can differ, so compare the maximum to
    // the actual number of bytes accepted in each run.
    let eval = r#"
        Counters = fun(S) -> maps:get(counters, socket:info(S)) end,
        {ok,L} = socket:open(inet, stream, tcp),
        16 = map_size(Counters(L)),
        true = lists:all(fun(N) -> N =:= 0 end, maps:values(Counters(L))),
        ok = socket:bind(L, #{family=>inet, addr=>loopback, port=>0}),
        ok = socket:listen(L),
        {ok,Addr} = socket:sockname(L),
        {select,Accept} = socket:accept(L, nowait),
        #{acc_tries:=1, acc_success:=0, acc_fails:=0, acc_waits:=0} = Counters(L),
        ok = socket:cancel(L, Accept),
        {ok,C} = socket:open(inet, stream, tcp),
        ok = socket:setopt(C, {socket,sndbuf}, 4096),
        ok = socket:connect(C, Addr),
        {ok,A} = socket:accept(L, 5000),
        #{acc_tries:=2, acc_success:=1} = Counters(L),
        {error,timeout} = socket:recv(A, 7, 0),
        {select,{select_info,recv,ReadRef}} = socket:recv(A, 7, nowait),
        #{read_tries:=2, read_fails:=0, read_waits:=0, read_pkg:=0} = Counters(A),
        ok = socket:send(C, <<"abc">>),
        receive {'$socket',A,select,ReadRef} -> ok after 5000 -> error(read_select) end,
        {select,{ReadPart,<<"abc">>}} = socket:recv(A, 7, nowait),
        #{read_tries:=3, read_byte:=3, read_pkg:=0, read_pkg_max:=3} = Counters(A),
        ok = socket:cancel(A, ReadPart),
        ok = socket:send(C, <<"defg">>),
        {ok,<<"defg">>} = socket:recv(A, 4, 5000),
        #{read_byte:=7, read_pkg:=1, read_pkg_max:=4} = Counters(A),
        #{write_byte:=7, write_pkg:=2, write_pkg_max:=4, write_tries:=2, write_waits:=0} = Counters(C),
        Big = binary:copy(<<1>>, 1048576),
        {select,{WritePart,Rest}} = socket:send(C, Big, nowait),
        Sent = byte_size(Big) - byte_size(Rest),
        true = 0 < Sent andalso Sent < byte_size(Big),
        #{write_byte:=7, write_pkg:=2, write_pkg_max:=4, write_tries:=3, write_waits:=1} = Counters(C),
        ok = socket:cancel(C, WritePart),
        {ok,Accepted} = socket:recv(A, Sent, 5000),
        Sent = byte_size(Accepted),
        ok = socket:send(C, <<"fresh">>),
        Max = Sent + 5,
        #{write_byte:=12, write_pkg:=3, write_pkg_max:=Max, write_tries:=4, write_waits:=1} = Counters(C),
        ok = socket:shutdown(C, write),
        {ok,<<"fresh">>} = socket:recv(A, 5, 5000),
        {error,closed} = socket:recv(A, 1, 5000),
        #{read_fails:=1} = Counters(A),
        Before = Counters(C),
        ok = socket:close(C),
        Before = Counters(C),
        ok = socket:close(A),
        ok = socket:close(L),
        io:format("socket_counters_ok~n"), halt(0).
    "#;
    for command in [
        &mut Command::new(otp.join("bin/erl")),
        Command::new(&exe).env_clear(),
    ] {
        let out = run(command.args(["-noshell", "-eval", eval]));
        assert_eq!(
            std::str::from_utf8(&out.stdout).unwrap().trim(),
            "socket_counters_ok"
        );
    }
}

#[cfg(unix)]
#[test]
#[ignore = "requires an installed OTP 29.1.2 (BEAMC_OTP29)"]
fn otp29_start_clean_sigterm_graceful_shutdown() {
    use std::io::{BufRead, BufReader};
    use std::os::unix::process::ExitStatusExt;

    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let scratch = Scratch::new("otp-start-clean-sigterm");
    let exe = scratch.0.join("app-shaken");
    let bindir = std::fs::read_dir(&otp)
        .unwrap()
        .flatten()
        .map(|entry| entry.path().join("bin"))
        .find(|dir| dir.join("beam.smp").is_file())
        .expect("OTP ERTS bin directory");
    let boot_base = otp.join("releases/29/start_clean");
    let boot_file = boot_base.with_extension("boot");
    assert!(boot_file.is_file(), "missing {}", boot_file.display());

    let mut compiler = Command::new(env!("CARGO_BIN_EXE_beamc"));
    compiler
        .args([
            "--emit",
            "exe",
            "--entry",
            "init:boot/1",
            "--tree-shake",
            "--keep-boot",
        ])
        .arg(&boot_file)
        .args(["--no-opt", "--runtime"])
        .arg(runtime_archive())
        .arg("-o")
        .arg(&exe);
    for app in ["erts", "kernel", "stdlib"] {
        let mut modules: Vec<_> = std::fs::read_dir(app_ebin(&otp, app))
            .unwrap()
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "beam"))
            .collect();
        modules.sort_unstable();
        compiler.args(modules);
    }
    add_cache_dir(&mut compiler);
    run(&mut compiler);

    let send_sig = |pid: u32, sig: &str| {
        let st = Command::new("kill")
            .args([sig, &pid.to_string()])
            .status()
            .expect("invoke kill");
        assert!(st.success(), "kill {sig} {pid} failed: {st:?}");
    };
    let wait_within = |child: &mut std::process::Child, limit: Duration| {
        let deadline = Instant::now() + limit;
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                return status;
            }
            if Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                panic!("child did not exit within {limit:?}");
            }
            thread::sleep(Duration::from_millis(10));
        }
    };
    let spawn_otp = |eval: &str| {
        Command::new(&exe)
            .env("BEAMRT_RELEASE_ROOT", &otp)
            .env("BEAMRT_SCHEDULERS", "2")
            .args(["--", "-root"])
            .arg(&otp)
            .arg("-bindir")
            .arg(&bindir)
            .arg("-boot")
            .arg(&boot_base)
            .args(["-noshell", "-eval", eval])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    let wait_line = |reader: &mut BufReader<_>, needle: &str| {
        let mut line = String::new();
        loop {
            line.clear();
            let n = reader.read_line(&mut line).unwrap();
            assert!(n > 0, "EOF before {needle}");
            if line.starts_with(needle) {
                return line;
            }
        }
    };

    // 1. Default OTP boot with active TCP listener: SIGTERM triggers graceful init:stop/0 -> exit 0.
    let mut child = spawn_otp(
        "{ok, L} = gen_tcp:listen(0, [binary, {active, false}]), \
         spawn(fun() -> gen_tcp:accept(L) end), \
         io:format(\"READY~n\"), \
         receive after infinity -> ok end.",
    );
    let mut out = BufReader::new(child.stdout.take().unwrap());
    wait_line(&mut out, "READY");
    let t0 = Instant::now();
    send_sig(child.id(), "-TERM");
    let status = wait_within(&mut child, Duration::from_secs(2));
    let elapsed = t0.elapsed();
    assert_eq!(status.code(), Some(0), "OTP SIGTERM should exit 0, got {status:?}");
    assert!(elapsed < Duration::from_secs(2), "SIGTERM shutdown took {elapsed:?}");

    // 2. Default OTP boot: SIGQUIT triggers erl_signal_handler -> erlang:halt/0 -> exit 0.
    let mut child = spawn_otp("io:format(\"READY~n\"), receive after infinity -> ok end.");
    let mut out = BufReader::new(child.stdout.take().unwrap());
    wait_line(&mut out, "READY");
    send_sig(child.id(), "-QUIT");
    let status = wait_within(&mut child, Duration::from_secs(2));
    assert_eq!(status.code(), Some(0), "OTP SIGQUIT should exit 0, got {status:?}");

    // The stock SIGUSR1 handler exits with its slogan.
    let mut child = spawn_otp("io:format(\"READY~n\"), receive after infinity -> ok end.");
    let mut out = BufReader::new(child.stdout.take().unwrap());
    wait_line(&mut out, "READY");
    send_sig(child.id(), "-USR1");
    let status = wait_within(&mut child, Duration::from_secs(2));
    assert_eq!(status.code(), Some(1), "OTP SIGUSR1 should exit 1, got {status:?}");
    let output = child.wait_with_output().unwrap();
    assert!(String::from_utf8_lossy(&output.stderr).contains("Received SIGUSR1"));

    // Ignore is active before the marker. The peer connects only after kill(2) has sent
    // SIGTERM, so accept cannot return and re-enable handling too early.
    let mut child = spawn_otp(
        "ok = os:set_signal(sigterm, ignore), \
         {ok, L} = gen_tcp:listen(0, [{ip, {127,0,0,1}}, {active, false}]), \
         {ok, Port} = inet:port(L), \
         io:format(\"READY_IGNORE ~B~n\", [Port]), \
         {ok, S} = gen_tcp:accept(L), \
         gen_tcp:close(S), gen_tcp:close(L), \
         ok = os:set_signal(sigterm, handle), \
         io:format(\"READY_HANDLE~n\"), \
         receive after infinity -> ok end.",
    );
    let mut out = BufReader::new(child.stdout.take().unwrap());
    let ready = wait_line(&mut out, "READY_IGNORE ");
    let port: u16 = ready.trim_start_matches("READY_IGNORE ").trim().parse().unwrap();
    send_sig(child.id(), "-TERM");
    let peer = std::net::SocketAddr::from(([127, 0, 0, 1], port));
    let _peer = std::net::TcpStream::connect_timeout(&peer, Duration::from_secs(2)).unwrap();
    wait_line(&mut out, "READY_HANDLE");
    send_sig(child.id(), "-TERM");
    let status = wait_within(&mut child, Duration::from_secs(2));
    assert_eq!(status.code(), Some(0), "re-enabled handle SIGTERM should exit 0: {status:?}");

    // 4. os:set_signal(sigterm, default) restores POSIX default termination.
    let mut child = spawn_otp(
        "ok = os:set_signal(sigterm, default), \
         io:format(\"READY_DEFAULT~n\"), \
         receive after infinity -> ok end.",
    );
    let mut out = BufReader::new(child.stdout.take().unwrap());
    wait_line(&mut out, "READY_DEFAULT");
    send_sig(child.id(), "-TERM");
    let status = wait_within(&mut child, Duration::from_secs(2));
    assert_eq!(
        status.signal(),
        Some(15),
        "os:set_signal(sigterm, default) should terminate with SIGTERM: {status:?}"
    );
}
