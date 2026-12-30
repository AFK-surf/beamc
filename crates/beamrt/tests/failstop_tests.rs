//! Fail-stop exits end the instance deterministically: a panic of the runtime aborts it, and
//! the fatal line on stderr cannot hold up the exit. Each case runs in a child process (this
//! test binary re-run with `FAILSTOP_CHILD` set) whose ending the parent checks.
#![cfg(unix)]

use std::os::unix::process::ExitStatusExt;
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

const CHILD: &str = "FAILSTOP_CHILD";

/// Runs test `name` of this binary as a child with `FAILSTOP_CHILD=name`; returns its status,
/// stderr and how long it took, failing the test if it runs longer than `limit`.
fn run_child(name: &str, limit: Duration) -> (ExitStatus, String, Duration) {
    let start = Instant::now();
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([name, "--exact", "--nocapture", "--test-threads=1"])
        .env(CHILD, name)
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            let mut err = String::new();
            use std::io::Read;
            child
                .stderr
                .take()
                .unwrap()
                .read_to_string(&mut err)
                .unwrap();
            return (status, err, start.elapsed());
        }
        if start.elapsed() > limit {
            let _ = child.kill();
            let _ = child.wait();
            panic!("{name}: the child did not end within {limit:?}");
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn is_child(name: &str) -> bool {
    std::env::var(CHILD).is_ok_and(|v| v == name)
}

fn panic_in_a_process() -> ! {
    beamrt::bif::link_all_bif_families();
    let _ = beamrt::scheduler::spawn_and_wait(
        |_| panic!("boom"),
        beamrt::scheduler::SpawnOpts::default(),
    );
    unreachable!("the instance outlived a panic of the runtime");
}

/// A program's panic hook: a panic in a Rust `Proc` body (on a scheduler thread) aborts the
/// instance with one line.
#[test]
fn a_panic_in_a_process_body_aborts_the_program() {
    const NAME: &str = "a_panic_in_a_process_body_aborts_the_program";
    if is_child(NAME) {
        beamrt::fatal::install_panic_hook();
        panic_in_a_process();
    }
    let (status, err, _) = run_child(NAME, Duration::from_secs(60));
    assert_eq!(status.signal(), Some(libc::SIGABRT), "{status:?}\n{err}");
    assert!(
        err.contains("beamrt: fatal: internal error: panic at ") && err.contains(": boom\n"),
        "{err}"
    );
}

/// Without the program's hook (a Rust host), a panic in a process still ends the instance:
/// it is not turned into an exit reason.
#[test]
fn a_panic_in_a_process_is_not_an_exit_reason() {
    const NAME: &str = "a_panic_in_a_process_is_not_an_exit_reason";
    if is_child(NAME) {
        panic_in_a_process();
    }
    let (status, err, _) = run_child(NAME, Duration::from_secs(60));
    assert_eq!(status.signal(), Some(libc::SIGABRT), "{status:?}\n{err}");
}

/// stderr is a pipe that is full and that nobody reads: the out-of-memory exit skips the line
/// and exits with `EXIT_OUT_OF_MEMORY` at once.
#[test]
fn the_out_of_memory_exit_does_not_wait_for_a_full_stderr() {
    const NAME: &str = "the_out_of_memory_exit_does_not_wait_for_a_full_stderr";
    if is_child(NAME) {
        // SAFETY: plain fd calls on descriptors this process owns.
        unsafe {
            let mut fds = [0; 2];
            assert_eq!(libc::pipe(fds.as_mut_ptr()), 0);
            let flags = libc::fcntl(fds[1], libc::F_GETFL);
            libc::fcntl(fds[1], libc::F_SETFL, flags | libc::O_NONBLOCK);
            let chunk = [b'x'; 4096];
            while libc::write(fds[1], chunk.as_ptr().cast(), chunk.len()) > 0 {}
            libc::fcntl(fds[1], libc::F_SETFL, flags);
            libc::dup2(fds[1], 2);
            // `fds[0]` stays open and unread: a write to stderr blocks.
        }
        beamrt::fatal::out_of_memory(1 << 40);
    }
    let (status, _, took) = run_child(NAME, Duration::from_secs(30));
    assert_eq!(
        status.code(),
        Some(beamrt::fatal::EXIT_OUT_OF_MEMORY),
        "{status:?}"
    );
    // The child is a fresh test binary: well under a second when nothing waits.
    assert!(took < Duration::from_secs(5), "{took:?}");
}
