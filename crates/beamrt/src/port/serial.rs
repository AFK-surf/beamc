//! Mainland byte stream: open_port({serial, Path}, [binary, {baud, 115200},
//! {data_bits, 8}, {stop_bits, 1}, {parity, none}, {flow_control, none}]).
//! The opener owns the device for its lifetime. One outstanding command;
//! {Port, ok} means the kernel accepted its last byte, not that the peer did.
//! Input arrives independently in {Port, {data, Binary}} chunks.

use super::*;
use crate::io_poller::{self, Interest, Poller};
use std::fs::{File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::OpenOptionsExt;

struct Settings {
    speed: libc::speed_t,
    control: libc::tcflag_t,
    software_flow: bool,
}

fn atom_name(t: Eterm) -> Option<&'static str> {
    if t.is_atom() { crate::atom::name(t.atom_id()) } else { None }
}

fn settings(opts: Eterm) -> Result<Settings, Exc> {
    let bad = || Exc::error(crate::atom!("badopt"));
    let mut speed = libc::B115200;
    let mut size = libc::CS8;
    let mut stop = 0;
    let mut parity = 0;
    let mut flow = (0, false);
    for opt in opts.list_iter() {
        if opt == crate::atom!("binary") || opt == crate::atom!("stream") {
            continue;
        }
        if !opt.is_tuple() { return Err(bad()); }
        let &[key, v] = opt.tuple_elems() else { return Err(bad()) };
        match atom_name(key) {
            Some("baud") => speed = match v.as_small() {
                Some(9600) => libc::B9600,
                Some(19200) => libc::B19200,
                Some(38400) => libc::B38400,
                Some(57600) => libc::B57600,
                Some(115200) => libc::B115200,
                Some(230400) => libc::B230400,
                #[cfg(target_os = "linux")]
                Some(460800) => libc::B460800,
                #[cfg(target_os = "linux")]
                Some(921600) => libc::B921600,
                #[cfg(any(target_os = "macos", target_os = "openbsd"))]
                Some(n @ (460800 | 921600)) => n as libc::speed_t,
                Some(_) => return Err(Exc::error(crate::atom!("einval"))),
                None => return Err(bad()),
            },
            Some("data_bits") => size = match v.as_small() {
                Some(5) => libc::CS5,
                Some(6) => libc::CS6,
                Some(7) => libc::CS7,
                Some(8) => libc::CS8,
                _ => return Err(bad()),
            },
            Some("stop_bits") => stop = match v.as_small() {
                Some(1) => 0,
                Some(2) => libc::CSTOPB,
                _ => return Err(bad()),
            },
            Some("parity") => parity = match atom_name(v) {
                Some("none") => 0,
                Some("even") => libc::PARENB,
                Some("odd") => libc::PARENB | libc::PARODD,
                _ => return Err(bad()),
            },
            Some("flow_control") => flow = match atom_name(v) {
                Some("none") => (0, false),
                Some("rtscts") => (libc::CRTSCTS, false),
                Some("xonxoff") => (0, true),
                _ => return Err(bad()),
            },
            _ => return Err(bad()),
        }
    }
    Ok(Settings { speed, control: size | stop | parity | flow.0, software_flow: flow.1 })
}

fn check(rc: libc::c_int) -> io::Result<()> {
    if rc < 0 { Err(io::Error::last_os_error()) } else { Ok(()) }
}

pub(super) struct Device {
    file: File,
    poller: &'static Poller,
}

impl Drop for Device {
    fn drop(&mut self) {
        let fd = self.file.as_raw_fd();
        self.poller.stop(fd);
        // A PTY master can keep the tty alive past the last slave close.
        unsafe { libc::ioctl(fd, libc::TIOCNXCL as _) };
        // So does a child on its way to exec, which would keep the lock too.
        unsafe { libc::flock(fd, libc::LOCK_UN) };
    }
}

impl Device {
    fn open(path: &str, settings: Settings) -> io::Result<Self> {
        let file = OpenOptions::new().read(true).write(true)
            .custom_flags(libc::O_NOCTTY | libc::O_NONBLOCK | libc::O_CLOEXEC)
            .open(path)?;
        let fd = file.as_raw_fd();
        let poller = io_poller::for_fd(fd)?;
        // TIOCEXCL bars subsequent opens. Serialize two beamrt opens that
        // already passed open(2) before either issued TIOCEXCL.
        if unsafe { libc::flock(fd, libc::LOCK_EX | libc::LOCK_NB) } < 0 {
            let e = io::Error::last_os_error();
            return Err(if e.kind() == io::ErrorKind::WouldBlock {
                io::Error::from_raw_os_error(libc::EBUSY)
            } else { e });
        }
        check(unsafe { libc::ioctl(fd, libc::TIOCEXCL as _) })?;
        let device = Self { file, poller };
        device.configure(settings)?;
        Ok(device)
    }

    fn configure(&self, settings: Settings) -> io::Result<()> {
        let fd = self.file.as_raw_fd();
        let mut t: libc::termios = unsafe { std::mem::zeroed() };
        let mask = libc::CSIZE | libc::CSTOPB | libc::PARENB | libc::PARODD | libc::CRTSCTS;
        // OpenBSD also supports DCD flow control. Clear it even on a reused tty.
        #[cfg(target_os = "openbsd")]
        let mask = mask | libc::MDMBUF;
        unsafe {
            check(libc::tcgetattr(fd, &mut t))?;
            libc::cfmakeraw(&mut t);
            t.c_cflag = (t.c_cflag & !mask) | libc::CLOCAL | libc::CREAD | settings.control;
            t.c_iflag = if settings.software_flow { libc::IXON | libc::IXOFF } else { 0 };
            t.c_cc[libc::VSTART] = 0x11;
            t.c_cc[libc::VSTOP] = 0x13;
            // A zero-length read must mean hangup, never an idle tty.
            t.c_cc[libc::VMIN] = 1;
            t.c_cc[libc::VTIME] = 0;
            let speed = settings.speed;
            #[cfg(target_os = "macos")]
            let speed = speed.min(libc::B230400);
            // Linux TCSETS takes standard rates in c_cflag. Clear any
            // independent input rate (zero means follow output), even on
            // a tty previously configured for split speeds. This also
            // avoids libc's version-specific cf*speed imports on glibc.
            #[cfg(target_os = "linux")]
            {
                t.c_cflag &= !(libc::CMSPAR | libc::CBAUD | libc::CIBAUD);
                t.c_cflag |= speed;
            }
            #[cfg(any(target_os = "macos", target_os = "openbsd"))]
            {
                check(libc::cfsetispeed(&mut t, speed))?;
                check(libc::cfsetospeed(&mut t, speed))?;
            }
            check(libc::tcsetattr(fd, libc::TCSANOW, &t))?;
            // Drivers can accept only part of a tcsetattr request.
            let mut actual = std::mem::zeroed();
            check(libc::tcgetattr(fd, &mut actual))?;
            #[cfg(target_os = "linux")]
            let same_speed = {
                let input = (actual.c_cflag & libc::CIBAUD) >> libc::IBSHIFT;
                actual.c_cflag & libc::CBAUD == speed && (input == 0 || input == speed)
            };
            #[cfg(any(target_os = "macos", target_os = "openbsd"))]
            let same_speed = libc::cfgetispeed(&actual) == speed && libc::cfgetospeed(&actual) == speed;
            if actual.c_cflag & mask != settings.control
                || actual.c_iflag & (libc::IXON | libc::IXOFF | libc::IXANY) != t.c_iflag
                || !same_speed
            {
                return Err(io::Error::from_raw_os_error(libc::EINVAL));
            }
            #[cfg(target_os = "macos")]
            if speed != settings.speed {
                // IOKit/serial/ioss.h: IOSSIOSPEED = _IOW('T', 2, speed_t).
                const IOSSIOSPEED: libc::c_ulong = 0x80085402;
                check(libc::ioctl(fd, IOSSIOSPEED, &settings.speed))?;
            }
        }
        Ok(())
    }

    fn watch(&self, pt: &Arc<Port>, interest: Interest) -> io::Result<()> {
        let weak = Arc::downgrade(pt);
        self.poller.watch(self.file.as_raw_fd(), interest, Box::new(move || {
            if let Some(pt) = weak.upgrade() {
                if let Err(e) = ready(&pt, interest) {
                    close(&pt, crate::os_error::atom(&e));
                }
            }
        }))
    }
}

fn error(e: io::Error) -> Exc {
    Exc::error(crate::os_error::atom(&e))
}

pub(super) fn open(p: &mut Process, name: &[Eterm], opts: Eterm) -> BifResult {
    // Both BIFs are root-only. Direct Rust callers must meet the same condition.
    if !p.scope.is_root() { return Err(Exc::error(crate::atom!("notsup"))); }
    let &[_, path] = name else { return Err(Exc::badarg()) };
    let name = text(path)?;
    let device = Device::open(&name, settings(opts)?).map_err(error)?;
    let id = table().next.fetch_add(1, Ordering::Relaxed);
    let pt = Arc::new(Port {
        id,
        name,
        bytes_in: AtomicU64::new(0),
        bytes_out: AtomicU64::new(0),
        data_immed: AtomicU64::new(0),
        opts: PortOpts { binary: true, ..PortOpts::default() },
        inet: None,
        st: Mutex::new(PortState::new(p.pid())),
        fd_write: Mutex::new(()),
    });
    // Hold this unpublished port's lock until even an immediate HUP can close it.
    let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
    device.watch(&pt, Interest::Read).map_err(error)?;
    st.serial = Some(device);
    let tag = Eterm::from_port(id);
    p.add_link(tag, None);
    p.ports.push(id);
    table().insert(id, Arc::clone(&pt));
    Ok(tag)
}

pub(super) fn command(pt: &Arc<Port>, st: &mut PortState, bytes: Vec<u8>, nosuspend: bool) -> Result<bool, Exc> {
    if !st.out.is_empty() {
        return if nosuspend { Ok(false) } else { Err(Exc::error(crate::atom!("busy"))) };
    }
    if bytes.is_empty() {
        written(pt, st.owner);
    } else {
        st.serial.as_ref().unwrap().watch(pt, Interest::Write).map_err(error)?;
        pt.bytes_out.fetch_add(bytes.len() as u64, Ordering::Relaxed);
        st.out = bytes.into();
    }
    Ok(true)
}

fn written(pt: &Port, owner: Eterm) {
    scheduler::send_external(owner, |f| heap::make_tuple(f, &[Eterm::from_port(pt.id), Eterm::OK]));
}

// One bounded syscall per one-shot callback. Both directions, rearming and
// close share the port lock, so an already dispatched callback cannot use a
// recycled fd or deliver data past close.
fn ready(pt: &Arc<Port>, interest: Interest) -> io::Result<()> {
    let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
    let PortState { serial, out, owner, .. } = &mut *st;
    let Some(device) = serial else { return Ok(()) };
    let mut buf = [0; 4096];
    let result = match interest {
        Interest::Read => device.file.read(&mut buf),
        Interest::Write => {
            let chunk = out.as_slices().0;
            device.file.write(&chunk[..chunk.len().min(buf.len())])
        }
        Interest::Error => unreachable!(),
    };
    match result {
        Ok(0) => return Err(io::Error::from_raw_os_error(libc::EIO)),
        Ok(n) if matches!(interest, Interest::Read) => deliver_data(pt, *owner, &buf[..n]),
        Ok(n) => {
            out.drain(..n);
            if out.is_empty() {
                *out = VecDeque::new();
                written(pt, *owner);
                return Ok(());
            }
        }
        Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) => {}
        Err(e) => return Err(e),
    }
    device.watch(pt, interest)
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use crate::bif::call_by_name;
    use crate::process::Proc;
    use crate::scope::testing::{body, outcome, owner, started, MB};
    use std::os::fd::{FromRawFd, RawFd};
    use std::time::Duration;

    const ASH: &[u8] = &[0, 0x11, 0x13, 0x1a, 0x7d, 0x7e, 0xff, b'\r', b'\n'];

    fn pty() -> (File, String) {
        let (mut master, mut slave) = (-1, -1);
        unsafe {
            let mut path = [0; 128];
            check(libc::openpty(&mut master, &mut slave, std::ptr::null_mut(),
                std::ptr::null(), std::ptr::null())).unwrap();
            let master = File::from_raw_fd(master);
            drop(File::from_raw_fd(slave));
            check(libc::fcntl(master.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC)).unwrap();
            assert_eq!(libc::ptsname_r(master.as_raw_fd(), path.as_mut_ptr(), path.len()), 0);
            (master, std::ffi::CStr::from_ptr(path.as_ptr()).to_str().unwrap().to_owned())
        }
    }

    fn name(h: &mut Proc, path: &str) -> Eterm {
        let path = h.binary(path.as_bytes());
        h.tuple(&[crate::atom!("serial"), path])
    }

    fn open_pty(h: &mut Proc, path: &str, options: &[(&str, Eterm)]) -> BifResult {
        let options: Vec<_> = options.iter().map(|&(key, v)| h.tuple(&[crate::atom::atom(key), v])).collect();
        let opts = h.list(&options);
        let name = name(h, path);
        call_by_name(h, "erlang", "open_port", &[name, opts])
    }

    fn fd(tag: Eterm) -> RawFd {
        let pt = get(tag).unwrap();
        let st = pt.st.lock().unwrap();
        st.serial.as_ref().unwrap().file.as_raw_fd()
    }

    fn receive(h: &mut Proc) -> Eterm {
        h.receive_any(Some(Duration::from_secs(10))).expect("poller did not wake owner")
    }

    fn assert_closed(master: &File, tag: Eterm, fd: RawFd) {
        assert!(!is_open(tag));
        // POLLHUP on the master proves the last slave descriptor is gone,
        // even if a concurrent test has already reused its number. A child
        // that another test starts holds a copy until its exec: wait for that.
        let mut p = libc::pollfd { fd: master.as_raw_fd(), events: 0, revents: 0 };
        assert_eq!(unsafe { libc::poll(&mut p, 1, 10_000) }, 1);
        assert_ne!(p.revents & libc::POLLHUP, 0);
        if io_poller::for_fd(fd).unwrap().has_entry(fd) {
            assert_ne!(unsafe { libc::fcntl(fd, libc::F_GETFD) }, -1, "dangling watch");
        }
    }

    #[test]
    fn serial_raw_exclusive_and_flow_control() {
        owner(|h| {
            let (master, path) = pty();
            for (flow, hw, sw) in [
                ("xonxoff", 0, libc::IXON | libc::IXOFF),
                ("rtscts", libc::CRTSCTS, 0),
                ("none", 0, 0),
            ] {
                let tag = open_pty(h, &path, &[("baud", Eterm::small(921600)),
                    ("flow_control", crate::atom::atom(flow)), ("stop_bits", Eterm::small(2))]).unwrap();
                let fd = fd(tag);
                unsafe {
                    let mut t = std::mem::zeroed();
                    check(libc::tcgetattr(fd, &mut t)).unwrap();
                    assert_eq!(t.c_cflag & libc::CBAUD, libc::B921600);
                    let input = (t.c_cflag & libc::CIBAUD) >> libc::IBSHIFT; assert!(input == 0 || input == libc::B921600);
                    assert_eq!(t.c_cflag & (libc::CRTSCTS | libc::CSTOPB | libc::CSIZE | libc::PARENB),
                        hw | libc::CSTOPB | libc::CS8);
                    assert_eq!(t.c_iflag, sw);
                    assert_eq!(t.c_lflag & (libc::ICANON | libc::ECHO | libc::ISIG), 0);
                    assert_eq!(t.c_oflag & libc::OPOST, 0);
                    assert_ne!(libc::fcntl(fd, libc::F_GETFL) & libc::O_NONBLOCK, 0);
                    assert_ne!(libc::fcntl(fd, libc::F_GETFD) & libc::FD_CLOEXEC, 0);
                    let mut exclusive: libc::c_int = 0;
                    check(libc::ioctl(fd, libc::TIOCGEXCL, &mut exclusive)).unwrap();
                    assert_eq!(exclusive, 1);
                }
                assert_eq!(open_pty(h, &path, &[]).unwrap_err().reason, crate::atom!("ebusy"));
                port_close(h.process(), tag).unwrap();
                assert_closed(&master, tag, fd);
            }
        });
    }

    #[test]
    fn serial_bad_settings_and_failed_configuration_release_the_tty() {
        owner(|h| {
            let (master, path) = pty();
            for key in ["parity", "flow_control", "stop_bits", "data_bits", "unknown"] {
                assert_eq!(open_pty(h, &path, &[(key, Eterm::small(9))]), Err(Exc::badarg()));
            }
            assert_eq!(open_pty(h, &path, &[("baud", Eterm::small(12345))]).unwrap_err().reason,
                crate::atom!("einval"));
            assert!(open_pty(h, "/dev/null", &[]).is_err(), "no exclusive tty support");
            // Linux PTYs force CS8 even if tcsetattr accepted CS7. This
            // fails after TIOCEXCL and must allow reopening immediately.
            assert_eq!(open_pty(h, &path, &[("data_bits", Eterm::small(7))]).unwrap_err().reason,
                crate::atom!("einval"));
            let tag = open_pty(h, &path, &[]).unwrap();
            // What a child holds until its exec does not keep the tty taken.
            let copy = get(tag).unwrap().st.lock().unwrap().serial.as_ref().unwrap().file.try_clone().unwrap();
            port_close(h.process(), tag).unwrap();
            let tag = open_pty(h, &path, &[]).unwrap();
            drop(copy);
            let fd = fd(tag);
            port_close(h.process(), tag).unwrap();
            assert_closed(&master, tag, fd);
        });
    }

    #[test]
    fn serial_island_cannot_open_a_real_tty() {
        let (_master, path) = pty();
        owner(move |h| {
            let input = h.binary(path.as_bytes());
            let entry = body(|h| {
                let path = h.x(0);
                let name = h.tuple(&[crate::atom!("serial"), path]);
                let denied = Err(Exc::error(crate::atom!("notsup")));
                for module in ["erlang", "erts_internal"] {
                    assert_eq!(call_by_name(h, module, "open_port", &[name, Eterm::NIL]), denied);
                }
                assert_eq!(open_port(h.process(), name, Eterm::NIL), denied);
            });
            let (s, scope) = started(h, 32 * MB, entry, input);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            let tag = open_pty(h, &path, &[]).unwrap();
            port_close(h.process(), tag).unwrap();
        });
    }

    #[test]
    fn serial_binary_readiness_partial_writes_and_backpressure() {
        owner(|h| {
            let (mut master, path) = pty();
            let tag = open_pty(h, &path, &[]).unwrap();
            let fd = fd(tag);
            assert!(io_poller::for_fd(fd).unwrap().has_entry(fd));
            let bytes = ASH.repeat(32768);
            let data = h.binary(&bytes);
            assert_eq!(call_by_name(h, "erlang", "port_command", &[tag, data]), Ok(Eterm::TRUE));
            // Leave the master undrained. A second command cannot fit,
            // while the independent read watch must still wake the owner.
            let opts = h.list(&[crate::atom!("nosuspend")]);
            assert_eq!(port_command_opts(h.process(), tag, data, opts), Ok(false));
            assert_eq!(port_command(h.process(), tag, data).unwrap_err().reason, crate::atom!("busy"));
            for _ in 0..2 {
                master.write_all(ASH).unwrap();
                let mut input = Vec::new();
                while input.len() < ASH.len() {
                    let msg = receive(h);
                    assert_eq!(msg.tuple_elems()[0], tag);
                    let pair = msg.tuple_elems()[1].tuple_elems();
                    assert_eq!(pair[0], crate::atom!("data"));
                    input.extend_from_slice(crate::binary::as_bytes(pair[1]).unwrap());
                }
                assert_eq!(input, ASH);
            }
            let reader = std::thread::spawn(move || {
                let mut got = vec![0; bytes.len()];
                master.read_exact(&mut got).unwrap();
                assert_eq!(got, bytes);
                master
            });
            assert_eq!(receive(h).tuple_elems(), &[tag, Eterm::OK]);
            let mut master = reader.join().unwrap();
            let next = h.binary(ASH);
            port_command(h.process(), tag, next).unwrap();
            assert_eq!(receive(h).tuple_elems(), &[tag, Eterm::OK]);
            let mut got = [0; ASH.len()];
            master.read_exact(&mut got).unwrap();
            assert_eq!(got, ASH);
            port_close(h.process(), tag).unwrap();
            assert_closed(&master, tag, fd);
        });
    }

    #[test]
    fn serial_close_and_owner_exit_cancel_pending_writes() {
        for explicit in [true, false] {
            let (master, path) = pty();
            let (tx, rx) = mpsc::channel();
            owner(move |h| {
                let tag = open_pty(h, &path, &[]).unwrap();
                let data = h.binary(&vec![0; 1 << 18]);
                port_command(h.process(), tag, data).unwrap();
                tx.send((tag, fd(tag))).unwrap();
                if explicit {
                    port_close(h.process(), tag).unwrap();
                } else {
                    h.unlink(tag);
                }
            });
            let (tag, fd) = rx.recv().unwrap();
            assert_closed(&master, tag, fd);
        }
    }

    #[test]
    fn serial_unplug_closes_port_and_notifies_owner() {
        owner(|h| {
            h.trap_exit(true);
            let (master, path) = pty();
            let tag = open_pty(h, &path, &[]).unwrap();
            drop(master);
            assert_eq!(receive(h).tuple_elems(), &[crate::atom!("EXIT"), tag, crate::atom!("eio")]);
            assert!(!is_open(tag));
        });
    }
}
