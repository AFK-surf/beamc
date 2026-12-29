//! Local node identity and the pure term-codec parts of distribution.

#[path = "../../dist/etf.rs"]
pub mod etf;
#[path = "../../dist/md5.rs"]
pub mod md5;
#[path = "../../dist/node_monitor.rs"]
pub(crate) mod node_monitor;
#[path = "../../dist/zlib.rs"]
pub mod zlib;

pub fn local_node_identity() -> (u64, u32) {
    (crate::atom!("nonode@nohost").0, 0)
}

pub(crate) mod control {
    use super::node_monitor::Subscriptions;
    use crate::bif::{BifResult, Exc};
    use crate::process::Process;
    use crate::term::Eterm;
    use std::sync::Mutex;

    pub(crate) fn unsupported(p: &mut Process, _: &[Eterm]) -> BifResult {
        Ok(crate::heap::make_tuple(
            p,
            &[crate::atom!("error"), crate::atom!("enotsup")],
        ))
    }

    pub(crate) use self::unsupported as abort_pending;
    pub(crate) use self::unsupported as create_channel;
    pub(crate) use self::unsupported as get_data;
    pub(crate) use self::unsupported as get_data_notification;
    pub(crate) use self::unsupported as get_dflags;
    pub(crate) use self::unsupported as get_opt;
    pub(crate) use self::unsupported as get_stat;
    pub(crate) use self::unsupported as input_handler;
    pub(crate) use self::unsupported as new_connection;
    pub(crate) use self::unsupported as put_data;
    pub(crate) use self::unsupported as set_opt;
    pub(crate) use self::unsupported as setnode;
    pub(crate) use self::unsupported as spawn_request;

    // What the processes of another node are sent. None can be reached (`scheduler::reaches_nodes`).

    pub(crate) fn link(_from: Eterm, _to: Eterm) -> Result<(), Eterm> {
        Err(crate::atom!("noconnection"))
    }

    pub(crate) fn unlink(_from: Eterm, _to: Eterm) {}

    pub(crate) fn exit(_from: Eterm, _to: Eterm, _reason: Eterm, _link: bool) {}

    pub(crate) fn monitor(_watcher: Eterm, _ref_id: u64, _target: Eterm) -> Result<(), Eterm> {
        Err(crate::atom!("noconnection"))
    }

    pub(crate) fn demonitor(_watcher: Eterm, _ref_id: u64, _target: Eterm) {}

    pub(crate) fn send_remote(_sender: Eterm, _dest: Eterm, _msg: Eterm, connect: bool) -> Option<bool> {
        connect.then_some(true)
    }

    pub(crate) fn abandon_spawn(_requester: Eterm, _ref_id: u64) -> bool {
        false
    }

    /// `group_leader/2` for a process of another node: none can be reached.
    pub(crate) fn group_leader(_leader: Eterm, _to: Eterm) -> BifResult {
        Ok(Eterm::TRUE)
    }

    pub(crate) fn get_creation(_: &mut Process, _: &[Eterm]) -> BifResult {
        Ok(Eterm::small(0))
    }

    pub(crate) fn nodes(p: &mut Process, args: &[Eterm]) -> BifResult {
        let mut own = false;
        if let Some(&types) = args.first() {
            let mut check = |kind: Eterm| {
                if !kind.is_atom() {
                    return Err(Exc::badarg());
                }
                match crate::atom::name(kind.atom_id()) {
                    Some("this" | "known") => own = true,
                    Some("connected" | "visible" | "hidden") => {}
                    _ => return Err(Exc::badarg()),
                }
                Ok(())
            };
            if types.is_atom() {
                check(types)?;
            } else if types.proper_list_len().is_some() {
                for kind in types.list_iter() {
                    check(kind)?;
                }
            } else {
                return Err(Exc::badarg());
            }
        }
        let node = crate::atom!("nonode@nohost");
        let entry = if let Some(&opts) = args.get(1) {
            if !opts.is_map() {
                return Err(Exc::badarg());
            }
            let (mut types, mut ids) = (false, false);
            let mut valid = true;
            crate::map::for_each(opts, &mut |key, value| {
                if !matches!(value, Eterm::TRUE | Eterm::FALSE) {
                    valid = false;
                } else if key == crate::atom!("node_type") {
                    types = value == Eterm::TRUE;
                } else if key == crate::atom!("connection_id") {
                    ids = value == Eterm::TRUE;
                }
            });
            if !valid {
                return Err(Exc::badarg());
            }
            if !own {
                return Ok(Eterm::NIL);
            }
            let mut info = Vec::new();
            if types {
                info.push((crate::atom!("node_type"), crate::atom!("this")));
            }
            if ids {
                info.push((crate::atom!("connection_id"), Eterm::UNDEFINED));
            }
            let info = crate::map::from_pairs(p, &info);
            crate::heap::make_tuple(p, &[node, info])
        } else {
            node
        };
        if own {
            Ok(crate::heap::make_list(p, &[entry]))
        } else {
            Ok(Eterm::NIL)
        }
    }

    /// The subscriptions of this node, which never connects: OTP 29 keeps and counts them
    /// on a node that is not distributed too, and none ever receives an event.
    static SUBSCRIPTIONS: Mutex<Option<Subscriptions>> = Mutex::new(None);

    fn subscriptions() -> std::sync::MutexGuard<'static, Option<Subscriptions>> {
        SUBSCRIPTIONS.lock().unwrap_or_else(|e| e.into_inner())
    }

    pub(crate) fn monitor_nodes(p: &mut Process, flag: Eterm, options: Eterm) -> BifResult {
        let previous =
            super::node_monitor::subscribe(subscriptions().get_or_insert_default(), p.pid(), flag, options)?;
        Ok(crate::heap::make_int_i128(p, i128::from(previous)))
    }

    /// A process's subscriptions end with it.
    pub(crate) fn owner_exited(who: Eterm, _: Eterm) {
        if let Some(subscriptions) = subscriptions().as_mut() {
            subscriptions.remove(&who);
        }
    }

    /// `erlang:system_info(dist_ctrl)`: no node is ever connected here.
    pub(crate) fn dist_ctrl(_: &mut Process) -> Eterm {
        Eterm::NIL
    }
}
