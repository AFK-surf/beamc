//! `process_flag(monitor_nodes, Flag)` and `{monitor_nodes, Options}` subscriptions: their
//! options and how many of each kind a process holds. Shared by the distributed runtime
//! and the Wasm targets, where the node never connects and no event is ever sent; the
//! subscriptions and their counts behave as OTP 29's on a node that is not distributed
//! (`erts_monitor_nodes`, `erts/emulator/beam/dist.c`), which keeps them the same way.

use crate::bif::Exc;
use crate::term::Eterm;
use std::collections::HashMap;

/// The options of one kind of subscription.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(target_arch = "wasm32", allow(dead_code))] // Read only to format events.
pub(crate) struct NodeMonitor {
    pub(crate) map: bool,
    pub(crate) node_type: Option<NodeType>,
    pub(crate) reason: bool,
    pub(crate) connection_id: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum NodeType {
    Visible,
    Hidden,
    All,
}

impl NodeMonitor {
    /// `[]` (the plain flag) or an options map, else `badarg`.
    pub(crate) fn parse(options: Eterm) -> Result<Self, Exc> {
        let mut monitor = Self::default();
        if options.is_nil() {
            return Ok(monitor);
        }
        if !options.is_map() {
            return Err(Exc::badarg());
        }
        monitor.map = true;
        for (key, value) in crate::map::sorted_entries(options) {
            match crate::atom::name(key.atom_id()).filter(|_| key.is_atom()) {
                Some("list") if value == Eterm::TRUE => monitor.map = false,
                Some("connection_id") if value.is_boolean() => {
                    monitor.connection_id = value == Eterm::TRUE;
                }
                Some("nodedown_reason") if value.is_boolean() => {
                    monitor.reason = value == Eterm::TRUE;
                }
                Some("node_type") => {
                    monitor.node_type = Some(
                        match crate::atom::name(value.atom_id()).filter(|_| value.is_atom()) {
                            Some("visible") => NodeType::Visible,
                            Some("hidden") => NodeType::Hidden,
                            Some("all") => NodeType::All,
                            _ => return Err(Exc::badarg()),
                        },
                    );
                }
                _ => return Err(Exc::badarg()),
            }
        }
        Ok(monitor)
    }
}

/// Each process's subscriptions: how many of each kind.
pub(crate) type Subscriptions = HashMap<Eterm, HashMap<NodeMonitor, u64>>;

/// Adds (`flag` true) one subscription of kind `options` for `pid`, or removes all of that
/// kind; returns how many `pid` held before, as `process_flag/2` does.
pub(crate) fn subscribe(
    subscriptions: &mut Subscriptions,
    pid: Eterm,
    flag: Eterm,
    options: Eterm,
) -> Result<u64, Exc> {
    if !flag.is_boolean() {
        return Err(Exc::badarg());
    }
    let options = NodeMonitor::parse(options)?;
    Ok(if flag == Eterm::TRUE {
        let count = subscriptions.entry(pid).or_default().entry(options).or_default();
        let previous = *count;
        *count = count.saturating_add(1);
        previous
    } else if let Some(monitors) = subscriptions.get_mut(&pid) {
        let previous = monitors.remove(&options).unwrap_or(0);
        if monitors.is_empty() {
            subscriptions.remove(&pid);
        }
        previous
    } else {
        0
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// As OTP 29.1.2 on a node that is not distributed: `process_flag(monitor_nodes, true)`
    /// gives 0, then 1; `false` gives 2 and ends them; a flag that is not a boolean or
    /// options that are not a map are `badarg`.
    #[test]
    fn subscriptions_count_as_otps() {
        let mut subscriptions = Subscriptions::new();
        let (pid, other) = (Eterm::small(1), Eterm::small(2));
        let mut sub = |pid, flag, options| subscribe(&mut subscriptions, pid, flag, options).ok();
        assert_eq!(sub(pid, Eterm::TRUE, Eterm::NIL), Some(0));
        assert_eq!(sub(pid, Eterm::TRUE, Eterm::NIL), Some(1));
        assert_eq!(sub(other, Eterm::TRUE, Eterm::NIL), Some(0));
        assert_eq!(sub(pid, Eterm::FALSE, Eterm::NIL), Some(2));
        assert_eq!(sub(pid, Eterm::FALSE, Eterm::NIL), Some(0));
        assert_eq!(sub(pid, crate::atom!("foo"), Eterm::NIL), None);
        assert_eq!(sub(pid, Eterm::TRUE, Eterm::small(3)), None);
        assert_eq!(subscriptions.len(), 1);
    }
}
