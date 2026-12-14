exec(open('reach.py').read())
import re
allf=set(sig)
bp={n:bpath(n) for n in allf}
_IDX=collections.defaultdict(set)
for n in allf:
    if n.startswith('_RNv'):
        p=v0(n)
        if 'beamrt' in p: _IDX['::'.join(p[p.index('beamrt')+1:])].add(n)
def exact(paths):
    out=set()
    for q in paths: out|=_IDX.get(q,set())
    return out
SINKS={
 'signal': {'scheduler::'+x for x in 'send send_with send_untraced send_external push_signal deliver_owned deliver_owned_batch deliver_alias deliver_exit deliver_remote deliver_to_pid send_remote send_exit send_exit_signal send_monitor_down send_port_closed send_spawn_reply kill_with'.split()},
 'link_monitor': {'scheduler::'+x for x in 'link unlink link_with_priority monitor monitor_tagged demonitor demonitor_id demonitor_checked demonitor_remote remove_monitor install_monitor_tag install_monitor_alias'.split()},
 'spawn': {'scheduler::'+x for x in 'spawn_compiled spawn_compiled_request spawn_compiled_and_wait spawn_rust_ex spawn_user_io make_process'.split()},
 'proc_table': {'scheduler::'+x for x in 'register_name unregister_name unregister_name_of set_system_process alias unalias'.split()},
 'proc_read': {'scheduler::'+x for x in 'whereis registered registered_name lookup is_alive processes_next'.split()},
 'timer': {'scheduler::'+x for x in 'send_after send_after_with_id cancel_timer read_timer'.split()},
 'exit': {'scheduler::'+x for x in 'die_now mark_exit finish_exit exit_helper handle_exit'.split()},
 'mailbox': {'scheduler::fetch_signals','scheduler::recv_remove','process::Process::enqueue_msg'},
}
SINKN={k:exact(v) for k,v in SINKS.items()}
# Edges that only run before any compiled code: `scheduler::runtime()` starts the runtime on
# its first call, which `exports.rs` makes at program start (before `main`), so a BIF never
# reaches `scheduler::start` through it.
CUT={('scheduler::runtime','scheduler::start')}
for a,b in CUT:
    for x in exact({a}):
        for y in exact({b}):
            adj[x].discard(y)
