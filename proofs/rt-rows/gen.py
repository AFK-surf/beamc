#!/usr/bin/env python3
"""Builds rt-rows.tsv (runtime-entry fact rows, hand-checked) from the per-row data below.
Paths are relative to crates/beamrt/src at beamc main e8cf4e88."""
import csv,sys
H88='hello88-builtins.tsv'
calls={};cls={};ent={}
for r in csv.DictReader((l for l in open(H88) if not l.startswith('#')),delimiter='\t'):
    prim=r['kind']=='PrimOp'
    k=('prim:' if prim else '')+r['name']
    calls[k]=calls.get(k,0)+int(r['calls']); cls[k]=r['class']
    ent.setdefault(k,[]).append({'PrimOp':'beamrt_prim_thunk','bifDirect':'beamrt_call_bif_direct'}.get(r['kind'],'beamrt_apply_mfa_packed_thunk'))
EXC='exc_class,exc_reason,exc_trace'
RAISE_PATH='exports.rs:58-83,1196-1220,1491-1497'
TRAP_PATH='bif.rs:894-900;exports.rs:1201-1206,1220'
# key: (collects, suspends, ctx_writes, may_exit, raises, unrepr, footprint, int_system_limit, src, notes)
R={
'lists:reverse/2':(0,'trap',EXC,0,1,'passthrough','-','-',
 f'suspends=bif.rs:986,995;{TRAP_PATH};raises=bif.rs:999;{RAISE_PATH};collects=bif.rs:970-996 (writes the young heap directly),process.rs:1193-1196','heap_top written directly (bif.rs:990,994); badarg on an improper list'),
'erlang:system_info/1':(0,'-',EXC,0,1,'map,ref,bignum,passthrough','world,mailbox','-',
 f'raises=bif.rs:3600,3606,3611,3854;{RAISE_PATH};mailbox=bif.rs:3662 (memory_internal enqueues aux-thread replies to self);unrepr=bif.rs:3669 (max_heap_size map),bif.rs:3641 (ref copied into the replies),bif.rs:3647,3689-3691 (make_int_i128)','per-key row needed (as process_flag/2 in bif-effects r3): most keys are constant or read runtime state; world: a lookup may drop the last reference to an exited process cell, whose drop answers its pending signals (process.rs:876-884, scheduler::answer_dead_signals; direct call graph)'),
'lists:member/2':(0,'trap',EXC,0,1,'-','-','-',
 f'suspends=bif.rs:1017;{TRAP_PATH};raises=bif.rs:1021;{RAISE_PATH}','result is true/false; reads elements only (term::eq_exact)'),
'lists:keyfind/3':(0,'trap',EXC,0,1,'passthrough','-','-',
 f'suspends=bif.rs:1044;{TRAP_PATH};raises=bif.rs:1026,1028;{RAISE_PATH}','returns an element of the list (passthrough)'),
'erlang:++/2':(0,'trap',EXC,0,1,'passthrough','-','-',
 f'suspends=bif.rs:1083;{TRAP_PATH};raises=bif.rs:1087;{RAISE_PATH};collects=heap::ListBuilder via process.rs:1193-1196','copies left cells; elements and right operand passthrough'),
'erlang:atom_to_list/1':(0,'-',EXC,0,1,'-','-','-',
 f'raises=bif.rs:1159;{RAISE_PATH};alloc=bif.rs:1162 (make_charlist),process.rs:1186-1197','reads the atom table (atoms are never removed)'),
'erlang:whereis/1':(0,'-',EXC,0,1,'port','-','-',
 f'body=bif.rs:2762-2767 (main 1c80084d);raises=bif.rs:2763-2765 (non-atom: badarg);{RAISE_PATH};read=scheduler.rs:705-716','reads the name registry (world read); result pid | port | undefined; a registered port is unrepr. a non-atom name raises badarg as in OTP since #1621 (main bfc8482d); line numbers of this row are those of main 1c80084d'),
'erlang:put/2':(0,'-','-',0,0,'passthrough','procLocal','-',
 'body=bif.rs:2886-2888 (p.dict.put)','returns the previous value (passthrough)'),
'erlang:process_info/2':(0,'wait',EXC,1,1,'ref,port,map,fun,passthrough','mailbox,world','-',
 f'suspends=process_request.rs:698-702 (set_trap + EXC_WAIT for another process);{TRAP_PATH};raises=process_request.rs:709,711,714;{RAISE_PATH};may_exit=process_request.rs:713 (self: scheduler::fetch_signals can make an exit pending; handle_exit);mailbox=process_request.rs:713;world=process_request.rs:718-729 (request sent to the target)','keys return messages, links, monitors, dictionary: any kind; per-key split advisable; the target pays PROCESS_INFO_REDS'),
'erlang:make_fun/3':(0,'-',EXC,0,1,'fun','-','-',
 f'body=bif_apps.rs:1129-1137;unrepr=bif_apps.rs:1132 (heap::make_export);raises=bif_apps.rs:1135;{RAISE_PATH}','external fun M:F/A'),
'erlang:get/1':(0,'-','-',0,0,'passthrough','-','-',
 'body=bif.rs:2890-2892 (p.dict.get)','reads procLocal (dictionary); changes nothing'),
'erlang:demonitor/2':(0,'-',EXC,0,1,'ref','world,mailbox','-',
 f'raises=bif.rs:2587;{RAISE_PATH};world=bif.rs:2589 (scheduler::demonitor_checked -> demonitor_id);mailbox=bif.rs:2590-2608 (flush removes the DOWN message: recv_remove bif.rs:2603)','argument is a reference (unrepr); options list read'),
'erlang:node/0':(0,'-','-',0,0,'-','-','-',
 'body=bif.rs:2527-2529 (term::local_node)','atom; reads the node name (set once at start)'),
'erlang:monitor/2':(0,'-',EXC,0,1,'ref,port','world,mailbox','-',
 f'raises=bif.rs:2581;{RAISE_PATH};world=bif.rs:2583 (scheduler::monitor -> monitor_tagged);mailbox=scheduler.rs:4281-4284 (absent target, closed port, unreachable node: the DOWN message goes straight to the caller, p.enqueue_msg);unrepr=result reference','target may be a port (bif.rs:2580); mailbox cell found by Fable 15:26'),
'erlang:make_ref/0':(0,'-','-',0,0,'ref','world','-',
 'body=bif.rs:2536-2539;world=scheduler.rs:504-506 (global NEXT_REF counter)','fresh identity'),
'erlang:node/1':(0,'-',EXC,0,1,'port,ref','-','-',
 f'body=bif.rs:2530-2535;raises=bif.rs:2534;{RAISE_PATH}','argument pid | port | ref; result atom'),
'ets:insert/2':(0,'-',EXC,0,1,'ref,passthrough','world','-',
 f'body=bif_ext.rs:215-222;raises=bif_ext.rs:216,219,221;{RAISE_PATH};world=bif_ext.rs:219 (Table::insert)','table id may be a reference; objects copied into the table; charges reductions (bif_ext.rs:218)'),
'ets:lookup_element/4':(0,'-',EXC,0,1,'ref,passthrough','-','-',
 f'body=bif_ext.rs:238-243;raises=bif_ext.rs:239,240,242;{RAISE_PATH}','reads world (table); result is a copy of a stored term: any kind'),
'erlang:process_flag/2':(0,'-',EXC,0,1,'map','procLocal,world','-',
 f'body=bif.rs:2648-2715;raises=bif.rs:2661,2666,2675,2679,2687,2695-2698,2707,2719,2724;{RAISE_PATH};world=bif.rs:2650-2657 (monitor_nodes: dist::control:225);unrepr=max_heap.rs:138 (old max_heap_size as a map);ctx=bif.rs:2709-2711 (heap_limit),bif.rs:2733 (process_flag_shared: reds_left = 0)','per-flag split as bif-effects r3; max_heap_size may later kill the process (procLocal)'),
'erlang:list_to_atom/1':(0,'-',EXC,0,1,'-','world','-',
 f'body=bif.rs:1190-1195;world=bif.rs:1186 (atom::try_intern);raises=bif.rs:1192,1176,1178,1188 (system_limit when the atom table is full);{RAISE_PATH}','system_limit here is the atom limit, not an integer bound'),
'persistent_term:put/2':(0,'-','-',0,0,'passthrough','world','-',
 'body=bif_ext.rs:1055-1059;world=ets/pterm.rs:397-422 (put_term),ets/pterm.rs:346 (scheduler::wake_literal_readers: signals other processes)','charges size_of_term reductions (bif_ext.rs:1056); never raises'),
'erlang:posixtime_to_universaltime/1':(0,'-',EXC,0,1,'-','-','-',
 f'body=bif_apps.rs:423-428;raises=bif_apps.rs:426;{RAISE_PATH}','argument may be a bignum (Int::from_term, to_i64 else badarg); result tuple of small integers'),
'erlang:universaltime_to_localtime/1':(0,'-',EXC,0,1,'-','-','-',
 f'body=bif_apps.rs:438-444;raises=bif_apps.rs:439-441;{RAISE_PATH};world-read=bif_apps.rs:378-383 (libc localtime_r: TZ)','reads the host time zone (world read, no change)'),
'maps:merge/2':(0,'trap',EXC,0,1,'map,passthrough','-','-',
 f'suspends=bif.rs:2327,2335 (build_map, reached at bif.rs:2401);{TRAP_PATH};raises=bif.rs:2364,2367 (badmap);{RAISE_PATH}','arguments and result are maps'),
'erlang:raise/3':(0,'-',EXC,0,1,'passthrough','-','-',
 f'body=bif.rs:3857-3871 (always Err, bif.rs:3867-3870);{RAISE_PATH}','never returns a value; reason passthrough'),
'persistent_term:get/2':(0,'-','-',0,0,'passthrough','-','-',
 'body=bif_ext.rs:1037-1042 (default returned when absent: no raise for arity 2)','reads world (persistent terms); result any stored term'),
'erlang:!/2':(0,'-',EXC,0,1,'passthrough','world,mailbox','-',
 f'body=bif.rs:2767-2779;raises=bif.rs:2772;{RAISE_PATH};world=scheduler::send_with (bif.rs:2771)','sending to self appends to the own mailbox; a send to an inet port may answer into the own mailbox (net/prim_inet.rs:267,486,2697,2721 try_deliver_self_direct); suspends=- holds on native targets: port_message drops the sender there (port.rs:2005-2010), the wasm reactor can switch it out'),
'erlang:module_loaded/1':(0,'-',EXC,0,1,'-','-','-',
 f'body=code_reg.rs:502-505;raises=code_reg.rs:459-463;{RAISE_PATH}','reads the code registry (world read)'),
'erlang:spawn_opt/4':(0,'-',EXC,0,1,'ref,passthrough','world','-',
 f'body=exports.rs:2456-2474;raises=exports.rs:2458,2466,2336,2340,2342;{RAISE_PATH};world=scheduler::spawn_compiled -> make_process (new process, links, monitors, registered name);collects=scheduler.rs:3153-3158 (copy_args collects the new process heap, not the caller)','result pid or {pid, monitor ref}; arguments copied to the child; relations (links / monitors / names) are World: R-RT-ROW-DATA footprint'),
'erlang:register/2':(0,'-',EXC,0,1,'port','world','-',
 f'body=bif.rs:2737-2744;raises=bif.rs:2742;{RAISE_PATH};world=scheduler::register_name','second argument pid | port'),
}
PRIM_RAISE='prim.rs:383-391 (err / err_tag -> exports::fail);exports.rs:58-83'
R.update({
'erlang:self/0':(0,'-','-',0,0,'-','-','-',
 'body=bif.rs:2524-2526','result is the caller pid (local, representable)'),
'prim:CheckTimeout':(0,'-',EXC,0,1,'passthrough','-','-',
 f'body=prim.rs:1422-1431;raises=prim.rs:1429 ({{timeout_value, T}});{PRIM_RAISE}','branch/check only; the bad value is carried into the error reason'),
'prim:MapPutAssoc':(0,'-',EXC,0,1,'map,passthrough','-','-',
 f'body=prim.rs:1354,1209-1228,1195-1207;raises=prim.rs:1212 (badmap);{PRIM_RAISE};collects=prim.rs:1700-1704 (only BsCreateBin / GetException collect at call: prim.rs:1672-1674)','map in and out; keys/values passthrough'),
'prim:RecvMarkerReserve':(0,'-','-',1,0,'-','mailbox','-',
 'body=prim.rs:1436-1440;mailbox=prim.rs:1437 (scheduler::fetch_signals),mailbox.rs:1118-1139 (marker_reserve);may_exit=fetch_signals can make an exit pending (scheduler::handle_exit)','result small integer marker id; the marker itself is runtime-internal'),
'prim:RecvMarkerBind':(0,'-','-',0,0,'ref','-','-',
 'body=prim.rs:1441-1447;mailbox.rs:1140','argument is a reference; marker state is runtime-internal (no source-level change)'),
'prim:RecvMarkerClear':(0,'-','-',0,0,'ref','-','-',
 'body=prim.rs:1455-1461;mailbox.rs:1165','argument is a reference; marker state is runtime-internal'),
'prim:RecvMarkerUse':(0,'-','-',0,0,'ref','-','-',
 'body=prim.rs:1448-1454;mailbox.rs:1148','argument is a reference; marker state is runtime-internal'),
'prim:NifStart':(0,'-','-',0,0,'-','-','-',
 'body=prim.rs:1690-1697 (handled before dispatch: no allocation, GC or raise),prim.rs:1651-1658 (nif::lookup_export)','reads the NIF table (world read); result true/false'),
})
exec(open('rows_more.py').read()); R.update(MORE)
for k,v in THUNK.items(): R[k]=v if v[2] is not None else v[:2]+(EXC if v[4] else '-',)+v[3:]
TSYM={'thunk:Yield':'beamrt_yield_thunk','thunk:GcAlloc':'beamrt_gc_alloc_thunk','thunk:Raise':'beamrt_raise_thunk','thunk:GrowStack':'beamrt_grow_stack_thunk','thunk:CallBifDirect':'beamrt_call_bif_direct','thunk:ApplyMfaPacked':'beamrt_apply_mfa_packed_thunk','thunk:Prim':'beamrt_prim_thunk'}
for k,v in TSYM.items(): ent[k]=[v]
cols=['key','entry','calls','collects','suspends','ctx_writes','may_exit','raises','fallback','unrepr','footprint','int_system_limit','sf_class','src','notes']
rows=sorted(R, key=lambda k:(k.startswith('thunk:'),-calls.get(k,0)))
w=csv.writer(open('rt-rows.tsv','w'),delimiter='\t',lineterminator='\n')
w.writerow(cols)
for k in rows:
    c,s,cw,me,ra,un,fp,isl,src,notes=R[k]
    key=k if k.startswith(('prim:','thunk:')) else f'bif:{k}'
    w.writerow([key,','.join(sorted(set(ent.get(k,['-' if k.startswith('thunk:') else '?'])))),calls.get(k,0),c,s,cw,me,ra,0,un,fp,isl,cls.get(k,'-'),src,notes])
print(len(rows),'rows')
