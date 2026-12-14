import json,gzip,re,collections,sys
exec(open('cg.py').read())
names=G['funcs']; sig={k:tuple(v) for k,v in G['sig'].items()}
P={n:v0(n) for n in set(names)|set(sig)}
def bpath(n):
    p=P.get(n) or v0(n)
    if 'beamrt' in p: return '::'.join(p[p.index('beamrt')+1:])
    return '::'.join(p)
taken=set(G['taken']); glob=G['globals']
by_sig=collections.defaultdict(list)
for t in taken:
    if t in sig: by_sig[sig[t]].append(t)
adj=collections.defaultdict(set)
for f,cs in G['calls'].items(): adj[f].update(cs)
for f,refs in G['extargs'].items():
    for r in refs:
        if r in sig: adj[f].add(r)
        for r2 in glob.get(r,[]):
            if r2 in sig: adj[f].add(r2)
# vtable slots: offset -> functions; fn pointers taken outside vtables
slot=collections.defaultdict(set); invt=set()
for g,lay in G['vtables'].items():
    for off,fn in lay:
        slot[off].add(fn); invt.add(fn)
fnptr=set(G['taken_body'])|{r for g,refs in glob.items() if g not in G['vtables'] for r in refs}
fnptr_sig=collections.defaultdict(list)
for t in fnptr:
    if t in sig: fnptr_sig[sig[t]].append(t)
vt_methods={g:' '.join(fn for off,fn in lay if off>=24) for g,lay in G['vtables'].items()}
def trait_vtables(f):
    # the trait of the dyn values an indirect site works on, from its enclosing function
    for key,meth in (('3Any','type_id'),('6FnOnce','call_once'),('5FnMut','call_mut'),('2Fn','call')):
        if key in f: return [g for g,ms in vt_methods.items() if meth in ms]
    return None
# Curated resolutions of indirect sites the generic rules over-approximate. Each entry: the
# enclosing function's beamrt path -> predicate on candidate target paths (documented reason).
RULES={
    # OffHeapHeader::destroy: the destructor stored in an off-heap object's header.
    'heap::offheap_decref': lambda p: p.endswith('::destroy') or p.endswith('destroy_resource'),
}
INDIRECT_EDGES=0
UNRESOLVED=collections.defaultdict(list)
for f,sites in G['indirect'].items():
    for s in sites:
        ret,n,off=s[0],s[1],s[2]
        kind=s[3] if len(s)>3 else 'other'
        rule=RULES.get(bpath(f))
        if rule is not None:
            tg=[t for t in fnptr if t in sig and rule(bpath(t))]
            for t in tg: adj[f].add(t); INDIRECT_EDGES+=1
            continue
        if kind=='param':
            continue  # a parameter fn pointer: covered by the callers' edges to the functions they pass
        if off is None:
            tg=by_sig.get((ret,n),[])
        else:
            tv=trait_vtables(f)
            if tv is None:
                tg=[t for t in slot.get(off,()) if sig.get(t,(ret,n))==(ret,n)]
            else:
                tg=[fn for g in tv for o,fn in G['vtables'][g] if o==off and sig.get(fn,(ret,n))==(ret,n)]
            if not tg: tg=fnptr_sig.get((ret,n),[]); UNRESOLVED[f].append(tuple(s))
        for t in tg: adj[f].add(t); INDIRECT_EDGES+=1
