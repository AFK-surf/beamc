# Per-BIF reachability of the rt-rows sinks (direct calls only, and with indirect resolution).
import sys,json,collections,os,re
exec(open('sinks.py').read())
src=open('extract.py').read().replace("ROOT='../beamc-ro'","ROOT='../..'")
exec(src.split("KW={")[0])
_ALLP={n:bpath(n) for n in allf}
def ex(*paths):
    out=exact(set(paths))
    for n,bp in _ALLP.items():
        if n.startswith('_RI') and any(bp==q or bp.startswith(q+'::') for q in paths): out.add(n)
    return out
NEW={
 'trap': ex('bif::set_trap'),
 'wait': ex('process_request::wait_for','bif::b_suspend_process1','exports::hibernate_wait'),
 'hibernate': ex('exports::hibernate'),
 'collect': ex('gc::collect'),
 'exit_self': ex('scheduler::exit_helper','scheduler::die_now'),
 'yield_now': ex('process::Process::yield_now'),
 'mailbox_self': ex('scheduler::fetch_signals','scheduler::recv_remove','process::Process::enqueue_msg','scheduler::try_deliver_self_direct'),
 'atom_new': ex('atom::try_intern','atom::intern'),
 'ets': set(n for n in allf if '/ets/' in n or bpath(n).startswith('ets::')),
}
# port wait is a method: match by path suffix
NEW['wait'] |= set(n for n in allf if bpath(n).endswith('::wait') and bpath(n).startswith('port::'))
SK={**SINKN, **NEW}
direct=collections.defaultdict(set)
for f,cs in G['calls'].items(): direct[f].update(cs)
for a,b in CUT:
    for x in ex(a):
        for y in ex(b): direct[x].discard(y)
def reach(rs,g):
    seen=set(rs); st=list(rs); par={r:None for r in rs}
    while st:
        x=st.pop()
        for y in g.get(x,()):
            if y not in seen: seen.add(y); par[y]=x; st.append(y)
    return seen,par
def chain(par,n):
    out=[]
    while n is not None: out.append(bpath(n)); n=par[n]
    return ' <- '.join(out[:6])
rows=[l.rstrip('\n').split('\t') for l in open(sys.argv[1])][1:]
rows.sort(key=lambda r:-int(r[2]))
res={}
for r in rows[:int(sys.argv[2])]:
    m,fa=r[1].split(':',1); f,a=fa.rsplit('/',1)
    if (m,f,int(a)) not in reg: res[r[1]]={'err':'not a registered BIF body (dispatched in exports.rs)'}; continue
    path,where=reg[(m,f,int(a))]
    p=path.replace('crate::','').split('::')
    if len(p)==1: p=['bif']+p
    roots=ex('::'.join(p))
    if not roots: res[r[1]]={'err':'unresolved '+'::'.join(p)}; continue
    dset,dpar=reach(roots,direct); fset,fpar=reach(roots,adj)
    o={}
    for k,v in SK.items():
        dh=v&dset; fh=v&fset
        if dh: o[k]='direct: '+chain(dpar,sorted(dh)[0])
        elif fh: o[k]='indirect-only: '+chain(fpar,sorted(fh)[0])
    res[r[1]]=o
json.dump(res,open('rows-reach.json','w'),indent=1)
for k,v in res.items():
    if 'err' in v: print(k,v); continue
    print('##',k)
    for a,b in v.items():
        if b.startswith('direct'): print('   ',a,':',b)
