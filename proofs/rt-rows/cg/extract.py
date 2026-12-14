import re,os,sys,glob,collections,json
ROOT='../beamc-ro'
RT=f'{ROOT}/crates/beamrt/src'
reg={}  # (m,f,a) -> (path, file:line)
def add(m,f,a,path,where):
    reg.setdefault((m,f,int(a)),(path,where))
A=re.compile(r'"([a-z_0-9]+)":"([^"]+)"/([0-9]+)\s*=>\s*([A-Za-z_$][A-Za-z_:0-9$]*)')
files=glob.glob(f'{RT}/**/*.rs',recursive=True)+[f'{ROOT}/crates/beamc-core/src/abi_names/bif_family.rs']
for fn in files:
    s=open(fn).read()
    for mm in A.finditer(s):
        line=s.count('\n',0,mm.start())+1
        add(mm.group(1),mm.group(2),mm.group(3),mm.group(4).replace('$runtime::','crate::'),f'{os.path.relpath(fn,ROOT)}:{line}')
    # bif_family! blocks
    for bm in re.finditer(r'bif_family!\("[^"]+",\s*\w+,\s*"([a-z_0-9]+)"[^;]*;(.*?)\);',s,re.S):
        mod=bm.group(1)
        for em in re.finditer(r'"([^"]+)"\s*/\s*([0-9]+)\s*=>\s*([A-Za-z_][A-Za-z_:0-9]*)',bm.group(2)):
            line=s.count('\n',0,bm.start(2)+em.start())+1
            add(mod,em.group(1),em.group(2),em.group(3),f'{os.path.relpath(fn,ROOT)}:{line}')
    if fn.endswith('re/mod.rs'):
        for em in re.finditer(r'entry\("([^"]+)",\s*([0-9]+),\s*([A-Za-z_][A-Za-z_0-9]*)\)',s):
            line=s.count('\n',0,em.start())+1
            add('re',em.group(1),em.group(2),'crate::re::'+em.group(3),f'{os.path.relpath(fn,ROOT)}:{line}')
# function index
fidx=collections.defaultdict(list)
for fn in glob.glob(f'{RT}/**/*.rs',recursive=True):
    s=open(fn).read()
    for mm in re.finditer(r'(?:pub(?:\([a-z]+\))?\s+)?(?:unsafe\s+)?(?:extern\s+"C"\s+)?fn\s+([A-Za-z_][A-Za-z_0-9]*)\s*(?:<[^>]*>)?\s*\(',s):
        fidx[mm.group(1)].append((fn,mm.start()))
def modfile(path):
    parts=path.split('::')
    if parts[0]=='crate': parts=parts[1:]
    return parts[:-1],parts[-1]
def body(fn,pos):
    s=open(fn).read(); i=s.index('{',pos); d=0
    for j in range(i,len(s)):
        if s[j]=='{': d+=1
        elif s[j]=='}':
            d-=1
            if d==0: return s[i:j+1], s.count('\n',0,pos)+1
    return s[i:],0
def resolve(path):
    mods,name=modfile(path)
    cands=fidx.get(name,[])
    if not cands: return None
    if mods:
        want='/'.join(mods)
        best=[c for c in cands if want in os.path.relpath(c[0],RT).replace('.rs','').replace('/mod','')]
        if best: cands=best
    else:
        best=[c for c in cands if c[0].endswith('/bif.rs')]
        if best: cands=best
    return cands[0]
KW={
 'raise':r'Err\(|Exc::|\bbadarg\b|\?\s*;|\)\?',
 'alloc':r'make_tuple|make_list|make_cons|make_binary|make_refc|make_map|make_big|alloc|HeapFrag|heap::|new_binary|make_float|make_sub|bignum|Bignum|make_boxed|copy_term',
 'trap':r'set_trap\(',
 'reds':r'reds|bump_reductions|ELEMS_PER_RED|consume_timeslice',
 'world':r'ets::|Ets|crate::port|std::fs|std::env|libc::|SystemTime|Instant|monotonic|persistent|stdout|stderr|write_all|os_|atom::intern|atom_table|ATOM|clock|time::|env::',
 'signal':r'send|link\b|link\(|monitor|register|spawn|exit_signal|deliver|enqueue_signal|signal_queue',
 'reenter':r'apply|call_fun|invoke|ApplyMfa|resume_mfa|dlopen|nif',
 'procstate':r'p\.flags|trap_exit|dictionary|\.dict\b|pdict|priority|hibernate|process_flag|set_flag|p\.group_leader|error_handler',
}
rows=[l.rstrip('\n').split('\t') for l in open('../uploads/2026-12-13T21-07-11-bif-table.tsv')][1:]
EXTRA=['maps:to_list/1','erlang:list_to_integer/1','erlang:list_to_integer/2','erlang:atom_to_binary/1','erlang:binary_to_integer/1','erlang:binary_to_integer/2','erlang:binary_to_existing_atom/1']
rows=rows+[[x,'beamc_bif','0','0','0','0','0','0'] for x in EXTRA]
out=[]
for r in rows:
    pass
    m,fa=r[0].split(':',1); f,a=fa.rsplit('/',1); a=int(a)
    key=(m,f,a)
    if key not in reg:
        out.append(dict(mfa=r[0],modules=int(r[7]),callsites=int(r[3]),impl='(unregistered)',where='',scan='')); continue
    path,where=reg[key]
    res=resolve(path)
    if not res:
        out.append(dict(mfa=r[0],modules=int(r[7]),callsites=int(r[3]),impl=path,where=where,scan='?unresolved')); continue
    b,ln=body(*res)
    flags=[k for k,p in KW.items() if re.search(p,b)]
    # set_trap through callees, two levels deep (same crate, by name)
    if 'trap' not in flags:
        seen=set(); frontier=[b]
        for depth in range(2):
            nxt=[]
            for bb in frontier:
                for cm in set(re.findall(r'\b([a-z_][a-z_0-9]*)\s*\(',bb)):
                    if cm in seen or cm in ('if','match','while','for','Some','Ok','Err','return'): continue
                    seen.add(cm)
                    if len(fidx.get(cm,[]))!=1: continue
                    for c2 in fidx.get(cm,[]):
                        try: b2,_=body(*c2)
                        except Exception: continue
                        if len(b2)>40000: continue
                        if re.search(r'set_trap\(',b2): flags.append('trap(callee:'+cm+')'); break
                        nxt.append(b2)
                    if any(f.startswith('trap') for f in flags): break
                if any(f.startswith('trap') for f in flags): break
            if any(f.startswith('trap') for f in flags): break
            frontier=nxt
    out.append(dict(mfa=r[0],modules=int(r[7]),callsites=int(r[3]),impl=f'{path} ({os.path.relpath(res[0],ROOT)}:{ln})',where=where,scan=','.join(flags),blen=b.count('\n')))
json.dump(out,open('scan.json','w'),indent=0)
c=collections.Counter('unreg' if o['impl']=='(unregistered)' else ('unres' if o['scan']=='?unresolved' else 'ok') for o in out)
print(c)
for o in out:
    if o['impl']=='(unregistered)' or o['scan']=='?unresolved': print(o['mfa'],o['impl'])
