# Build a conservative call graph from an LLVM IR (.ll) file.
import re,sys,json,collections
path=sys.argv[1]; out=sys.argv[2]
DEF=re.compile(r'^define\s+(.*?)\s*@("?[^\s(]+"?)\((.*)$')
CALL=re.compile(r'\b(?:call|invoke|tail call|musttail call)\b\s+(.*?)\s*(@"?[\w.$]+"?|%[\w.$]+)\(')
GREF=re.compile(r'@("?[\w.$]+"?)')
funcs={}     # name -> idx
sig={}       # name -> (ret, nparams)
calls=collections.defaultdict(set)
indirect=collections.defaultdict(list)  # fn -> [(ret,nparams)]
extargs=collections.defaultdict(set)    # fn -> refs passed to calls (callbacks)
taken=set()
globals_init={}  # global -> refs
vtables={}
params_names=set()
cur=None
GEP=re.compile(r'^\s*(%[\w.$]+) = getelementptr inbounds (?:i8|nuw i8), ptr (%[\w.$]+), i64 (\d+)')
LOAD=re.compile(r'^\s*(%[\w.$]+) = load ptr, ptr (%[\w.$]+)')
geps={}; loads={}
def nparams(s):
    d=0;n=0;cnt=0;tok=False
    for ch in s:
        if ch in '({[<': d+=1
        elif ch in ')}]>':
            if d==0: break
            d-=1
        elif ch==',' and d==0: cnt+=1
        tok=True
    return 0 if not s.strip() or s.strip().startswith(')') else cnt+1
def rettype(pre):
    toks=pre.split()
    # strip linkage/attrs
    skip={'internal','private','dso_local','hidden','unnamed_addr','noundef','zeroext','signext','fastcc','coldcc','ccc','weak','linkonce_odr','weak_odr','available_externally','local_unnamed_addr','noalias','nonnull','dllexport','protected','default','inreg','swiftcc','x86_64_sysvcc','preserve_mostcc'}
    t=[x for x in toks if x not in skip and not x.startswith('align') and not x.startswith('dereferenceable') and not x.startswith('range(')]
    return ' '.join(t)
for line in open(path,errors='replace'):
    if line.startswith('define '):
        geps={}; loads={}
        m=DEF.match(line)
        params_names=set(re.findall(r'(%[\w.$]+)[,)]', m.group(3))) if m else set()
        if m:
            cur=m.group(2).strip('"'); funcs.setdefault(cur,len(funcs))
            sig[cur]=(rettype(m.group(1)), nparams(m.group(3)))
        continue
    if cur is None:
        if line.startswith('@') and '=' in line:
            g=line.split('=',1)[0].strip()[1:].strip('"')
            rhs=line.split('=',1)[1]
            refs=[r.strip('"') for r in GREF.findall(rhs)]
            globals_init[g]=refs
            if 'vtable' in g:
                lay=[]; off=0
                for item in re.finditer(r'ptr (@"?[\w.$]+"?|null)|\[(\d+) x i8\] (?:c"[^"]*"|zeroinitializer|undef)',rhs):
                    if item.group(1):
                        if item.group(1)!='null': lay.append((off,item.group(1)[1:].strip('"')))
                        off+=8
                    else: off+=int(item.group(2))
                vtables[g]=lay
        elif line.startswith('declare '):
            m=re.match(r'^declare\s+(.*?)\s*@("?[^\s(]+"?)\((.*)$',line)
            if m: sig.setdefault(m.group(2).strip('"'),(rettype(m.group(1)),nparams(m.group(3))))
        continue
    if line.startswith('}'):
        cur=None; continue
    gm=GEP.match(line)
    if gm: geps[gm.group(1)]=int(gm.group(3))
    lm=LOAD.match(line)
    if lm: loads[lm.group(1)]=lm.group(2)
    m=CALL.search(line)
    if m:
        callee=m.group(2)
        args=line[m.end():]
        if callee.startswith('@'):
            c=callee[1:].strip('"'); calls[cur].add(c)
            for r in GREF.findall(args): extargs[cur].add(r.strip('"'))
        else:
            # indirect: function type is in group1 (ret type), count args
            src=loads.get(callee)
            off=geps.get(src) if src is not None else None
            if src is not None and off is None and src not in geps: off=0 if src.startswith('%') else None
            kind='param' if callee in params_names else ('load' if src is not None else 'other')
            base_global=src if (src is not None and src.startswith('@')) else None
            indirect[cur].append((rettype(m.group(1)), nparams(args), off if src is not None else None, kind))
            for r in GREF.findall(args): extargs[cur].add(r.strip('"'))
        continue
    for r in GREF.findall(line): taken.add(r.strip('"'))
taken_body=set(taken)
# globals referenced from functions or other globals: their initializer refs are address-taken
for g,refs in globals_init.items():
    for r in refs: taken.add(r)
json.dump({'funcs':list(funcs),'sig':sig,'calls':{k:sorted(v) for k,v in calls.items()},'indirect':{k:v for k,v in indirect.items()},'extargs':{k:sorted(v) for k,v in extargs.items()},'taken':sorted(taken),'taken_body':sorted(taken_body),'globals':globals_init,'vtables':vtables},open(out,'w'))
print(len(funcs),'functions',sum(len(v) for v in calls.values()),'direct calls',sum(len(v) for v in indirect.values()),'indirect sites',len(taken),'taken')
