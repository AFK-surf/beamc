import sys,os,re,hashlib,json
mode,repo=sys.argv[1],sys.argv[2]
src=open(os.path.join(repo,"scripts/headline/proved.py")).read()
ns={}
for name in ["CLOSURE_LEAN","CLOSURE_SHA256"]:
    m=re.search(r'^%s = (r?""".*?"""|"[^"]*")'%name,src,re.S|re.M); ns[name]=eval(m.group(1))
if mode=="write":
    m=re.search(r'^def extracted_modules\(repo\):.*?(?=^\S)',src,re.S|re.M); exec("import os\n"+m.group(0),ns)
    lean=("import BeamcProofs.Top.General\n"+ns["CLOSURE_LEAN"].replace("`ROOT","`BeamcProofs.Top.General.Stmt.endToEnd").replace("#[EXTRACTED]","#["+", ".join("`"+x for x in ns["extracted_modules"](repo))+"]"))
    open(os.path.join(repo,"proofs","FcrClosure.lean"),"w").write(lean)
else:
    out=open(sys.argv[3]).read()
    cl=sorted(l for l in out.splitlines() if l.startswith("CLOSURE "))
    sha=hashlib.sha256("\n".join(cl).encode()).hexdigest()
    print("closure",len(cl),sha,"PINNED" if sha==ns["CLOSURE_SHA256"] else "pin "+ns["CLOSURE_SHA256"])
    for e in [l for l in out.splitlines() if "error" in l][:5]: print(e[:300])
    json.dump([[l.split(" ",2)[1].strip('"'),hashlib.sha256(l.encode()).hexdigest()] for l in cl],open(sys.argv[4],"w"))
    for l in cl:
        n=l.split(" ",2)[1]
        if "f0Builtins" in n or "oadNif" in n or "loadnif" in n: print(l[:400])
