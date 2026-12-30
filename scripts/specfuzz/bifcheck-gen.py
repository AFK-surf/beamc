"""Input for `proofs/SpecFuzz/BifCheck.lean`: the inline-BIF answers recorded by the
module-level differential, plus edge cases and non-integer operands evaluated by OTP.

usage: bifcheck-gen.py <bif_answers.txt> <OTP root (bin/erl)> <out dir>
Writes <out dir>/check.txt (about 16 MB: shifts by up to 2^20 bits), not committed.
"""
import sys, subprocess, os
ANS = os.path.abspath(sys.argv[1]); ERL = os.path.abspath(sys.argv[2]); OUT = sys.argv[3]
os.makedirs(OUT, exist_ok=True)
os.chdir(OUT)
BIN={'band','bor','bxor','bsl','bsr','div','rem'}; UN={'bnot'}
rec=[]
for l in open(ANS):
    if l.startswith('#'): continue
    lhs,rhs=l.rstrip('\n').split(' | ',1); f=lhs.split()
    n=bytes.fromhex(f[3]).decode(); a=int(f[4]); args=f[5:]
    if (n in BIN and a==2) or (n in UN and a==1):
        if all(x.startswith('I') for x in args):
            rec.append(('rec',n,[int(x[1:]) for x in args],rhs))
        else:
            rec.append(('recnonint',n,args,rhs))
# edge cases
vals=[0,1,-1,2,-2,7,-7,63,64,-64,2**27-1,-2**27,2**59-1,-2**59,2**59,-2**59-1,2**63-1,-2**63,2**63,-2**63-1,2**64,-2**64,2**64+1,3**50,-3**50,(1<<200)-1,-(1<<200)]
shifts=[0,1,-1,31,32,63,64,65,-63,-64,-65,127,-127,200,-200,1<<20,-(1<<20),(1<<32),-(1<<32),(1<<62),-(1<<62),1<<64,-(1<<64)]
gen=[]
for op in ['band','bor','bxor','div','rem']:
    for x in vals:
        for y in vals: gen.append((op,[x,y]))
for op in ['bsl','bsr']:
    for x in vals:
        for k in shifts: gen.append((op,[x,k]))
for x in vals: gen.append(('bnot',[x]))
# non-integer operands
others=['1.0','-0.0','foo','[]','{}','<<>>']
nonint=[]
for op in ['band','bor','bxor','bsl','bsr','div','rem']:
    for o in others: nonint.append((op,'1',o)); nonint.append((op,o,'1'))
for o in others: nonint.append(('bnot',o,None))
# evaluate with erl
lines=[]
for op,args in gen: lines.append("{'%s',[%s]}." % (op, ",".join(str(a) for a in args)))
for op,a,b in nonint: lines.append("{'%s',[%s]}." % (op, a if b is None else a+","+b))
open('in.terms','w').write("\n".join(lines)+"\n")
esc=r'''
main([F]) -> {ok,Ts}=file:consult(F), [io:format("~s~n",[r(O,A)]) || {O,A} <- Ts].
r(O,A) -> try apply(erlang,O,A) of V when is_integer(V) -> "V "++integer_to_list(V); V -> io_lib:format("V ~w",[V])
 catch C:R -> io_lib:format("X ~w ~w",[C,R]) end.
'''
open('ev.erl','w').write("-module(ev).\n-export([main/1]).\n"+esc)
subprocess.run([ERL+'/bin/erlc','ev.erl'],check=True)
out=subprocess.run([ERL+'/bin/erl','-noshell','-pa','.','-run','ev','main','in.terms','-s','init','stop'],capture_output=True,text=True,check=True).stdout.splitlines()
out=[o for o in out if o[:2] in ("V ","X ")]
assert len(out)==len(lines),(len(out),len(lines))
with open('check.txt','w') as w:
    for src,n,args,rhs in rec:
        if src=='rec': w.write("R %s %s | %s\n"%(n," ".join(map(str,args)),rhs))
        else: w.write("N %s %s | %s\n"%(n," ".join(args),rhs))
    for (op,args),o in zip(gen,out):
        w.write("G %s %s | %s\n"%(op," ".join(map(str,args)),o))
    for (op,a,b),o in zip(nonint,out[len(gen):]):
        w.write("N %s %s%s | %s\n"%(op,a,"" if b is None else " "+b,o))
print(len(rec),len(gen),len(nonint))
