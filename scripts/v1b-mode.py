import subprocess,sys
m=sys.argv[1].split('+')
if 'adm' in m:
    p='crates/beamc-core/src/mach_verify/linear/table.rs'; t=open(p).read()
    for k in ('BifAdd','BifSub'):
        i=t.index('RtEntry { key: NativeThunk::'+k); j=t.index('admitted: false',i); assert j-i<250
        t=t[:j]+'admitted: true'+t[j+15:]
    open(p,'w').write(t)
for k in ('eqonly','direct'):
    if k in m: subprocess.run(['git','apply',f'scripts/v1b-{k}.patch'],check=True)
