import re,sys
m=sys.argv[1]
if m!='base':
    p='crates/beamc-core/src/mach_verify/linear/table.rs'; t=open(p).read(); n=0
    for k in ('BifAdd','BifSub'):
        i=t.index('RtEntry { key: NativeThunk::'+k); j=t.index('admitted: false',i); assert j-i<250
        t=t[:j]+'admitted: true'+t[j+15:]
    open(p,'w').write(t)
if m=='eqonly':
    p='crates/beamc-core/src/mach_verify/segprod.rs'; t=open(p).read()
    a='(eq_target(&ops[i + 1]) == NONE && ne_target(&ops[i + 1]) == NONE)'; assert t.count(a)==1
    open(p,'w').write(t.replace(a,'eq_target(&ops[i + 1]) == NONE'))
