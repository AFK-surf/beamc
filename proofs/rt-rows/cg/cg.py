import json,gzip,re,collections
G=json.load(gzip.open('graph.json.gz'))
def v0(name):
    s=re.sub(r'(?<=C)s[0-9A-Za-z]*_','',name); out=[]; i=0
    if s.startswith('_R'):
        while i<len(s):
            m=re.compile(r'(\d+)').match(s,i)
            if m:
                n=int(m.group(1)); j=m.end()
                if j<len(s) and s[j]=='_': j+=1
                ident=s[j:j+n]
                if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',ident or '-'): out.append(ident); i=j+n; continue
                i=m.end()
            else: i+=1
        return out
    if s.startswith('_ZN'):
        i=3
        while i<len(s) and s[i].isdigit():
            m=re.compile(r'(\d+)').match(s,i); n=int(m.group(1)); j=m.end(); out.append(s[j:j+n]); i=j+n
        return out
    return [s]
