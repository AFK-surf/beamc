"""Cases for spec_fuzz `inlineBif`: the bif_answers.txt answers of the 16 inline BIFs, of + - * and
of map_size, is_map_key, round, ceil, floor plus
success and error edge cases, each evaluated by OTP (ibev.erl).
usage: inlinebif_gen.py <bif_answers.txt> <OTP root> <out dir>  (writes cases.tsv, expect.tsv)"""
import sys, os, subprocess, glob
ANS, ERL, OUT = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3]
# The expectations are OTP 29.1.2's: refuse any other release.
vers = [open(f).read().strip() for f in glob.glob(os.path.join(ERL, 'releases', '*', 'OTP_VERSION'))]
if vers != ['29.1.2']:
    print(f"{ERL}: OTP_VERSION is {vers or 'missing'}, need 29.1.2", file=sys.stderr); sys.exit(2)
os.makedirs(OUT, exist_ok=True); os.chdir(OUT)
ARITY = {'element':2,'tuple_size':1,'hd':1,'tl':1,'byte_size':1,'bit_size':1,'trunc':1,
         'rem':2,'div':2,'band':2,'bor':2,'bxor':2,'bsl':2,'bsr':2,'bnot':1,'+':2,'-':2,'*':2,
         'map_size':1,'is_map_key':2,'round':1,'ceil':1,'floor':1}
cases = []   # (name, argtext, expected)
for l in open(ANS):
    if l.startswith('#') or not l.strip(): continue
    lhs, rhs = l.rstrip('\n').split(' | ', 1); f = lhs.split()
    m, n, a = bytes.fromhex(f[2]).decode(), bytes.fromhex(f[3]).decode(), int(f[4])
    if (m == 'erlang' and ARITY.get(n) == a) or (m == 'math' and n == 'sqrt' and a == 1):
        cases.append(('R', n, ' '.join(f[5:]), rhs))
ints = [0,1,-1,2,-2,7,-7,63,64,-64,2**27-1,-2**27,2**59-1,-2**59,2**59,-2**59-1,2**63-1,-2**63,
        2**63,-2**63-1,2**64,-2**64,2**64+1,3**50,-3**50,(1<<200)-1,-(1<<200)]
shifts = [0,1,-1,31,32,63,64,65,-63,-64,-65,127,-127,200,-200,1<<20,-(1<<20),1<<32,-(1<<32),
          1<<62,-(1<<62),1<<64,-(1<<64),4194240,-4194240,4194239,-4194239]
others = ['1.0','-0.0','foo','[]','{}','<<>>','[1|2]','{a,b,c}','<<1:3>>','<<1,2,3>>','1.5',
          '-2.5','1.0e300','-1.0e300','4.5e15','2.5e-320','-4.0','16.0','0.0',
          str(2**1100), str(-2**1100), str(2**1023), '[a,b]']
gen = []
for op in ['band','bor','bxor','div','rem']:
    gen += [(op, [str(x), str(y)]) for x in ints for y in ints]
for op in ['bsl','bsr']:
    # A left shift by 2^20 builds a ~315 KB integer: keep it to x in {0, 1}.
    big = lambda x, k: x not in (0, 1) and (k if op == 'bsl' else -k) >= 1<<20
    gen += [(op, [str(x), str(k)]) for x in ints for k in shifts if not big(x, k)]
    gen += [(op, ['1', str(k)]) for k in [4194240, 4194241, 1<<64]] if op == 'bsl' else [(op, ['-1', str(-k)]) for k in [4194240, 1<<64]]
    gen += [(op, [str(x), str(k if op == 'bsr' else -k)]) for x in [1, -1, 5, -5, 2**200] for k in [1<<40, 4194240, 1<<64]]
    # The last shift amount below the 4194240 bound: 0 and ±1 fit, ±2 overflow (system_limit from
    # intFits, not from the bound on the shift amount).
    gen += [(op, [str(x), str(4194239 if op == 'bsl' else -4194239)]) for x in [0, 1, -1, 2, -2]]
gen += [('bnot', [str(x)]) for x in ints]
vals = [str(x) for x in ints] + others
# erlang:'+'/2, '-'/2, '*'/2 as calls: integers around the fixnum, 64-bit and bignum limits, mixed
# integer / float operands, non-finite results, integers without a double, and the size limit.
for op in ['+','-','*']:
    gen += [(op, [str(x), str(y)]) for x in ints for y in ints]
    gen += [(op, [x, y]) for x in others for y in others]
    gen += [(op, a) for x in ints for o in others for a in ([str(x), o], [o, str(x)])]
# The size limit: 2^4194240 - 1 is the largest integer term (Spec.intFits). {'2^',K,D} is 2^K + D (ibev.erl).
top, half, last = "{'2^',4194240,-1}", "{'2^',2097120,0}", "{'2^',4194239,0}"
for op, a in [('+', [top, '0']), ('+', [top, '1']), ('+', ['1', top]), ('+', [last, last]), ('+', [top, '-1']),
              ('-', [top, '-1']), ('-', ['0', top]), ('-', ['-1', top]), ('-', [top, top]),
              ('*', [half, half]), ('*', [half, "{'2^',2097119,0}"]), ('*', [last, '2']), ('*', [last, '-2']),
              ('*', [last, '-1']), ('*', ['0', top]), ('+', [last, '1.0']), ('-', ['1.0', last]), ('*', [last, 'foo'])]:
    gen.append((op, a))
for op in ['band','bor','bxor','bsl','bsr','div','rem']:
    for o in others: gen += [(op, ['1', o]), (op, [o, '1'])]
for op in ['bnot','tuple_size','hd','tl','byte_size','bit_size','trunc','sqrt']:
    gen += [(op, [v]) for v in vals]
# round / ceil / floor: halves, the neighbours of a half and of an integer, the 2^52 .. 2^53 range where the
# fraction bits run out, the fixnum and 64-bit limits, subnormals and the largest double; both signs.
halves = ['0.5','0.49999999999999994','0.5000000000000001','1.5','2.5','0.9999999999999999','1.0000000000000002',
          '4503599627370495.5','4503599627370496.0','4503599627370497.0','2251799813685247.75','2251799813685248.5',
          '9007199254740991.0','9007199254740992.0','576460752303423487.0','576460752303423488.0',
          '9223372036854774784.0','9223372036854775808.0','18446744073709551616.0','5.0e-324','2.2250738585072014e-308',
          '2.225073858507201e-308','1.7976931348623157e308','123456789.5','1.0e22']
maps = ['#{}','#{a=>1}','#{1=>a}','#{1.0=>a}','#{1=>a,1.0=>b}','#{[]=>x,{}=>y}','#{{a,[1]}=>1,<<1:3>>=>2}',
        '#{#{a=>1}=>b}','#{0.0=>p}','#{-0.0=>n}','#{0.0=>p,-0.0=>n}','#{%d=>big}' % 2**200,
        '#{' + ','.join('%d=>%d' % (i, i) for i in range(40)) + '}']
keys = ['a','b','1','1.0','0.0','-0.0','0','39','40','[]','{}','{a,[1]}','{a,[1.0]}','<<1:3>>','<<1:4>>','#{a=>1}',
        '#{a=>1.0}', str(2**200), str(2**200 + 1)]
for op in ['round','ceil','floor']:
    gen += [(op, [v]) for v in vals + halves + ['-' + h for h in halves] + ['#{}']]
gen += [('map_size', [v]) for v in vals + maps]
gen += [('is_map_key', [k, m]) for k in keys for m in maps + others]
for i in ['0','1','2','3','4','-1',str(2**64),'1.0','a']:
    for t in ['{}','{a}','{a,b,c}','{1,{2},[3]}','[a]','foo','<<1>>']:
        gen.append(('element', [i, t]))
open('in.terms', 'w').write(''.join("{'%s',[%s]}.\n" % (op, ','.join(a)) for op, a in gen))
subprocess.run([ERL + '/bin/erlc', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ibev.erl')], check=True)
r = subprocess.run([ERL + '/bin/erl', '-noshell', '-pa', '.', '-run', 'ibev', 'main', 'in.terms', '-s', 'init', 'stop'],
                   capture_output=True, text=True, check=True).stdout.splitlines()
assert len(r) == len(gen), (len(r), len(gen))
# argument text in sfterm syntax: evaluate each argument as itself
args = subprocess.run([ERL + '/bin/erl', '-noshell', '-pa', '.', '-eval',
    "{ok,Ts}=file:consult(\"in.terms\"), [io:put_chars([lists:join(\" \", [element(2, ibev:r(id, [X])) || X <- A]), $\\n]) || {_, A} <- Ts], halt().".replace('element(2, ibev:r(id, [X]))', 'ibev:enc(X)')],
    capture_output=True, text=True, check=True).stdout.splitlines()
assert len(args) == len(gen)
for (op, _), a, res in zip(gen, args, r): cases.append(('G', op, a, res))
with open('cases.tsv', 'w') as c, open('expect.tsv', 'w') as e:
    for i, (src, op, a, res) in enumerate(cases):
        c.write(f"{src}{i}\tinlineBif {op}\t{a}\n"); e.write(f"{src}{i}\t{res}\n")
print(len(cases), 'cases', sum(1 for x in cases if x[0] == 'R'), 'recorded')
