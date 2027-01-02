"""Write the Lean data of the certificate: the generators, the masks, the representatives and the joint table."""
import pickle, os, sys, re
from math import factorial
from five import GENS, N, S
OUT=S+'out/Review/BinaryProductProof/'; LEAN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../Review/BinaryProductProof/')
CHUNK=25; PER=4
data,JT=pickle.load(open(S+'five.pickle','rb'))
FULL=(1<<N)-1
def deltas(name):
    if name[0]=='f': i=int(name[1]); return [(sum(1<<z for z in range(N) if not z>>i&1),1<<i)]
    if name[0]=='s': i,j=int(name[1]),int(name[2]); return [(sum(1<<z for z in range(N) if z>>i&1 and not z>>j&1),(1<<j)-(1<<i))]
    i=int(name[1]); return [(sum(1<<z for z in range(N) if z>>i&1 and not z>>j&1),1<<j) for j in range(5) if j!=i]
names=[f's{i}{j}' for i in range(5) for j in range(i+1,5)]+[f'f{i}' for i in range(5)]+[f'l{i}' for i in range(5)]
idx={n:k+1 for k,n in enumerate(names)}
def triple(K,s): return (FULL&~(K|K<<s),K,s)
def key12(f): return sum(x<<(12*i) for i,x in enumerate(f))
def generators():
    rows=['[('+'), ('.join(', '.join(map(str,triple(K,s))) for K,s in deltas(n))+')]' for n in names]
    return '/-- The exchanges of two of the first five coordinates, their sign changes, and the exchanges with the\nlast coordinate. -/\ndef generators : List (List (Nat × Nat × Nat)) :=\n  ['+',\n    '.join(rows)+']'
def masks():
    big=sum(d['mask']<<(32*i) for i,d in enumerate(data)); return '/-- The representatives, 32 bits for each. -/\ndef masks : Nat := '+hex(big)
def rep(i,d):
    ex='['+', '.join(f'({z}, {key12(f)})' for z,f in d['extras'])+']'
    # first the constant sign, then the top bit: five.py has bit m for basis form m, sign 5 constant
    ba='['+', '.join(f'({z}, {key12(f)})' for z,f in reversed(d['basis']))+']'
    mv=[]
    for t,w in d['moves']:
        v=0
        for g in reversed(w): v=v<<5|idx[g]
        mv.append(v<<11|t)
    col=d['col']
    return f"⟨{d['mask']}, {d['delta']}, {ex}, {ba}, {d['others']},\n      {mv},\n      {d['row']}, {col}⟩"
def wrap(s):
    out=[]
    for line in s.split('\n'):
        while len(line)>118:
            k=line.rfind(' ',0,118); 
            if k<10: break
            out.append(line[:k]); line='        '+line[k+1:]
        out.append(line)
    return '\n'.join(out)
if __name__=='__main__':
    s=open(LEAN+'GrowCheck.lean').read()  # written by hand around these two lists
    assert wrap(generators()) in s and masks() in s
    lists=[(f'{c//CHUNK:02}',c,data[c:c+CHUNK]) for c in range(0,len(data),CHUNK)]
    head=lambda t,imp: 'module\n\n'+'\n'.join('public import Review.BinaryProductProof.'+i for i in imp)+f'\n\n@[expose] public section\n\n/-! # {t} -/\n\nnoncomputable section\nnamespace SignProjection.Grow.Six\n\n'
    parts=[n for n,_,_ in lists]; files=[]
    for f in range(0,len(lists),PER):
        k=f'{f//PER:02}'; files.append('GrowPart'+k)
        body=head(f'Representatives of the completions at rank six, part {f//PER+1}',['GrowCheck'])
        for n,c,rs in lists[f:f+PER]:
            body+=f'set_option maxRecDepth 100000 in\ndef part{n} : List Rep :=\n  ['+wrap(',\n    '.join(rep(c+i,d) for i,d in enumerate(rs)))+f']\n\n'
            body+=f'theorem ok{n} : allOk {c} part{n} = true := by decide +kernel\n\n'
        open(OUT+f'GrowPart{k}.lean','w').write(body+'end SignProjection.Grow.Six\n')
    s=head('The recurrence of the numbers `L_a` at rank six',['GrowBank']+files)
    s+='def reps : List Rep :=\n  '+wrap(' ++ ('.join(f'part{n}' for n in parts)+')'*(len(parts)-1))+'\n\n'
    s+=f'theorem reps_length : reps.length = {len(data)} := by decide +kernel\n\n'
    s+='theorem reps_ok : allOk 0 reps = true :=\n  '+' <|\n  '.join(f'next_part (k := {len(rs)}) (by decide +kernel) ok{n}' for n,c,rs in lists[:-1])+f' ok{parts[-1]}\n\n'
    s+='theorem ledger : gather reps (blank 11) (fun t => balanced t reps 0) = true := by decide +kernel\n\nend SignProjection.Grow.Six\n'
    open(OUT+'GrowLedger.lean','w').write(s)
    s=head('The numbers `J_5(a,b,q)`',['GrowLedger'])
    s+='/-- `a`, `b`, `q` and `J_5(a,b,q)`. -/\ndef jointTable : List (Nat × Nat × Nat × Nat) :=\n'+wrap('  ['+', '.join(f'({a}, {b}, {q}, {v})' for (a,b,q),v in sorted(JT.items())))+']\n\n'
    s=s.replace('def jointTable','set_option maxRecDepth 100000 in\n/-- `a`, `b`, `q` and `J_5(a,b,q)`. -/\ndef jointTable').replace('/-- `a`, `b`, `q` and `J_5(a,b,q)`. -/\nset_option','set_option')
    s+='theorem jointTable_ok : entriesOk jointTable = true := by decide +kernel\n\n'
    s+='theorem cols_ok : shortCols reps = true := by decide +kernel\n\n'
    s+='/-- The sum over all representatives equals the sum of the entries. -/\ndef agree (q : Nat) : Bool :=\n  joint q reps 0 fun s => entries q jointTable 0 fun s\' => Nat.beq s s\'\n\n'
    s+='/-- The numbers from `q` on, `n` of them. -/\ndef agreeFrom : Nat → Nat → Bool\n  | 0, _ => true\n  | n+1, q => agree q && agreeFrom n (Nat.succ q)\n\n'
    for lo,hi in [(0,12),(12,20),(20,33)]:
        s+=f'theorem agree{lo} : agreeFrom {hi-lo} {lo} = true := by decide +kernel\n\n'
    s+='end SignProjection.Grow.Six\n'
    open(OUT+'GrowJoint.lean','w').write(s)
