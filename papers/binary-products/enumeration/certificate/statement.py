"""Write the statement files of ProductTableFive from those of ProductTables and the joint table."""
import os, pickle, re, json
H=os.path.dirname(os.path.abspath(__file__))
L=os.path.join(H,'../../../../Review/')
src=open(L+'ProductTables/Challenge.lean').read()
data,JT=pickle.load(open(os.environ['SCRATCH']+'/five.pickle','rb'))
def block(start):
    """A definition with its comment, up to the next empty line."""
    i=src.index(start); j=src.rfind('/--',0,i); j=i if '\n\n' in src[j:i] else j
    return src[j:src.index('\n\n',i)]
def wrap(items):
    out=[];line='  [ '
    for k,x in enumerate(items):
        x+=',' if k<len(items)-1 else ' ]'
        if len(line)+len(x)+1>100: out.append(line.rstrip()); line='    '
        line+=x+' '
    return '\n'.join(out+[line.rstrip()])
joint=wrap([f'({a},{b},{q},{v})' for (a,b,q),v in sorted(JT.items())])
imports='\n'.join(l for l in src.split('\n') if l.startswith('public import'))
doc='''/-! # The table `C₅` and the rank-six majorities

The numbers of basic zero-one matrices of rank five, for each size and with their refinement by
capacity. They are theorems here, not hypotheses. So the majority event at rank six needs no
assumption about a table. The definitions are those of `ProductTables`. -/'''
defs=[block('def Basic'),block('def capacity'),block('def C '),block('def J ')]
sign=[block('def IsSign'),'variable {m n : ℕ}',block('def types')]
tab=[block('def entry'),block('def table5').replace('as enumerated outside Lean: 157','with 157')]
jt='/-- The value at `(a,b,q)` of a table that lists `(a, b, q, value)`. -/\ndef value : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ\n  | [], _, _, _ => 0\n  | t::T, a, b, q => if t.1 = a ∧ t.2.1 = b ∧ t.2.2.1 = q then t.2.2.2 else value T a b q'
jt2='/-- `J₅` with 567 positive entries. -/\ndef joint5 : List (ℕ × ℕ × ℕ × ℕ) :=\n'+joint
ev=[block('def event'),block('def probability').replace('`six_threshold` and `seven_threshold`','`six_threshold`')]
rnd=[block('def rounded'),block('def crossing'),block('def lookup'),block('def exceptions6'),block('def gap6')]
S='SignProjection.Grow.Six.'; T='SignProjection.Spanning.Tables.'
thms=[
('joint_table','/-- The refinement of `C₅` by capacity, for all sizes. -/\ntheorem joint_table {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (q : ℕ) : J 5 a b q = value joint5 a b q',S+'joint_five ha hb q'),
('table','/-- The table `C₅`, for all sizes. -/\ntheorem table (i j : ℕ) : C 5 i j = entry table5 i j',S+'table_five i j'),
('positions','/-- The positions of the positive entries. -/\ntheorem positions (i j : ℕ) : C 5 i j ≠ 0 ↔ (i, j) ∈ stairs 5 [31, 23, 19, 17, 16, 13, 12]',S+'positions_five i j'),
('six_squares','/-- Rank six on squares, for every side. -/\ntheorem six_squares {m : ℕ} (hm : 7 ≤ m) :\n    1/2 < probability 6 m 0 ↔ m ≤ 10 ∨ (62 ≤ m ∧ m ≤ 93)',T+'small_squares5 '+S+'table_five hm'),
('six_threshold','/-- Rank six, for every side: the event is possible, and a strict majority occurs exactly from\none gap on. A tie could occur only at the gap just before. -/\ntheorem six_threshold {m : ℕ} (hm : 7 ≤ m) :\n    (∀ g, 0 < (event 6 m (m+g) fun _ => True).ncard) ∧\n    ∃ G, (∀ g, 1/2 < probability 6 m g ↔ G ≤ g) ∧ ∀ g, g+1 < G → probability 6 m g < 1/2','⟨'+T+'possible5 '+S+'table_five hm, '+T+'threshold5 '+S+'table_five hm⟩'),
('six_gaps','/-- Rank six, sides 7 to 406: the exact gap, which includes all exceptions, and no ties. -/\ntheorem six_gaps {m : ℕ} (hm : 7 ≤ m) (hm\' : m < 407)\n    (g : ℕ) : (1/2 < probability 6 m g ↔ gap6 m ≤ g) ∧ probability 6 m g ≠ 1/2',T+'exact5 '+S+'table_five hm hm\' g'),
]
def build(solution):
    def t(k):
        n,s,p=thms[k]
        return s+(' := by\n  set_option maxRecDepth 20000 in\n  exact '+p+f'\n\n#print axioms {n}' if solution else ' := by\n  sorry')
    imp=imports+('\npublic import Review.BinaryProductProof.GrowAnswer' if solution else '')
    parts=['module\n',imp,'','@[expose] public section','',doc,'','noncomputable section','namespace FiniteMath.Verification.ProductTableFive','','open Finset','open scoped Classical Nat','','/-! ## Basic matrices -/','']
    body=defs+['/-! ## The tables -/']+tab+[jt,jt2,t(0),t(1),block('def stairs'),t(2),'/-! ## The majority event -/']+sign+ev+rnd+[t(3),t(4),t(5)]
    return '\n'.join(parts)+'\n'+'\n\n'.join(body)+'\n\nend FiniteMath.Verification.ProductTableFive\n'
O=os.environ['SCRATCH']+'/out/Review/ProductTableFive/'
open(O+'Challenge.lean','w').write(build(False)); open(O+'Solution.lean','w').write(build(True))
c=json.load(open(L+'ProductTables/comparator.json'))
c['challenge_module']='Review.ProductTableFive.Challenge'; c['solution_module']='Review.ProductTableFive.Solution'
c['theorem_names']=['FiniteMath.Verification.ProductTableFive.'+n for n,_,_ in thms]
open(O+'comparator.json','w').write(json.dumps(c,indent=2)+'\n')
