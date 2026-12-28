module

public import Review.BinaryProductProof.LongInduction
public import Review.BinaryProductProof.ModelTransport

@[expose] public section

/-! # A terminal restriction above the four-term product -/

noncomputable section
namespace SignProjection.Split

open Finset Length
open scoped Classical

def C (h : ℕ) := 3 * 2^(h-2)

def u (h : ℕ) := max 1 (h/2-2)

def L (h : ℕ) := 2^(u h-1)

def K (h : ℕ) := scale (u h)

def B (h : ℕ) := width h (u h)

structure Above (S : System) (h : ℕ) : Prop where
  size : 5 ≤ h
  rank : S.rank ≤ h+1
  large : h+2 ≤ S.b
  order : S.b ≤ S.a
  product : (h+2)*C h < S.a*S.b

structure Trace (S T : System) where
  row : T.I → S.I
  col : S.B → T.B
  onto : Function.Surjective col
  table : ∀ i f, (col f).val i = f.val (row i)

structure Terminal (S T : System) (h k : ℕ) : Prop where
  pos : 1 ≤ k
  base : 5 ≤ T.rank
  size : T.rank + k = h+1
  width : T.b = T.rank
  loss : S.a ≤ T.a + k * L h
  lift : S.b ≤ T.b * 2^k

structure Dense (S T : System) (h k : ℕ) : Prop extends Terminal S T h k where
  rows : 3*2^T.rank < 8*T.a
  cols : 3*(T.rank+1)*2^k < 4*S.b
  bound : 2*(S.a-T.a)*S.b ≤ C h

variable {S T : System} {h k : ℕ}

def Trace.X (p : Trace S T) := univ.image fun i : T.I => rowEval S.B (p.row i)

abbrev Basis (p : Trace S T) := Complement p.X (SignProjection.rows S.B)

def Trace.group (p : Trace S T) (c : T.B) := univ.filter fun f : S.B => p.col f = c

def fibre {p : Trace S T} (E : Basis p) (c : T.B) :=
  (p.group c).image (rowEval E.U)

def Rich {p : Trace S T} (E : Basis p) (c : T.B) :=
  3*#(cube E.U) < 4*#(fibre E c)

def Changes (p : Trace S T) (c : T.B) (g : S.B → ℝ) :=
  ∃ f f' : S.B, p.col f = c ∧ p.col f' = c ∧ g f ≠ g f'

def Oriented (p : Trace S T) (i : S.I) (g : S.B → ℝ) (s : ℝ) :=
  ∀ f f' : S.B, p.col f = p.col f' →
    f.val i - f'.val i = s*(g f - g f')

def Flat (p : Trace S T) (i : S.I) :=
  ∀ f f' : S.B, p.col f = p.col f' → f.val i = f'.val i

end SignProjection.Split
