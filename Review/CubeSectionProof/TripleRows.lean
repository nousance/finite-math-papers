module

public import Review.CubeSectionProof.Section127

@[expose] public section
/-!
# Variable blocks of shifts and one optional output
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

open Deletion

abbrev Control := Bool × Bool × Bool × Bool

def left (s : Control) := b s.2.2.1 - b s.1
def right (s : Control) := b s.2.2.2 - b s.2.1

abbrev Gate (m : Bool) (s : Control) := {_x : Unit //
  binary (b s.1+b s.2.1) ∧ binary (b s.1+(if m then right s else 0))}
abbrev Cell (u v : ℤ) := {x : Bool // binary (b x+u) ∧ binary (b x+v)}

abbrev Block (m : Bool) (i j h e z : ℕ) (s : Control) :=
  Gate m s × (Fin i → Cell (left s) 0) × (Fin j → Cell (right s) 0) ×
    (Fin h → Cell (left s-right s) 0) × (Fin e → Cell (left s) (right s)) × (Fin z → Bool)

abbrev Rows (m : Bool) (i j h e z : ℕ) := Σ s, Block m i j h e z s

def amount (m : Bool) (i j h e z : ℕ) :=
  3*2^(i+j+h+e+z) + 3*2^(j+z) + (if m then 1 else 3)*2^(i+z) + 2^(h+z)

def ways (u v : ℤ) := Fintype.card (Cell u v)
def openGate (m : Bool) (s : Control) := Fintype.card (Gate m s)

private lemma bits (m : Bool) (i j h e z : ℕ) (s : Control) :
    Fintype.card (Block m i j h e z s) =
      openGate m s*((ways (left s) 0)^i * ((ways (right s) 0)^j *
      ((ways (left s-right s) 0)^h * ((ways (left s) (right s))^e * 2^z)))) := by
  simp only [Block,openGate,ways,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool]

private lemma gate_count (m a c d f : Bool) :
    openGate m (a,c,d,f) = if (a && c) || (m && (f != c) && (a == f)) then 0 else 1 := by
  cases m <;> cases a <;> cases c <;> cases d <;> cases f <;> decide

private lemma cell_count (a c d f : Bool) :
    ways (b d-b a) (b f-b c) =
      if d == a && f == c then 2 else
      if d != a && f != c && d != f then 0 else 1 := by
  cases a <;> cases c <;> cases d <;> cases f <;> decide

private lemma shift_count (a c d f : Bool) :
    ways (b d-b a-(b f-b c)) 0 =
      if d != a && f != c && d != f then 0 else
      if (d == a) == (f == c) then 2 else 1 := by
  cases a <;> cases c <;> cases d <;> cases f <;> decide

theorem amount_count (m : Bool) (i j h e z : ℕ) (he : 0 < e) :
    Fintype.card (Rows m i j h e z) = amount m i j h e z := by
  have eq (a d : Bool) : ways (b d-b a) 0 = if d == a then 2 else 1 := by
    cases a <;> cases d <;> decide
  rw [Fintype.card_sigma]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,bits,gate_count,left,right,eq,
    cell_count,shift_count]
  cases m <;> norm_num [zero_pow he.ne',amount,pow_add] <;> ring

end CliqueCounts.Triples
