module

public import Review.CubeSectionSearchProof.Words
public import Review.CubeSectionSearchProof.Decide

@[expose] public section
/-! # The comparison of an encoded system in natural numbers -/

noncomputable section
namespace CubeSearch
open Finset FiniteMath.Verification
open CubeSectionThresholds (Circuit twos coeff Encodes)
open scoped Classical

/-- The two parts of the integer `c_{j,l}` in two's complement. -/
def posN (k L z j l : ℕ) : ℕ := ∑ i ∈ range (L-1), bit z (i + L*(l + (k+2)*j)) * 2^i
def negN (k L z j l : ℕ) : ℕ := bit z ((L-1) + L*(l + (k+2)*j)) * 2^(L-1)
def encN (k m L z : ℕ) : Prop := ∀ j < m, ¬ posN k L z j (k+1) = negN k L z j (k+1)
def passN (k L z j x : ℕ) : Prop :=
  posN k L z j 0 + ∑ i ∈ range k, posN k L z j (i+1) * bit x i =
    negN k L z j 0 + ∑ i ∈ range k, negN k L z j (i+1) * bit x i ∨
  posN k L z j 0 + ∑ i ∈ range k, posN k L z j (i+1) * bit x i + negN k L z j (k+1) =
    negN k L z j 0 + ∑ i ∈ range k, negN k L z j (i+1) * bit x i + posN k L z j (k+1)
def cntN (k m L z : ℕ) : ℕ := ∑ x ∈ range (2^k), if ∀ j < m, passN k L z j x then 1 else 0
/-- The comparison of the density with `a/b`: `<`, `=`, `>` for `r = 0, 1, 2`. -/
def semN (r a b k m L z : ℕ) : Prop := encN k m L z ∧
  ((r = 0 ∧ cntN k m L z * b < a * 2^k) ∨ (r = 1 ∧ cntN k m L z * b = a * 2^k) ∨
    (r = 2 ∧ a * 2^k < cntN k m L z * b))

section
variable {α : Type} [Primcodable α]

lemma pposN {k L z j l : α → ℕ} (hk : Primrec k) (hL : Primrec L) (hz : Primrec z) (hj : Primrec j)
    (hl : Primrec l) : Primrec fun a => posN (k a) (L a) (z a) (j a) (l a) := by
  have h : Primrec fun a : ℕ × ℕ × ℕ × ℕ × ℕ => posN a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
    unfold posN; prim
  have h2 := h.comp (hk.pair (hL.pair (hz.pair (hj.pair hl))))
  exact h2
lemma pnegN {k L z j l : α → ℕ} (hk : Primrec k) (hL : Primrec L) (hz : Primrec z) (hj : Primrec j)
    (hl : Primrec l) : Primrec fun a => negN (k a) (L a) (z a) (j a) (l a) := by
  have h : Primrec fun a : ℕ × ℕ × ℕ × ℕ × ℕ => negN a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
    unfold negN; prim
  have h2 := h.comp (hk.pair (hL.pair (hz.pair (hj.pair hl))))
  exact h2
end
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible first
  | refine pposN ?_ ?_ ?_ ?_ ?_ | refine pnegN ?_ ?_ ?_ ?_ ?_)

section
variable {α : Type} [Primcodable α]
lemma pencN {k m L z : α → ℕ} (hk : Primrec k) (hm : Primrec m) (hL : Primrec L) (hz : Primrec z) :
    PrimrecPred fun a => encN (k a) (m a) (L a) (z a) := by
  have h : PrimrecPred fun a : ℕ × ℕ × ℕ × ℕ => encN a.1 a.2.1 a.2.2.1 a.2.2.2 := by
    unfold encN; prim
  have h2 := h.comp (hk.pair (hm.pair (hL.pair hz)))
  exact h2
lemma ppassN {k L z j x : α → ℕ} (hk : Primrec k) (hL : Primrec L) (hz : Primrec z) (hj : Primrec j)
    (hx : Primrec x) : PrimrecPred fun a => passN (k a) (L a) (z a) (j a) (x a) := by
  have h : PrimrecPred fun a : ℕ × ℕ × ℕ × ℕ × ℕ => passN a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
    unfold passN; prim
  have h2 := h.comp (hk.pair (hL.pair (hz.pair (hj.pair hx))))
  exact h2
end
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible first
  | refine pencN ?_ ?_ ?_ ?_ | refine ppassN ?_ ?_ ?_ ?_ ?_)

section
variable {α : Type} [Primcodable α]
lemma pcntN {k m L z : α → ℕ} (hk : Primrec k) (hm : Primrec m) (hL : Primrec L) (hz : Primrec z) :
    Primrec fun a => cntN (k a) (m a) (L a) (z a) := by
  have h : Primrec fun a : ℕ × ℕ × ℕ × ℕ => cntN a.1 a.2.1 a.2.2.1 a.2.2.2 := by
    unfold cntN; prim
  have h2 := h.comp (hk.pair (hm.pair (hL.pair hz)))
  exact h2
end
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible refine pcntN ?_ ?_ ?_ ?_)

lemma prim_sem : PrimrecPred fun a : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    semN a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 := by
  unfold semN; prim

end CubeSearch
