module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A marked column replacement

Finite inequalities in Section 4 of The second term. The columns are arbitrary
words in X, with independent laws w i. A mark q is counted once when there exists
a witness v meeting the requirements for that mark. In particular the reverse
estimate does not assume that both matrices have the same selected witness.
All weights may be unnormalised. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSwitch

open Finset Function
open scoped Classical

variable {ι X Q V : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Q]

def mass (p : X → ℝ) (E : X → Prop) : ℝ :=
  ∑ x, if E x then p x else 0

def weight (w : ι → X → ℝ) (A : ι → X) : ℝ :=
  ∏ i, w i (A i)

def marked (w : ι → X → ℝ) (E : Q → (ι → X) → Prop) : ℝ :=
  ∑ q, mass (weight w) (E q)

/-- A mark needs only one witness, regardless of multiplicity. -/
def hasMark (ok : (ι → X) → Prop) (fits : Q → V → Prop)
    (hit : Q → V → X → Prop) (q : Q) (A : ι → X) : Prop :=
  ok A ∧ ∃ v, fits q v ∧ ∀ i, hit q v (A i)

private def swapWord (i : ι) : ((ι → X) × X) ≃ ((ι → X) × X) where
  toFun z := (update z.1 i z.2, z.1 i)
  invFun z := (update z.1 i z.2, z.1 i)
  left_inv := by rintro ⟨A, x⟩; simp
  right_inv := by rintro ⟨A, x⟩; simp

omit [Fintype X] in
private lemma replace_weight (w : ι → X → ℝ) (ν : X → ℝ) (i : ι)
    (A : ι → X) (y : X) :
    weight w A * ν y = weight (update w i ν) (update A i y) * w i (A i) := by
  unfold weight
  rw [← prod_erase_mul univ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => update w i ν j (update A i y j)) (mem_univ i)]
  have same : ∏ j ∈ univ.erase i, update w i ν j (update A i y j) =
      ∏ j ∈ univ.erase i, w j (A j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [update_of_ne (mem_erase.mp hj).1]
  rw [same, update_self, update_self]
  ring

omit [DecidableEq ι] [Fintype X] in
private lemma weight_nonneg {w : ι → X → ℝ} (hw : ∀ j x, 0 ≤ w j x) (A : ι → X) :
    0 ≤ weight w A := prod_nonneg fun _ _ => hw _ _

omit [Fintype ι] [Fintype X] in
private lemma update_nonneg {w : ι → X → ℝ} {ν : X → ℝ} (hw : ∀ j x, 0 ≤ w j x)
    (hn : ∀ y, 0 ≤ ν y) (i : ι) : ∀ j x, 0 ≤ update w i ν j x := by
  intro j x
  by_cases h : j = i
  · subst j
    simpa using hn x
  · rw [update_of_ne h]
    exact hw j x

private lemma hit_minus_bad {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (A B C : X → Prop)
    (h : ∀ x, A x → ¬B x → C x) :
    mass p A - mass p B ≤ mass p C := by
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have := hp x
  by_cases a : A x
  · by_cases b : B x
    · simp [a,b]; split <;> linarith
    · simp [a,b,h x a b]
  · simp only [ite_eq_right a]
    split <;> split <;> linarith

private lemma mass_mono {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {A B : X → Prop}
    (h : ∀ x, A x → B x) : mass p A ≤ mass p B := by
  refine sum_le_sum fun x _ => ?_
  by_cases a : A x
  · simp [a, h x a]
  · simp only [ite_eq_right a]; split <;> simp [hp]

/-- Exchanging one column with a fresh word is a weighted involution. -/
theorem exchange (w : ι → X → ℝ) (ν : X → ℝ) (i : ι) (F : (ι → X) → X → ℝ) :
    (∑ A, weight w A * ∑ y, ν y * F A y) =
    ∑ B, weight (update w i ν) B * ∑ x, w i x * F (update B i x) (B i) := by
  have eq := Fintype.sum_equiv (swapWord (X := X) i)
    (fun z => weight w z.1 * (ν z.2 * F z.1 z.2))
    (fun z => weight (update w i ν) z.1 * (w i z.2 * F (update z.1 i z.2) (z.1 i)))
  have key := eq (by
    rintro ⟨A, y⟩
    simp only [swapWord, Equiv.coe_fn_mk, update_idem, update_eq_self, update_self]
    rw [← mul_assoc, ← mul_assoc, replace_weight])
  simpa only [Fintype.sum_prod_type, mul_sum] using key

#print axioms exchange

/-- Fixed index. The two tests can use different witnesses on the two sides. -/
theorem one_step (w : ι → X → ℝ) (ν : X → ℝ) (i : ι)
    (ok : (ι → X) → Prop) (fits : Q → V → Prop) (hit : Q → V → X → Prop)
    (can : Q → (ι → X) → ι → Prop) (a b d : ℝ)
    (hw : ∀ j x, 0 ≤ w j x) (hn : ∀ y, 0 ≤ ν y)
    (hlo : ∀ q v, fits q v → a ≤ mass ν (hit q v))
    (hhi : ∀ q v, fits q v → mass (w i) (hit q v) ≤ b)
    (hloss : ∀ q A, hasMark ok fits hit q A → can q A i →
      mass ν (fun y => ¬ok (update A i y)) ≤ d)
    (hspan : ∀ q A, hasMark ok fits hit q A → can q A i →
      ∀ v, fits q v → (∀ j, j ≠ i → hit q v (A j)) → hit q v (A i)) :
    (a - d) * marked w (fun q A => hasMark ok fits hit q A ∧ can q A i) ≤
      b * marked (update w i ν) (hasMark ok fits hit) := by
  let M := hasMark ok fits hit
  let f (q : Q) (A : ι → X) := M q A ∧ can q A i
  let joint (q : Q) (A : ι → X) (y : X) := f q A ∧ M q (update A i y)
  unfold marked
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun q _ => ?_
  have switch :
      (∑ A, weight w A * mass ν (joint q A)) =
        ∑ B, weight (update w i ν) B * mass (w i)
          (fun x => joint q (update B i x) (B i)) := by
    suffices h : ∀ J : (ι → X) → X → Prop,
        (∑ A, weight w A * mass ν (J A)) =
          ∑ B, weight (update w i ν) B * mass (w i)
            (fun x => J (update B i x) (B i)) from h (joint q)
    intro J
    simpa only [mass, mul_ite, mul_one, mul_zero] using
      exchange w ν i (fun A y => if J A y then 1 else 0)
  apply le_trans _ (le_trans switch.le _)
  · unfold mass
    rw [mul_sum]
    refine sum_le_sum fun A _ => ?_
    change (a - d) * (@ite ℝ (f q A) (Classical.propDecidable _) (weight w A) 0) ≤ weight w A * mass ν (joint q A)
    by_cases h : f q A
    · rw [ite_eq_left h, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hw _)
      have ⟨v, hv, hall⟩ := h.1.2
      refine le_trans (sub_le_sub (hlo q v hv) (hloss q A h.1 h.2)) ?_
      apply hit_minus_bad hn
      intro y hy hy'
      refine ⟨h, not_not.mp hy', v, hv, ?_⟩
      intro j
      by_cases hj : j = i
      · simpa [hj] using hy
      · rw [update_of_ne hj]
        exact hall j
    · simp [joint, h, mass]
  · unfold mass
    rw [mul_sum]
    refine sum_le_sum fun B _ => ?_
    change weight (update w i ν) B * mass (w i)
        (fun x => joint q (update B i x) (B i)) ≤ b * (if M q B then weight (update w i ν) B else 0)
    by_cases h : M q B
    · rw [ite_eq_left h, mul_comm b]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg (update_nonneg hw hn i) _)
      obtain ⟨v, hv, hall⟩ := h.2
      refine le_trans (mass_mono (hw i) ?_) (hhi q v hv)
      intro x hx
      have good := hspan q _ hx.1.1 hx.1.2 v hv (by
        intro j hj
        rw [update_of_ne hj]
        exact hall j)
      simpa using good
    · simp [joint, h, mass]

#print axioms one_step

/-- Simultaneous sum over original columns, with a separate mass for exceptions. -/
theorem many_steps (w : ι → X → ℝ) (ν : X → ℝ) (I : Finset ι)
    (ok : (ι → X) → Prop) (fits : Q → V → Prop) (hit : Q → V → X → Prop)
    (can : Q → (ι → X) → ι → Prop) (bad : Q → (ι → X) → Prop) (a b d k : ℝ)
    (hw : ∀ j x, 0 ≤ w j x) (hn : ∀ y, 0 ≤ ν y) (hda : d ≤ a) (hk : 0 ≤ k)
    (hcount : ∀ q A, hasMark ok fits hit q A → ¬bad q A →
      k ≤ ((I.filter (can q A)).card : ℝ))
    (hlo : ∀ q v, fits q v → a ≤ mass ν (hit q v))
    (hhi : ∀ i ∈ I, ∀ q v, fits q v → mass (w i) (hit q v) ≤ b)
    (hloss : ∀ i ∈ I, ∀ q A, hasMark ok fits hit q A → can q A i →
      mass ν (fun y => ¬ok (update A i y)) ≤ d)
    (hspan : ∀ i ∈ I, ∀ q A, hasMark ok fits hit q A → can q A i →
      ∀ v, fits q v → (∀ j, j ≠ i → hit q v (A j)) → hit q v (A i)) :
    (a - d) * k * (marked w (hasMark ok fits hit) - marked w bad) ≤
      b * ∑ i ∈ I, marked (update w i ν) (hasMark ok fits hit) := by
  let M := hasMark ok fits hit
  have count :
      k * (marked w M - marked w bad) ≤
      ∑ i ∈ I, marked w (fun q A => M q A ∧ can q A i) := by
    unfold marked mass
    rw [← sum_sub_distrib, mul_sum, sum_comm (s := I)]
    refine sum_le_sum fun q _ => ?_
    rw [← sum_sub_distrib, mul_sum, sum_comm (s := I)]
    refine sum_le_sum fun A _ => ?_
    have hp := weight_nonneg hw A
    by_cases h : M q A
    · simp only [h, true_and, ite_true, ← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : 0 ≤ ((I.filter (can q A)).card : ℝ) := Nat.cast_nonneg _
      by_cases hb : bad q A
      · rw [ite_eq_left hb, sub_self, mul_zero]
        exact mul_nonneg hcard hp
      · rw [ite_eq_right hb, sub_zero]
        exact mul_le_mul_of_nonneg_right (hcount q A h hb) hp
    · simp only [h, false_and, ite_false, sum_const_zero]
      apply mul_nonpos_of_nonneg_of_nonpos hk
      split <;> linarith
  rw [mul_assoc, mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left count (sub_nonneg.mpr hda)) ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => one_step w ν i ok fits hit can a b d hw hn hlo
    (hhi i hi) (hloss i hi) (hspan i hi)

#print axioms many_steps

end FiniteMath.Verification.ExpansionSwitch
