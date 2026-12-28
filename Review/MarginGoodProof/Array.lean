module

public import Review.MarginGoodProof.System
public import Review.MarginCostProof.Integral
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

/-! # Arrays of dyadic coefficients

An array assigns to each row an element of a product of cyclic groups. The
pairing with the characters gives row phases. Separated good arrays satisfy
the estimate for one system. -/

noncomputable section
namespace MarginGood
open Finset MeasureTheory MarginCost
open scoped Real Classical

abbrev Grp {r : ℕ} (t : Fin r → ℕ) := (l : Fin r) → ZMod (2 ^ t l)

/-- The pairing of the group with its characters. -/
def pairing {r : ℕ} {t : Fin r → ℕ} (v z : Grp t) : T := ∑ l, ZMod.toAddCircle (v l * z l)

lemma pairing_sub {r : ℕ} {t : Fin r → ℕ} (v z z' : Grp t) :
    pairing v (z - z') = pairing v z - pairing v z' := by
  simp [pairing, mul_sub, sum_sub_distrib]

lemma pairing_add_left {r : ℕ} {t : Fin r → ℕ} (v v' z : Grp t) :
    pairing (v + v') z = pairing v z + pairing v' z := by
  simp [pairing, add_mul, sum_add_distrib]

/-- The sum of the entries selected by a binary column. -/
def pick {M r : ℕ} {t : Fin r → ℕ} (v : Fin M → Grp t) (c : Fin M → Bool) : Grp t :=
  ∑ i, if c i then v i else 0

/-- Separation of all nonzero characters on a set of rows. -/
def Separated {M r : ℕ} {t : Fin r → ℕ} (I : Finset (Fin M)) (S : ℝ) (v : Fin M → Grp t) : Prop :=
  ∀ z : Grp t, z ≠ 0 → ∀ u : T, S ≤ ∑ i ∈ I, ‖pairing (v i) z + u‖ ^ 2

/-- The law of one column restricted to an event and to one value of the sum. -/
def law {M r : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (Fin M → Bool) → Prop) (v : Fin M → Grp t)
    (ω : Grp t) (c : Fin M → Bool) : ℝ :=
  if E c ∧ pick v c = ω then ∏ i, (if c i then p else 1 - p) else 0

/-- One character controls the transform of every restricted law. -/
def Good {M r : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (Fin M → Bool) → Prop) (b : ℝ)
    (v : Fin M → Grp t) : Prop :=
  ∀ (y : Fin M → T) (ω : Grp t), ∃ z : Grp t,
    Fintype.card (Grp t) * ‖transform (law p E v ω) y‖ ≤ ∏ i, K p (y i + pairing (v i) z) + b

/-- The estimate for one system on the rows that remain after the short relations. -/
theorem system {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (r : ℕ) (t : Fin r → ℕ) (v : Fin M → Grp t) (I : Finset (Fin M)) (S : ℝ)
        (E : (Fin M → Bool) → Prop), 11 / η * Real.log M ≤ S → Separated I S v →
        Good p E ((M : ℝ) ^ 10)⁻¹ v → ∀ (ω : Fin n → Grp t) (row : Fin M → ℕ) (col : Fin n → ℕ),
          (Fintype.card (Grp t) : ℝ) ^ n * restricted (fun j => law p E v (ω j)) row col ≤
            Fintype.card (Grp t) * (Real.exp (ε * n) * norma p M n) := by
  obtain ⟨M₀, h0⟩ := integral_extra hη hε
  refine ⟨max M₀ 2, fun M n hM hn p p1 p2 r t v I S E hS sep good ω row col => ?_⟩
  have m2 : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
  have lg : 0 < Real.log M := Real.log_pos (by linarith)
  have q := variance_lower hη p1 p2
  refine (system_core (p := p) (b := ((M : ℝ) ^ 10)⁻¹) (by positivity)
    (fun (z : Grp t) i => pairing (v i) z) _ (fun j y => good y (ω j)) ?_ row col).trans ?_
  · rintro y u u' z z' hz ⟨h, h'⟩
    refine one_large (S := S) (by linarith) (by linarith) (by positivity)
      (fun i => pairing (v i) z) (fun i => pairing (v i) z') ?_ ?_ y u u' h h'
    · intro s
      refine (sep (z - z') (sub_ne_zero.2 hz) s).trans ?_
      simp only [pairing_sub]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    · rw [Real.log_inv, Real.log_pow, neg_neg]
      have : 8 * (η * (1 / 2)) * (11 / η * Real.log M) ≤ 8 * (p * (1 - p)) * S := by
        have : 0 ≤ 11 / η * Real.log M := by positivity
        have : 0 ≤ p * (1 - p) := le_trans (by positivity) q
        gcongr
      have e : 8 * (η * (1 / 2)) * (11 / η * Real.log M) = 44 * Real.log M := by field_simp; ring
      rw [e] at this
      push_cast
      linarith
  · have := h0 M n (by omega) hn p p1 p2
    gcongr

end MarginGood
