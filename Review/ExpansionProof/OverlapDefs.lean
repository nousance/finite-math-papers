module

public import Review.ExpansionProof.CoreHalf

@[expose] public section

/-! # Aligned ternary forms on the sign cube

After reversing one output, both forms use the same choice of positive
sign on each shared input. A form succeeds precisely when the positive
and negative contributions on its support differ in number by one.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Overlap

open Finset

variable {k : ℕ} {f g : Form k}

abbrev Aligned (f g : Form k) : Prop :=
  ∃ e : Bool, ∀ j, coeff f j ≠ 0 → coeff g j ≠ 0 → coeff g j = sign e * coeff f j

theorem aligned_self (f : Form k) : Aligned f f :=
  ⟨true, fun j _ _ => (one_mul (coeff f j)).symm⟩

def Oriented (f : Form k) (b : Fin k → Bool) (e : Bool) : Prop :=
  ∀ i ∈ support f, sign e * coeff f i = sign (b i)

private theorem signed (e : Bool) {a : ℝ} (ha : ternary a) (hne : a ≠ 0) :
    ∃ b : Bool, sign e * a = sign b := by
  rcases ha.resolve_left hne with h|h <;> cases e <;>
    norm_num [h, Bool.exists_bool, sign, FiniteMath.Review.ExpansionGeometry.sign]

theorem orient_pair (hf : ∀ j, ternary (coeff f j)) (hg : ∀ j, ternary (coeff g j))
    (ha : Aligned f g) :
    ∃ b e, Oriented f b true ∧ Oriented g b e := by
  obtain ⟨e, he⟩ := ha
  have h (i : Fin k) : ∃ a : Bool,
      (coeff f i ≠ 0 → sign true * coeff f i = sign a) ∧
      (coeff g i ≠ 0 → sign e * coeff g i = sign a) := by
    by_cases hi : coeff f i ≠ 0
    · obtain ⟨a, ha⟩ := signed true (hf i) hi
      refine ⟨a, fun _ => ha, fun hj => ?_⟩
      rw [he i hi hj, ← mul_assoc, sign_mul_self]
      exact ha
    by_cases hj : coeff g i ≠ 0
    · obtain ⟨a, ha⟩ := signed e (hg i) hj
      exact ⟨a, fun h => (hi h).elim, fun _ => ha⟩
    exact ⟨true, fun h => (hi h).elim, fun h => (hj h).elim⟩
  choose b hb using h
  exact ⟨b, e, fun i hi => (hb i).1 (mem_support.mp hi),
    fun i hi => (hb i).2 (mem_support.mp hi)⟩

def hits (b x : Fin k → Bool) (S : Finset (Fin k)) : Finset (Fin k) :=
  S.filter fun i => x i = b i

abbrev good (n t : ℕ) : Prop := 2*t = n+1 ∨ 2*t+1 = n

variable {b : Fin k → Bool} {e : Bool}

theorem oriented_total (ho : Oriented f b e) (x : Fin k → Bool) :
    sign e * f (signs x) =
      2 * ((hits b x (support f)).card : ℝ) - (support f).card := by
  have h (i : Fin k) (hi : i ∈ support f) :
      sign e * (signs x i * f (Pi.single i 1)) =
        2 * (if x i = b i then 1 else 0) - 1 := by
    change sign e * (sign (x i) * coeff f i) = _
    rw [mul_left_comm, ho i hi]
    cases b i <;> cases x i <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  rw [form_sum, mul_sum, ← sum_subset (subset_univ (support f)) (by
    intro i _ hi
    have hi' : f (Pi.single i 1) = 0 := by simpa [coeff] using hi
    rw [hi', mul_zero, mul_zero])]
  rw [sum_congr rfl h]
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one, hits]

private theorem sign_test (a : ℝ) (e : Bool) :
    (∃ z, a = sign z) ↔ sign e * a = 1 ∨ sign e * a = -1 := by
  cases e <;> simp [Bool.exists_bool, sign, FiniteMath.Review.ExpansionGeometry.sign,
    neg_eq_iff_eq_neg, or_comm]

private theorem good_iff (n t : ℕ) :
    ((2:ℝ)*t - n = 1 ∨ (2:ℝ)*t - n = -1) ↔ good n t := by
  unfold good
  apply or_congr
  · rw [sub_eq_iff_eq_add, add_comm]
    norm_cast
  · rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero]
    norm_cast

theorem valid_iff (ho : Oriented f b e) (x : Fin k → Bool) :
    x ∈ valid f ↔ good (support f).card (hits b x (support f)).card := by
  rw [mem_valid, sign_test _ e, oriented_total ho, good_iff]

theorem odd (hf : ∀ j, ternary (coeff f j)) (hn : (valid f).Nonempty) :
    Odd (support f).card := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨b, _, hb, _⟩ := orient_pair hf hf (aligned_self f)
  rcases (valid_iff hb x).mp hx with h|h
  · exact ⟨(hits b x (support f)).card - 1, by omega⟩
  · exact ⟨(hits b x (support f)).card, h.symm⟩

end FiniteMath.Boundary.Core.Overlap
end
