module

public import Review.ExpansionProof.OneCutoffFinite
public import Review.ExpansionProof.ExpansionRates
public import Review.ExpansionProof.StripsSupport

@[expose] public section

/-! # Truncating a one-sided expansion at a real cutoff -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Filter Expansion
open scoped Classical

variable {B θ r p q c : ℝ} {D : Bool} {m k l : ℕ}

/-- Raising the cutoff keeps the coefficient of each retained space.
Only the absolute column masses of the discarded terms are needed. -/
theorem cutoff_error (hθ : B ≤ θ) (hc : 0 ≤ c)
    (hgap : ∀ i : Witness D B m k, fair (space i) < θ → |actual r p q (space i)| ≤ c) :
    |Z D B m k l r p q - Z D θ m k l r p q| ≤
      (∑ i : Witness D B m k, |w i|) * c^l := by
  rw [Z_at_cutoff hθ, Z, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hi : θ ≤ fair (space i)
  · rw [ite_eq_left hi, sub_self, abs_zero]
    positivity
  · rw [ite_eq_right hi, sub_zero, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hgap i (lt_of_not_ge hi)) _) (abs_nonneg _)

/-- The total absolute incidence weight has polynomial growth at any
positive cutoff, by embedding its list into a dyadic list. -/
theorem polynomial_weight_sum (hB : 0 < B) (D : Bool) (a k : ℕ) :
    PolynomialBound (fun t => ∑ i : Witness D B (t+a) k, |w i|) := by
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hB (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨S, hS⟩ := exists_active_bound h
  obtain ⟨C, hC, hcard⟩ := supported_count D S
  obtain ⟨M, hM, hw⟩ := exists_weight_bound h
  refine ((PolynomialBound.shifted a S hC.le).mul (PolynomialBound.const hM.le)).mono ?_
  intro t
  refine ⟨sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have hm (i : Witness D B (t+a) k) : |w i| ≤ M := by
    rw [← w_lowerCutoff hh.le i]
    exact hw _
  have hs := sum_le_card_nsmul univ (fun i => |w i|) M (fun i _ => hm i)
  rw [card_univ, nsmul_eq_mul] at hs
  have hcount := witness_card_le_supported D (t+a) k
    (B := B) (S := S) fun _ _ hf => hS _ _ (hh.le.trans hf)
  exact hs.trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hcount).trans (hcard (t+a))) hM.le)

/-- There is a uniform strict gap between the discarded contribution
and the higher cutoff. The fixed column shift costs only the constant
c^b, so no upper bound on either positive cutoff is needed. -/
theorem cutoff_rate_of_le {B θ : ℝ} (a b k : ℕ) (T : ℝ) (D : Bool) (hB : 0 < B)
    (hθ : B ≤ θ) : StrictRate D θ T (fun t ρ δ =>
      |Z D B (t+a) k (t+b) ρ (pos ρ δ) (neg ρ δ) -
        Z D θ (t+a) k (t+b) ρ (pos ρ δ) (neg ρ δ)|) := by
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hB (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨S, hS⟩ := exists_active_bound h
  obtain ⟨c, ε, hc, hcθ, hε, hgap⟩ := actual_gap θ (hB.trans_le hθ) S
  have hpoly := (polynomial_weight_sum hB D a k).mul (PolynomialBound.const (pow_nonneg hc.le b))
  refine StrictRate.of_poly hpoly hc hcθ hε ?_
  refine Eventually.of_forall fun t ρ δ hρ hρε hδ hp hn _ _ => ?_
  rw [mul_assoc, ← pow_add, Nat.add_comm b t]
  refine cutoff_error hθ hc.le ?_
  intro i hi
  rw [abs_of_nonneg (Strips.mass_nonneg hρ hp hn _)]
  exact hgap _ (hS _ _ (hh.le.trans (space_listed i).2.2)) hi ρ δ hρ hρε hδ

theorem cutoff_rate {θ : ℝ} (a b h k : ℕ) (T : ℝ) (D : Bool) (hθ : (1/2:ℝ)^h ≤ θ) :
    StrictRate D θ T (fun t ρ δ =>
      |Z D ((1/2)^h) (t+a) k (t+b) ρ (pos ρ δ) (neg ρ δ) -
        Z D θ (t+a) k (t+b) ρ (pos ρ δ) (neg ρ δ)|) :=
  cutoff_rate_of_le a b k T D (by positivity) hθ

end FiniteMath.Boundary.OneSide
end
