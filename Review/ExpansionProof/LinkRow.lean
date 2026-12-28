module

public import Review.ExpansionProof.LinkFixedCore
public import Review.ExpansionProof.LinkRowFinite

@[expose] public section

/-!
# A uniform fair-sign estimate for every row subfamily on proper rectangles

The interior expansion has the same leading expression for the exact
deficiency and its tail. Their difference therefore has a strict
exponential gap. The polynomial number of possible row systems can
be absorbed while retaining such a gap.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Filter Expansion
open scoped Classical

theorem fair_row_sum {k m : ℕ} (n : ℕ) {F : Finset (Core.Space m)}
    (hF : F ⊆ Partition.family m k) :
    (∑ V ∈ F, actual 0 (1/2) (1/2) V ^ n) = F.card * (1/2 : ℝ)^(k*n) := by
  rw [pow_mul, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun V hV =>
    congrArg (· ^ n) ((Core.column_fair V).trans (fair_family (hF hV)))

/-- The same error base works for both choices of rank event, every
short side strictly between k and n, and every selected row family. -/
theorem row_errors (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, k < m → m < n → ∀ point : Bool,
      ∀ F : Finset (Core.Space m), F ⊆ Partition.family m k →
      |prob 0 (1/2) (1/2) (fun x : Sample m n =>
          rankEvent point k x ∧ ∃ V ∈ F, occurs V x) -
        (F.card : ℝ) * (1/2 : ℝ)^(k*n)| ≤ γ^n := by
  obtain ⟨a, ε, ha, ha', hε, h⟩ := all_top false (by simp) k hk 0
  obtain ⟨γ, haγ, hγ⟩ := exists_between ha'
  let C := ∑ s ∈ range (2*k+1), Partition.aCoeff k s
  refine ⟨γ, ha.trans haγ, hγ, ?_⟩
  filter_upwards [h, Square.eventually_poly_mul_pow ha.le haγ (2*C) (2*k)]
    with n hn hpoly m hkm hmn point F hF
  have ht := hn 0 0 le_rfl hε.le (by simp) m hkm.le hmn.le (Or.inr (Or.inr hmn))
  rw [show pos 0 0 = 1/2 by norm_num [pos], show neg 0 0 = 1/2 by norm_num [neg]] at ht
  have hd : prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) false k) -
      prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) true k) ≤ 2*a^n := by
    linarith only [(abs_le.mp (ht false)).2, (abs_le.mp (ht true)).1]
  have hcard : (F.card : ℝ) ≤ (C : ℝ) * (n : ℝ)^(2*k) := by
    exact_mod_cast row_card_le hmn hF
  rw [← fair_row_sum n hF]
  refine (row_loss le_rfl (by norm_num) (by norm_num) point hF).trans ?_
  calc
    _ ≤ (F.card : ℝ) * (2*a^n) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ ((C : ℝ) * (n : ℝ)^(2*k)) * (2*a^n) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * C * (n : ℝ)^(2*k) * a^n := by ring
    _ ≤ γ^n := hpoly.le

end FiniteMath.Boundary.Links
end
