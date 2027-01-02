module

public import Review.ExpansionProof.LinkBorder
public import Review.ExpansionProof.LinkFixedCore

@[expose] public section

/-! # Exact leading polynomials for equiprobable signs and bits

The exponent refers to the original number n of columns in both laws.
The sign coefficient for the enlarged array has a factor 2^k, canceled
exactly by the one extra column in the border identity.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Expansion Filter
open scoped Classical

theorem border_term (m n k : ℕ) :
    multiplicity (m+1) (n+1) *
        ((2 : ℝ)^k * (Nat.stirlingSecond (m+1) (m+1-k) : ℝ) * (1/2:ℝ)^(k*(n+1))) =
    multiplicity m n * (Nat.stirlingSecond (m+1) (m+1-k) : ℝ) * (1/2:ℝ)^(k*n) := by
  have hh : (2 : ℝ)^k * (1/2:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  rw [show multiplicity (m+1) (n+1) = multiplicity m n by simp [multiplicity],
    Nat.mul_add, Nat.mul_one, pow_add]
  calc
    _ = multiplicity m n * (Nat.stirlingSecond (m+1) (m+1-k) : ℝ) *
        (1/2:ℝ)^(k*n) * ((2:ℝ)^k * (1/2:ℝ)^k) := by ring
    _ = _ := by rw [hh, mul_one]

/-- The same threshold, error base and event selector serve both laws.
The gap assumption is used only to include square defect one. -/
theorem fixed_bounds (through : Bool) (hgap : through = true → SquareGap)
    (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧
      ∀ᶠ n : ℕ in atTop, ∀ m, k ≤ m → m ≤ n → (through = true ∨ 2 ≤ k ∨ m < n) →
      ∀ point : Bool,
      |rankMass false point m n k - multiplicity m n *
        ((2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ) * (1/2:ℝ)^(k*n))| ≤ γ^n ∧
      |rankMass true point m n k - multiplicity m n *
        (Nat.stirlingSecond (m+1) (m+1-k) : ℝ) * (1/2:ℝ)^(k*n)| ≤ γ^n := by
  obtain ⟨γ,ε,hγ,hγ',hε,h⟩ := all_top through hgap k hk 0
  have hs : ∀ᶠ n : ℕ in atTop, ∀ m, k ≤ m → m ≤ n → (through = true ∨ 2 ≤ k ∨ m < n) →
      ∀ point : Bool, |rankMass false point m n k - multiplicity m n *
        ((2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ) * (1/2:ℝ)^(k*n))| ≤ γ^n := by
    filter_upwards [h] with n hn m hkm hmn hc point
    have he := hn 0 0 le_rfl hε.le (by simp) m hkm hmn hc point
    rw [sign_card, ← fair_Z_grid true m k n hkm]
    simpa only [pos, neg, sub_zero, add_zero, one_mul] using he
  have h1 : γ ≤ 1 := hγ'.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨γ,hγ,hγ',?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn m hkm hmn hc point
  refine ⟨hN n hn m hkm hmn hc point, ?_⟩
  rw [border_rankMass, ← border_term]
  exact (hN (n+1) (by omega) (m+1) (by omega) (by omega)
    (by simpa only [Nat.succ_lt_succ_iff] using hc) point).trans
      (pow_le_pow_of_le_one hγ.le h1 (Nat.le_succ n))

/-- The interior proof alone covers all proper rectangles as well as
all square matrices of fixed deficiency greater than one. -/
theorem fixed_interior (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧
      ∀ᶠ n : ℕ in atTop, ∀ m, k ≤ m → m ≤ n → (2 ≤ k ∨ m < n) →
      ∀ point : Bool,
      |rankMass false point m n k - multiplicity m n *
        ((2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ) * (1/2:ℝ)^(k*n))| ≤ γ^n ∧
      |rankMass true point m n k - multiplicity m n *
        (Nat.stirlingSecond (m+1) (m+1-k) : ℝ) * (1/2:ℝ)^(k*n)| ≤ γ^n := by
  simpa only [Bool.false_eq_true, false_or] using fixed_bounds false (by simp) k hk

end FiniteMath.Boundary.Links
end
