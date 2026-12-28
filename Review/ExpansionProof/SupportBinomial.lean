module

public import Review.Tikhomirov.Rogozin.CentralBinomial
public import Review.Tikhomirov.Rogozin.Sperner

@[expose] public section

/-! # Central binomial threshold for a single equation -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset
open scoped Classical

/-- Fair-sign mass in the central layer of a cube. -/
def mu (s : ℕ) : ℝ := (s.choose (s/2) : ℝ) / 2^s

theorem le_mu_iff {s j : ℕ} :
    (1/2 : ℝ)^j ≤ mu s ↔ 2^s ≤ s.choose (s/2) * 2^j := by
  rw [mu, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast

/-- A finite search for the last admissible equation length suffices.
The square of the central binomial fraction is at most `1/(s+1)`. -/
theorem lt_four_pow_of_le_mu {s j : ℕ} (h : (1/2 : ℝ)^j ≤ mu s) : s < 4^j := by
  have hs := Tikhomirov.Rogozin.choose_half_sq_mul_le s
  have hpow (k : ℕ) : (2^k : ℕ)^2 = 4^k := by
    rw [← pow_mul, Nat.mul_comm k, pow_mul]
    norm_num
  have hsq := Nat.pow_le_pow_left (le_mu_iff.mp h) 2
  rw [hpow, mul_pow, hpow] at hsq
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (4 : ℕ)^s)
  calc
    4^s * (s+1) ≤ (s.choose (s/2)^2 * 4^j) * (s+1) := Nat.mul_le_mul_right _ hsq
    _ = (s.choose (s/2)^2 * (s+1)) * 4^j := by ring
    _ ≤ 4^s * 4^j := Nat.mul_le_mul_right _ hs

def equationLengths (j : ℕ) : Finset ℕ :=
  (range (4^j)).filter fun s => 1 ≤ s ∧ 2^s ≤ s.choose (s/2) * 2^j

private theorem mem_equationLengths {s j : ℕ} :
    s ∈ equationLengths j ↔ 1 ≤ s ∧ (1/2 : ℝ)^j ≤ mu s := by
  rw [equationLengths, mem_filter, mem_range, ← le_mu_iff]
  exact ⟨And.right, fun h => ⟨lt_four_pow_of_le_mu h.2, h⟩⟩

/-- Largest positive length with central binomial fraction at least `2^(-j)`.
Set to zero when the family is empty. -/
def ell (j : ℕ) : ℕ := (equationLengths j).sup id

theorem le_ell {s j : ℕ} (hs : 1 ≤ s) (h : (1/2 : ℝ)^j ≤ mu s) : s ≤ ell j :=
  le_sup (f := id) (mem_equationLengths.mpr ⟨hs, h⟩)

theorem ell_isGreatest {j : ℕ} (hj : 1 ≤ j) :
    IsGreatest {s : ℕ | 1 ≤ s ∧ (1/2 : ℝ)^j ≤ mu s} (ell j) := by
  have hone : 1 ∈ equationLengths j := by
    rw [mem_equationLengths, le_mu_iff]
    refine ⟨le_rfl, ?_⟩
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  obtain ⟨s, hs, he⟩ := (equationLengths j).exists_mem_eq_sup ⟨1, hone⟩ id
  refine ⟨?_, fun _ h => le_ell h.1 h.2⟩
  rw [ell, he]
  exact mem_equationLengths.mp hs

theorem ell_lt_four_pow (j : ℕ) : ell j < 4^j :=
  (Finset.sup_lt_iff (by exact Nat.pow_pos (by decide : 0 < 4))).mpr
    fun _ hs => lt_four_pow_of_le_mu (mem_equationLengths.mp hs).2

end FiniteMath.Boundary.Expansion
end
