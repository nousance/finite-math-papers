module

public import Review.ExpansionProof.BorderRank
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset Filter
open scoped Classical

variable {m l p : ℕ}


theorem border_det_bound {A : ZMatrix m m} (hA : ∀ i j, |A i j| ≤ 1) :
    A.det.natAbs ≤ m.factorial := by
  have hu (u : ℤˣ) (z : ℤ) : |u • z| = |z| := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have h : |A.det| ≤ (m.factorial : ℤ) := by
    rw [Matrix.det_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin m), ∏ _ : Fin m, (1 : ℤ) := by
        apply sum_le_sum
        intro σ _
        rw [hu, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hA (σ i) i
      _ = _ := by simp [Fintype.card_perm]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem card_det_primes {A : ZMatrix m m} (hA : ∀ i j, |A i j| ≤ 1) :
    A.det.natAbs.primeFactors.card ≤ m ^ 2 := by
  by_cases hz : A.det.natAbs = 0
  · simp [hz]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _ ∈ A.det.natAbs.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ A.det.natAbs.primeFactors, p :=
      prod_le_prod (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
    _ ≤ A.det.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd _)
    _ ≤ m.factorial := border_det_bound hA
    _ ≤ m ^ m := Nat.factorial_le_pow _
    _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (m ^ 2) := by rw [← pow_mul, sq]

/-- A rank defect modulo a prime makes the integer determinant divisible
by that prime. -/
theorem deficient_dvd_det (hp : p.Prime) {A : ZMatrix m m} (h : deficient p A) :
    p ∣ A.det.natAbs := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hzero : (borderMod p A).det = 0 := by
    by_contra hdet
    have hlt := (deficient_iff_rank_lt A).mp h
    rw [rank_of_det_ne_zero hdet, Fintype.card_fin] at hlt
    exact lt_irrefl _ hlt
  have hd : (↑p : ℤ) ∣ A.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ((Int.castRingHom (ZMod p)).map_det A).trans hzero
  exact Int.natAbs_dvd_natAbs.mpr hd

end FiniteMath.Boundary
end
