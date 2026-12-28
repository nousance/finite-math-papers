module

public import Review.LostNearProof.Many
public import Mathlib.Algebra.Group.Even

@[expose] public section

/-!
# Many zeros in a given open set
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostRandom

variable {r : ℕ}

theorem many_zeros {n : ℕ} (hn : 2 ≤ n) (even : Even n) {U : Set (Fin r → ℝ)} (hU : IsOpen U)
    (ne : U.Nonempty) : ∃ f : Poly r, f.totalDegree ≤ n ∧ ∃ Z : Finset (Fin r → ℝ),
      Z.card = Nat.card {q : Fin r → ℕ | ∑ i, q i + univ.sup q + 1 ≤ n} ∧ (Z : Set (Fin r → ℝ)) ⊆ U ∧
      (∀ z ∈ Z, MvPolynomial.eval z f = 0) ∧ (∀ z, z ∉ Z → 0 < MvPolynomial.eval z f) ∧
      (∀ z ∈ Z, ∀ v, v ≠ 0 → 0 < bend f z v) ∧
      ∀ (a : (Fin r → ℝ) → ℝ) (d : (Fin r → ℝ) → Fin r → ℝ), ∃ Q : Poly r, Q.totalDegree ≤ n ∧
        ∀ z ∈ Z, MvPolynomial.eval z Q = a z ∧
          ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i Q) = d z i := by
  obtain ⟨κ, hκ⟩ := even
  obtain rfl : n = 2*κ := by omega
  obtain ⟨u, hu⟩ := ne
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp hU u hu
  have κ0 : (0:ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  let α (i : Fin r) (j : ℕ) : ℝ := u i + ε * (j / κ)
  have hα (i) : StrictMono (α i) := fun j k h => by
    have : (j:ℝ) < k := by exact_mod_cast h
    simp only [α]
    gcongr
  obtain ⟨f, df, y, yi, yU, f0, fz, fb, fj⟩ := many_grid (κ := κ) hα hU fun q hq => hε (by
    rw [mem_ball_iff_norm, pi_norm_lt_iff ε0]
    intro i
    have h1 : (q i : ℝ) < κ := by exact_mod_cast hq i
    have h2 : (q i : ℝ) / κ < 1 := (div_lt_one κ0).mpr h1
    have h3 : 0 ≤ (q i : ℝ) / κ := by positivity
    simp only [spot, α, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg ε0.le h3)]
    nlinarith)
  refine ⟨f, df, univ.image y, ?_, ?_, ?_, fun z hz => ?_, ?_, fun a d => ?_⟩
  · rw [Finset.card_image_of_injective _ yi, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  · intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact yU j
  · intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact (fz _).mpr ⟨j, rfl⟩
  · refine lt_of_le_of_ne (f0 z) fun e => hz ?_
    obtain ⟨j, rfl⟩ := (fz z).mp e.symm
    exact Finset.mem_image_of_mem y (Finset.mem_univ j)
  · intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact fb j
  · obtain ⟨Q, dQ, hQ⟩ := fj fun k => k.2.elim (a (y k.1)) (d (y k.1))
    refine ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp dQ, fun z hz => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨congrFun hQ (j, none), fun i => congrFun hQ (j, some i)⟩

end FiniteMath.LostRandom
