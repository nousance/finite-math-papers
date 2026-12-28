module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Fintype.Fin
public import Review.MarginSquareProof.Seed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Centered minors and repeated coordinates of the null vectors -/

noncomputable section
namespace MarginSquare
open Finset
open scoped Classical

/-- If the null vectors on both sides are unique and have distinct coordinates, every centered
minor of order N - 2 is nonzero. -/
theorem minors {N : ℕ} (hN : 2 ≤ N) (X : Matrix (Fin N) (Fin N) ℝ) {a p : ℝ} (ha : a = p * N)
    (row : ∀ i, ∑ j, X i j = a) (col : ∀ j, ∑ i, X i j = a) (y x : Fin N → ℝ)
    (ker : ∀ z : Fin N → ℝ, (∀ i, ∑ j, X i j * z j = 0) → ∃ c, ∀ j, z j = c * y j)
    (left : ∀ j, ∑ i, x i * X i j = 0) (x0 : ∑ i, x i = 0)
    (hy : Function.Injective y) (hx : Function.Injective x)
    (f g : Fin (N - 2) → Fin N) (hf : Function.Injective f) (hg : Function.Injective g) :
    ((Matrix.of fun i j => X i j - p).submatrix f g).det ≠ 0 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- the two omitted places
  have miss : ∀ h : Fin (N - 2) → Fin N, Function.Injective h →
      ∃ u v, u ≠ v ∧ ∀ i, i ≠ u → i ≠ v → ∃ k, h k = i := by
    intro h hh
    have c : #(univ \ univ.image h) = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hh]; simp; omega
    obtain ⟨u, v, uv, e⟩ := card_eq_two.1 c
    refine ⟨u, v, uv, fun i h1 h2 => ?_⟩
    by_contra h'
    push Not at h'
    have : i ∈ univ \ univ.image h := by simp [h']
    rw [e] at this
    simp [h1, h2] at this
  intro hd
  obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  let W : Fin N → ℝ := fun j => ∑ k, if g k = j then w k else 0
  have Wg : ∀ k, W (g k) = w k := by
    intro k
    simp only [W, hg.eq_iff, sum_ite_eq', mem_univ, if_true]
  have Wout : ∀ j, (∀ k, g k ≠ j) → W j = 0 := by
    intro j hj
    exact sum_eq_zero fun k _ => if_neg (hj k)
  have Wsum : ∀ F : Fin N → ℝ, ∑ j, F j * W j = ∑ k, F (g k) * w k := by
    intro F
    simp only [W, mul_sum]
    rw [sum_comm]
    simp
  let U : Fin N → ℝ := fun i => ∑ j, (X i j - p) * W j
  have Uf : ∀ k, U (f k) = 0 := by
    intro k
    have := congrFun hw k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.of_apply, Pi.zero_apply] at this
    simp only [U]
    rw [Wsum fun j => X (f k) j - p]; exact this
  obtain ⟨u, v, uv, hu⟩ := miss f hf
  have U0 : ∀ i, i ≠ u → i ≠ v → U i = 0 := by
    intro i h1 h2
    obtain ⟨k, rfl⟩ := hu i h1 h2
    exact Uf k
  have two : ∀ F : Fin N → ℝ, ∑ i, F i * U i = F u * U u + F v * U v := by
    intro F
    rw [← sum_pair uv (f := fun i => F i * U i)]
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [U0 i hi.1 hi.2, mul_zero]
  have weighted : ∀ F : Fin N → ℝ, ∑ i, F i * U i = ∑ j, (∑ i, F i * X i j - p * ∑ i, F i) * W j := by
    intro F
    simp only [U, mul_sum, sum_mul, ← sum_sub_distrib]
    rw [sum_comm]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _; ring
  have r1 := (weighted fun _ => 1).symm.trans (two fun _ => 1)
  have r2 := (weighted x).symm.trans (two x)
  have z1 : ∑ j, (∑ i, (1 : ℝ) * X i j - p * ∑ _i : Fin N, (1 : ℝ)) * W j = 0 := by
    apply sum_eq_zero; intro j _
    simp only [one_mul, col j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [ha, sub_self, zero_mul]
  have z2 : ∑ j, (∑ i, x i * X i j - p * ∑ i, x i) * W j = 0 := by
    apply sum_eq_zero; intro j _
    rw [left j, x0]; ring
  rw [z1] at r1
  rw [z2] at r2
  have Uu : U u = 0 := by
    have : (x u - x v) * U u = 0 := by linear_combination (-1 : ℝ) * r2 + x v * r1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (hx (sub_eq_zero.1 h)) uv
    · exact h
  have Uv : U v = 0 := by linarith
  have Uall : ∀ i, U i = 0 := by
    intro i
    by_cases h1 : i = u
    · rw [h1, Uu]
    by_cases h2 : i = v
    · rw [h2, Uv]
    exact U0 i h1 h2
  -- back to the uncentered matrix
  obtain ⟨c, hc⟩ := ker (fun j => W j - (∑ k, W k) / N) (by
    intro i
    have h := Uall i
    simp only [U, sub_mul, sum_sub_distrib, ← mul_sum] at h
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, row i]
    rw [ha]; field_simp; linarith)
  obtain ⟨u', v', uv', -⟩ := miss g hg
  obtain ⟨u', v', uv', o1, o2⟩ : ∃ u' v', u' ≠ v' ∧ (∀ k, g k ≠ u') ∧ ∀ k, g k ≠ v' := by
    have c : #(univ \ univ.image g) = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hg]; simp; omega
    obtain ⟨u, v, uv, e⟩ := card_eq_two.1 c
    have m1 : u ∈ univ \ univ.image g := by rw [e]; simp
    have m2 : v ∈ univ \ univ.image g := by rw [e]; simp
    simp only [mem_sdiff, mem_univ, mem_image, true_and, not_exists] at m1 m2
    exact ⟨u, v, uv, m1, m2⟩
  have q1 := hc u'
  have q2 := hc v'
  rw [Wout u' o1] at q1
  rw [Wout v' o2] at q2
  have c0 : c = 0 := by
    have : c * (y u' - y v') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (hy (sub_eq_zero.1 h)) uv'
  rw [c0, zero_mul] at q1
  apply w0
  funext k
  have := hc (g k)
  rw [Wg, c0, zero_mul] at this
  simp only [Pi.zero_apply]; linarith

end MarginSquare
