module

public import Review.BlocksAlgebraProof.Main
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The two lemmas on algebras -/

noncomputable section
open Finset Module Polynomial
open scoped Classical
namespace ChangingBlocks
namespace Algebras

variable {ι : Type*} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

theorem splits_of_real {p : ℝ[X]} (h : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) :
    p.Splits := by
  by_cases p0 : p = 0
  · rw [p0]; exact Splits.zero
  refine Splits.of_splits_map_of_injective (i := algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    (IsAlgClosed.splits _) fun z hz => ?_
  have := h z (mem_roots'.mp hz).2
  exact ⟨z.re, Complex.ext rfl (by simpa using this.symm)⟩

theorem minpoly_splits {x : A} (h : ∀ z : ℂ,
    ((LinearMap.mulLeft ℝ x).charpoly.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) :
    (minpoly ℝ x).Splits := by
  refine (splits_of_real h).of_dvd (LinearMap.charpoly_monic _).ne_zero (minpoly.dvd ℝ x ?_)
  have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft ℝ x)
  have h2 := aeval_algHom_apply (Algebra.lmul ℝ A) x (LinearMap.mulLeft ℝ x).charpoly
  have h3 : (Algebra.lmul ℝ A) x = LinearMap.mulLeft ℝ x := rfl
  rw [h3, h1] at h2
  have := LinearMap.congr_fun h2 1
  simpa using this.symm

theorem good_univ {x : ι → A} (gen : Algebra.adjoin ℝ (Set.range x) = ⊤) {c : ℝ}
    (sum : ∑ i, x i = algebraMap ℝ A c) {b : ℕ} {L : A →ₗ[ℝ] ℝ} (nz : L ≠ 0)
    (vis : ∀ B : Finset ι, B.card = b → ∀ a ∈ Algebra.adjoin ℝ (x '' {i | i ∉ B}), L a = 0) :
    Good b x univ L := by
  refine ⟨fun a => ⟨a, ?_, by rw [sub_self]; exact (rad L).zero_mem⟩, ⟨c, by
    rw [sum, sub_self]; exact (rad L).zero_mem⟩, fun B _ cB a ha => vis B cB a ?_, nz⟩
  · rw [Finset.coe_univ, Set.image_univ, gen]; exact Algebra.mem_top
  · have : ((univ \ B : Finset ι) : Set ι) = {i | i ∉ B} := by ext i; simp
    rwa [this] at ha

theorem algebra (x : ι → A) (gen : Algebra.adjoin ℝ (Set.range x) = ⊤) (c : ℝ)
    (sum : ∑ i, x i = algebraMap ℝ A c)
    (real : ∀ i, ∀ z : ℂ, ((LinearMap.mulLeft ℝ (x i)).charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0) (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (L : A →ₗ[ℝ] ℝ) (nz : L ≠ 0)
    (vis : ∀ B : Finset ι, B.card = b → ∀ a ∈ Algebra.adjoin ℝ (x '' {i | i ∉ B}), L a = 0) :
    bound (Fintype.card ι) b ≤ finrank ℝ A := by
  have := (bounds hb (fun i => minpoly_splits (real i)) _ hm univ card_univ L
    (good_univ gen sum nz vis)).1
  omega

theorem ideal (x : ι → A) (gen : Algebra.adjoin ℝ (Set.range x) = ⊤) (c : ℝ)
    (sum : ∑ i, x i = algebraMap ℝ A c)
    (real : ∀ i, ∀ z : ℂ, ((LinearMap.mulLeft ℝ (x i)).charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0) (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (L : A →ₗ[ℝ] ℝ) (nz : L ≠ 0)
    (vis : ∀ B : Finset ι, B.card = b → ∀ a ∈ Algebra.adjoin ℝ (x '' {i | i ∉ B}), L a = 0)
    (I : Ideal A) (neg : ∀ a ∈ I, L (a ^ 2) ≤ 0) :
    bound (Fintype.card ι) b ≤ 2 * finrank ℝ (A ⧸ I) := by
  have h1 := (bounds hb (fun i => minpoly_splits (real i)) _ hm univ card_univ L
    (good_univ gen sum nz vis)).2 (I ⊔ rad L) le_sup_right fun a ha => by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ha
      have : (y + z) * (y + z) = y ^ 2 + z * (2 * y + z) := by ring
      rw [this, map_add, hz, add_zero]
      exact neg y hy
  have h2 := dm_mono (le_sup_left : I ≤ I ⊔ rad L)
  have h3 := Submodule.finrank_quotient_add_finrank (I.restrictScalars ℝ)
  have h4 : finrank ℝ (A ⧸ I.restrictScalars ℝ) = finrank ℝ (A ⧸ I) :=
    (Submodule.Quotient.restrictScalarsEquiv ℝ I).finrank_eq
  unfold dm at *
  omega

end Algebras
end ChangingBlocks
