module

public import FiniteMath.LostPrinciple.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Reports of size β(2h−1) and 2βh are enough

Products of functions that vanish at given atoms, and sums of squares.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostPrinciple

variable {K : Type*} [TopologicalSpace K] {A : ℕ → Submodule ℝ C(K, ℝ)}

/-- Some member of `A (β·|S|)` vanishes at all points of S and not at y. -/
theorem exists_vanishing (hA : Report A) {β : ℕ} (sep : separates A β) (S : Finset K) {y : K}
    (hy : y ∉ S) : ∃ P ∈ A (β * S.card), (∀ x ∈ S, P x = 0) ∧ P y ≠ 0 := by
  have ex (z : K) : ∃ f ∈ A β, z ≠ y → f y ≠ f z := by
    by_cases h : z = y
    · exact ⟨0, (A β).zero_mem, fun k => absurd h k⟩
    · obtain ⟨f, hf, k⟩ := sep y z (Ne.symm h)
      exact ⟨f, hf, fun _ => k⟩
  choose f hf d using ex
  have v (x : K) : (∏ z ∈ S, (f z - f z z • (1 : C(K, ℝ)))) x = ∏ z ∈ S, (f z x - f z z) := by
    simp
  refine ⟨∏ z ∈ S, (f z - f z z • 1), hA.prod S fun z _ => hA.shift (hf z) _, fun x hx => ?_, ?_⟩
  · rw [v]
    exact Finset.prod_eq_zero hx (sub_self _)
  · rw [v]
    exact Finset.prod_ne_zero_iff.mpr fun z hz =>
      sub_ne_zero.mpr (d z fun e => hy (e ▸ hz))

/-- For every point x some member of `A (2β)` is nonnegative and vanishes at x only. -/
theorem exists_peak (hA : Report A) {β : ℕ} (sep : separates A β) (x : K) :
    ∃ F ∈ A (2*β), (∀ y, 0 ≤ F y) ∧ ∀ y, F y = 0 ↔ y = x := by
  have := hA.finite β
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional (A β)).mpr this
  have mem {f : C(K, ℝ)} (hf : f ∈ S) : f ∈ A β := hS ▸ Submodule.subset_span hf
  have v (y : K) : (∑ f ∈ S, (f - f x • (1 : C(K, ℝ)))^2) y = ∑ f ∈ S, (f y - f x)^2 := by
    simp
  refine ⟨∑ f ∈ S, (f - f x • 1)^2, ?_, fun y => ?_, fun y => ?_⟩
  · refine Submodule.sum_mem _ fun f hf => ?_
    rw [mul_comm]
    exact hA.pow (hA.shift (mem hf) _) 2
  · rw [v]
    positivity
  · rw [v]
    constructor
    · intro z
      rw [Finset.sum_eq_zero_iff_of_nonneg fun f _ => sq_nonneg _] at z
      by_contra ne
      obtain ⟨g, hg, d⟩ := sep y x ne
      rw [← hS] at hg
      apply d
      clear d
      induction hg using Submodule.span_induction with
      | mem f hf => exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (z f hf))
      | zero => rfl
      | add f g _ _ hf hg => simp [hf, hg]
      | smul c f _ hf => simp [hf]
    · rintro rfl
      simp

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableSingletonClass K]

/-- Reports of size β(2h−1) are enough for two laws with at most h atoms. -/
theorem bounded_enough (hA : Report A) {β : ℕ} (sep : separates A β) {h n : ℕ}
    (hn : β * (2*h-1) ≤ n) : tellsBounded A h n := by
  rintro μ ν hμ hν ⟨s, hs, cs⟩ ⟨t, ht, ct⟩ e
  have cμ : ∀ᵐ x ∂μ, x ∈ s ∪ t := cs.mono fun x hx => Finset.mem_union_left _ hx
  have cν : ∀ᵐ x ∂ν, x ∈ s ∪ t := ct.mono fun x hx => Finset.mem_union_right _ hx
  refine eq_of_atoms cμ cν fun y hy => ?_
  obtain ⟨P, hP, z, nz⟩ := exists_vanishing hA sep ((s ∪ t).erase y) (Finset.notMem_erase y _)
  have small : ((s ∪ t).erase y).card ≤ 2*h-1 := by
    rw [Finset.card_erase_of_mem hy]
    have := Finset.card_union_le s t
    omega
  have k := e P (hA.mono ((Nat.mul_le_mul_left β small).trans hn) hP)
  rw [integral_atoms cμ, integral_atoms cν, Finset.sum_eq_single_of_mem y hy,
    Finset.sum_eq_single_of_mem y hy] at k
  · exact mul_right_cancel₀ nz k
  all_goals
    intro x hx ne
    rw [z x (Finset.mem_erase.mpr ⟨ne, hx⟩), mul_zero]

/-- Reports of size 2βh are enough against every other law. -/
theorem any_enough (hA : Report A) {β : ℕ} (sep : separates A β) {h n : ℕ}
    (hn : 2*β*h ≤ n) : tellsAny A h n := by
  rintro μ ν hμ hν ⟨s, hs, cs⟩ e
  choose F hF pos zero using exists_peak hA sep
  have v (y : K) : (∏ x ∈ s, F x) y = ∏ x ∈ s, F x y := by simp
  have mem : ∏ x ∈ s, F x ∈ A n :=
    hA.mono ((Nat.mul_le_mul_left _ hs).trans hn) (hA.prod s fun x _ => hF x)
  have z : ∫ y, (∏ x ∈ s, F x) y ∂ν = 0 := by
    rw [← e _ mem]
    refine integral_eq_zero_of_ae (cs.mono fun y hy => ?_)
    rw [v]
    exact Finset.prod_eq_zero hy ((zero y y).mpr rfl)
  have cν : ∀ᵐ y ∂ν, y ∈ s := by
    refine ((integral_eq_zero_iff_of_nonneg (fun y => ?_) (integrable _ ν)).mp z).mono fun y hy => ?_
    · rw [v]
      exact Finset.prod_nonneg fun x _ => pos x y
    · have hy' : (∏ x ∈ s, F x) y = 0 := hy
      rw [v, Finset.prod_eq_zero_iff] at hy'
      obtain ⟨x, hx, k⟩ := hy'
      exact (zero x y).mp k ▸ hx
  refine bounded_enough hA sep ?_ μ ν hμ hν ⟨s, hs, cs⟩ ⟨s, hs, cν⟩ e
  refine le_trans ?_ hn
  rw [mul_comm 2 β, mul_assoc]
  exact Nat.mul_le_mul_left β (Nat.sub_le _ _)

end LostPrinciple
