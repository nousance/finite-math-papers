module

public import Review.SymmLawsLossProof.Final
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Monotone

@[expose] public section

/-! # Sharing the free positions among several letters -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset
open scoped Classical

variable {k : ℕ}

/-- The levels at which the capped multiplicities add up to `f`. -/
def levels (m : Fin k → ℝ) (f : ℝ) : Set ℝ := {lam | 0 ≤ lam ∧ ∑ i, min (m i) lam = f}

def cut (m : Fin k → ℝ) (f : ℝ) : ℝ := sInf (levels m f)

/-- Entropy in bits. -/
def ent (x : Fin k → ℝ) : ℝ := -∑ i, x i * lg (x i)

theorem cut_least {m : Fin k → ℝ} {f : ℝ} (m0 : ∀ i, 0 ≤ m i) (f0 : 0 ≤ f) (hf : f ≤ ∑ i, m i) : IsLeast (levels m f) (cut m f) := by
  have cont : Continuous fun lam : ℝ => ∑ i, min (m i) lam := continuous_finsetSum _ fun i _ => continuous_const.min continuous_id
  have cl : IsClosed (levels m f) := isClosed_Ici.inter (isClosed_singleton.preimage cont)
  have bd : BddBelow (levels m f) := ⟨0, fun x hx => hx.1⟩
  have S0 : 0 ≤ ∑ i, m i := sum_nonneg fun i _ => m0 i
  have ne : (levels m f).Nonempty := by
    have := intermediate_value_Icc S0 cont.continuousOn
    have e0 : ∑ i, min (m i) 0 = 0 := sum_eq_zero fun i _ => min_eq_right (m0 i)
    have e1 : ∑ i, min (m i) (∑ j, m j) = ∑ i, m i := sum_congr rfl fun i _ =>
      min_eq_left (single_le_sum (fun j _ => m0 j) (mem_univ i))
    obtain ⟨x, hx, hx'⟩ := this (show f ∈ Set.Icc _ _ by simp only [e0, e1]; exact ⟨f0, hf⟩)
    exact ⟨x, hx.1, hx'⟩
  exact ⟨cl.csInf_mem ne bd, fun x hx => csInf_le bd hx⟩

theorem cut_pos {m : Fin k → ℝ} {f : ℝ} (m0 : ∀ i, 0 ≤ m i) (f0 : 0 < f) (hf : f ≤ ∑ i, m i) :
    0 < cut m f ∧ ∑ i, min (m i) (cut m f) = f ∧ ∃ i, cut m f ≤ m i := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := cut_least m0 f0.le hf
  have pos : 0 < cut m f := by
    refine lt_of_le_of_ne h1 fun h => ?_
    rw [← h, sum_eq_zero fun i _ => min_eq_right (m0 i)] at h2
    exact f0.ne h2
  refine ⟨pos, h2, ?_⟩
  by_contra hh
  push Not at hh
  haveI : Nonempty (Fin k) := by
    by_contra h; rw [not_nonempty_iff] at h; simp at h2; linarith
  obtain ⟨i₀, hi⟩ := Finite.exists_max m
  have := h3 (show m i₀ ∈ levels m f from ⟨m0 _, by
    rw [← h2]; exact sum_congr rfl fun i _ => by rw [min_eq_left (hi i), min_eq_left (hh i).le]⟩)
  linarith [hh i₀]

/-- The value of the optimal allocation, by the weights `x_i/λ`. -/
theorem alloc_value {m : Fin k → ℝ} {f : ℝ} (m0 : ∀ i, 0 < m i) (f0 : 0 < f) (hf : f ≤ ∑ i, m i) :
    f * ent (fun i => min (m i) (cut m f) / f) =
      f * lg (f / cut m f) - ∑ i, m i * lg (min (m i) (cut m f) / cut m f) := by
  obtain ⟨c0, h2, -⟩ := cut_pos (fun i => (m0 i).le) f0 hf
  set c := cut m f
  have x0 : ∀ i, 0 < min (m i) c := fun i => lt_min (m0 i) c0
  have t : ∀ i, f * (min (m i) c / f * lg (min (m i) c / f)) = m i * lg (min (m i) c / c) - min (m i) c * lg (f/c) := by
    intro i
    have e1 : m i * lg (min (m i) c / c) = min (m i) c * lg (min (m i) c / c) := by
      rcases le_total (m i) c with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, div_self c0.ne']; simp [lg]
    rw [e1]
    unfold lg
    rw [Real.logb_div (x0 i).ne' f0.ne', Real.logb_div (x0 i).ne' c0.ne', Real.logb_div f0.ne' c0.ne']
    field_simp; ring
  unfold ent
  rw [mul_neg, mul_sum, sum_congr rfl fun i _ => t i, sum_sub_distrib, ← sum_mul, h2]; ring

theorem alloc_max {m : Fin k → ℝ} {f : ℝ} (m0 : ∀ i, 0 < m i) (f0 : 0 < f) (hf : f ≤ ∑ i, m i) (y : Fin k → ℝ)
    (y0 : ∀ i, 0 ≤ y i) (ym : ∀ i, y i ≤ m i) (hy : ∑ i, y i = f) :
    f * ent (fun i => y i / f) ≤ f * ent (fun i => min (m i) (cut m f) / f) := by
  rw [alloc_value m0 f0 hf]
  obtain ⟨c0, h2, -⟩ := cut_pos (fun i => (m0 i).le) f0 hf
  set c := cut m f
  have x0 : ∀ i, 0 < min (m i) c := fun i => lt_min (m0 i) c0
  have l2 := log2_pos
  have t : ∀ i, -(f * (y i / f * lg (y i / f))) ≤ y i * lg (f/c) - m i * lg (min (m i) c / c) + (min (m i) c - y i)/Real.log 2 := by
    intro i
    have w1 : lg (min (m i) c / c) ≤ 0 := Real.logb_nonpos one_lt_two (by have := x0 i; positivity) ((div_le_one c0).2 (min_le_right _ _))
    have h3 : -(m i * lg (min (m i) c / c)) ≥ -(y i * lg (min (m i) c / c)) := by nlinarith [ym i]
    refine le_trans ?_ (add_le_add (sub_le_sub_left (neg_le_neg_iff.1 h3) _) le_rfl)
    rcases (y0 i).eq_or_lt with h | h
    · rw [← h]; simp; have := x0 i; positivity
    · have h4 := term_le (u := y i) (r := min (m i) c) h.le (x0 i).le (fun h => absurd h (x0 i).ne')
      have e : -(f * (y i / f * lg (y i / f))) = y i * lg (f/c) - y i * lg (min (m i) c / c) +
          y i * (Real.log (min (m i) c) - Real.log (y i)) / Real.log 2 := by
        unfold lg Real.logb
        rw [Real.log_div h.ne' f0.ne', Real.log_div (x0 i).ne' c0.ne', Real.log_div f0.ne' c0.ne']
        field_simp; ring
      rw [e]
      gcongr
  have s := sum_le_sum fun i (_ : i ∈ univ) => t i
  rw [sum_neg_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, sum_sub_distrib, hy, h2] at s
  unfold ent
  simp only [sub_self, zero_div, add_zero] at s
  rw [mul_neg]; exact s

end FiniteMath.SymmLaws
