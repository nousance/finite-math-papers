module

public import Review.ExpansionSecondProof.Ball
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! # The gain from relaxing the exponent on a ball of frequencies -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical

/-- A decreasing nonnegative function is a sum of steps on any finite set of points. -/
theorem exists_layers (g : ℝ → ℝ) (hg : ∀ x y, x ≤ y → g y ≤ g x) (hg₀ : ∀ x, 0 ≤ g x)
    (V : Finset ℝ) : ∃ c : ℝ → ℝ, (∀ t, 0 ≤ c t) ∧
      ∀ x ∈ V, g x = ∑ t ∈ V.filter (x ≤ ·), c t := by
  induction V using Finset.induction_on_min with
  | empty => exact ⟨0, fun _ => le_rfl, fun x hx => absurd hx (notMem_empty x)⟩
  | insert a V ha ih =>
    obtain ⟨c, hc, h⟩ := ih
    have haV : a ∉ V := fun h => lt_irrefl a (ha a h)
    have hall : ∑ t ∈ V, c t ≤ g a := by
      rcases V.eq_empty_or_nonempty with rfl | hne
      · simpa using hg₀ a
      · have hb := V.min'_mem hne
        have : V.filter (V.min' hne ≤ ·) = V := filter_true_of_mem fun t ht => V.min'_le t ht
        have h₁ := h _ hb
        rw [this] at h₁
        rw [← h₁]
        exact hg _ _ (ha _ hb).le
    refine ⟨fun t => if t = a then g a - ∑ t ∈ V, c t else c t, fun t => ?_, fun x hx => ?_⟩
    · dsimp only
      split
      · linarith
      · exact hc t
    · have hsum (S : Finset ℝ) (hS : S ⊆ V) :
          ∑ t ∈ S, (if t = a then g a - ∑ t ∈ V, c t else c t) = ∑ t ∈ S, c t :=
        sum_congr rfl fun t ht => ite_eq_right fun (e : t = a) => haV (e ▸ hS ht)
      rcases mem_insert.mp hx with rfl | hx
      · have : (insert x V).filter (x ≤ ·) = insert x V := by
          apply filter_true_of_mem
          intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact le_rfl
          · exact (ha t ht).le
        rw [this, sum_insert haV, hsum V subset_rfl]
        simp
      · have : (insert a V).filter (x ≤ ·) = V.filter (x ≤ ·) := by
          rw [filter_insert, ite_eq_right (not_le.mpr (ha x hx))]
        rw [this, hsum _ (filter_subset _ _)]
        exact h x hx

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]

/-- The Gaussian mass of the ball of radius R with weight c on the exponent. -/
def ballSum (v : ι → ZMod q) (R c : ℝ) : ℝ :=
  ∑ h ∈ univ.filter (fun h => ball v h ≤ R), Real.exp (-(c * ball v h))

theorem ballSum_nonneg (v : ι → ZMod q) (R c : ℝ) : 0 ≤ ballSum v R c :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem ballSum_anti (v : ι → ZMod q) (R : ℝ) {c d : ℝ} (h : c ≤ d) :
    ballSum v R d ≤ ballSum v R c :=
  sum_le_sum fun g _ => Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right h (ball_nonneg v g)))

/-- The inequality obtained from the doubling of the balls. -/
theorem ballSum_double {L R c : ℝ} {v : ι → ZMod q} (hv : Wide L v) (hR : 0 ≤ R)
    (hRL : R < L / 2) (hc : 0 ≤ c) :
    2 * ballSum v (R/4) (4*c) - 1 ≤ ballSum v R c := by
  let S₁ := univ.filter fun h => ball v h ≤ R
  let S₂ := univ.filter fun h => ball v h ≤ R/4
  let V := S₁.image (ball v) ∪ S₂.image fun h => 4 * ball v h
  obtain ⟨w, hw, hg⟩ := exists_layers (fun x => Real.exp (-(c * x)))
    (fun x y h => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hc)))
    (fun x => (Real.exp_pos _).le) V
  have hV (t : ℝ) (ht : t ∈ V) : 0 ≤ t ∧ t ≤ R := by
    rcases mem_union.mp ht with h | h
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp h
      exact ⟨ball_nonneg v g, (mem_filter.mp hg).2⟩
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp h
      have := (mem_filter.mp hg).2
      exact ⟨by linarith [ball_nonneg v g], by linarith⟩
  have h0V : (0 : ℝ) ∈ V := by
    refine mem_union_left _ (mem_image.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩, ball_zero v⟩)
    rw [ball_zero]; exact hR
  have hw1 : ∑ t ∈ V, w t = 1 := by
    have h := hg 0 h0V
    have : V.filter ((0:ℝ) ≤ ·) = V := filter_true_of_mem fun t ht => (hV t ht).1
    rw [this] at h
    rw [← h]; simp
  have e₁ : ballSum v R c = ∑ t ∈ V, w t * ((univ.filter fun h => ball v h ≤ t).card : ℝ) := by
    unfold ballSum
    have : ∀ h ∈ S₁, Real.exp (-(c * ball v h)) = ∑ t ∈ V, if ball v h ≤ t then w t else 0 := by
      intro h hh
      rw [← sum_filter]
      exact hg _ (mem_union_left _ (mem_image_of_mem _ hh))
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext h
    simp only [S₁, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h' => ⟨h'.trans (hV t ht).2, h'⟩⟩
  have e₂ : ballSum v (R/4) (4*c) =
      ∑ t ∈ V, w t * ((univ.filter fun h => ball v h ≤ t/4).card : ℝ) := by
    unfold ballSum
    have : ∀ h ∈ S₂, Real.exp (-(4 * c * ball v h)) =
        ∑ t ∈ V, if 4 * ball v h ≤ t then w t else 0 := by
      intro h hh
      rw [← sum_filter, ← hg _ (mem_union_right _ (mem_image_of_mem (fun h => 4 * ball v h) hh))]
      congr 1; ring
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext h
    simp only [S₂, mem_filter, mem_univ, true_and]
    have := (hV t ht).2
    constructor
    · rintro ⟨-, h'⟩; linarith
    · intro h'; exact ⟨by linarith, by linarith⟩
  rw [e₁, e₂, mul_sum, ← hw1, ← sum_sub_distrib]
  refine sum_le_sum fun t ht => ?_
  have := ball_double hv (hV t ht).1 ((hV t ht).2.trans_lt hRL)
  have := mul_le_mul_of_nonneg_left this (hw t)
  linarith

/-- Splitting the ball at a quarter of its radius. -/
theorem ballSum_quarter (v : ι → ZMod q) (R : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ballSum v R (4*c) ≤ ballSum v (R/4) (4*c) + Real.exp (-(3*c*(R/4))) * ballSum v R c := by
  unfold ballSum
  rw [← sum_filter_add_sum_filter_not (univ.filter fun h => ball v h ≤ R)
    (fun h => ball v h ≤ R/4)]
  apply add_le_add
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (Real.exp_pos _).le
    intro h hh
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hh).2⟩
  · rw [mul_sum]
    refine (sum_le_sum fun h hh => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    have := not_le.mp (mem_filter.mp hh).2
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith

/-- One step of the comparison between exponents c and 4c. -/
theorem ballSum_step {L R c : ℝ} {v : ι → ZMod q} (hv : Wide L v) (hR : 0 ≤ R)
    (hRL : R < L / 2) (hc : 0 ≤ c) :
    2 * ballSum v R (4*c) - 1 ≤ (1 + 2 * Real.exp (-(3*c*(R/4)))) * ballSum v R c := by
  have h₁ := ballSum_double hv hR hRL hc
  have h₂ := ballSum_quarter v R hc
  linarith

/-- The interpolation between the exponents z and 4. -/
theorem ballSum_holder (v : ι → ZMod q) (R b : ℝ) {z : ℝ} (hz : z < 1) :
    ballSum v R b ≤ ballSum v R (z*b) ^ (3/(4-z)) * ballSum v R (4*b) ^ ((1-z)/(4-z)) := by
  have h4 : 0 < 4 - z := by linarith
  have hpq : ((4-z)/3).HolderConjugate ((4-z)/(1-z)) := by
    rw [Real.holderConjugate_iff]
    have : (0:ℝ) < 1 - z := by linarith
    constructor
    · rw [lt_div_iff₀ (by norm_num)]; linarith
    · field_simp; ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (univ.filter fun h => ball v h ≤ R) hpq
    (f := fun h => Real.exp (-(z*b*ball v h)) ^ (3/(4-z)))
    (g := fun h => Real.exp (-(4*b*ball v h)) ^ ((1-z)/(4-z)))
    (fun h _ => by positivity) (fun h _ => by positivity)
  have e₁ (h : ZMod q) : Real.exp (-(z*b*ball v h)) ^ (3/(4-z)) *
      Real.exp (-(4*b*ball v h)) ^ ((1-z)/(4-z)) = Real.exp (-(b*ball v h)) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have h1z : (1:ℝ) - z ≠ 0 := by linarith
  have e₂ (h : ZMod q) : (Real.exp (-(z*b*ball v h)) ^ (3/(4-z))) ^ ((4-z)/3) =
      Real.exp (-(z*b*ball v h)) := by
    rw [← Real.rpow_mul (Real.exp_pos _).le, show 3/(4-z) * ((4-z)/3) = 1 by field_simp,
      Real.rpow_one]
  have e₃ (h : ZMod q) : (Real.exp (-(4*b*ball v h)) ^ ((1-z)/(4-z))) ^ ((4-z)/(1-z)) =
      Real.exp (-(4*b*ball v h)) := by
    rw [← Real.rpow_mul (Real.exp_pos _).le, show (1-z)/(4-z) * ((4-z)/(1-z)) = 1 by field_simp,
      Real.rpow_one]
  simp only [e₁, e₂, e₃, one_div, inv_div] at h
  exact h

/-- The lemma on the ball: the gain for z up to 1/4 and for z between 1/4 and 1. -/
theorem ballSum_gain {L R b κ : ℝ} {v : ι → ZMod q} (hv : Wide L v) (hR : 0 ≤ R)
    (hRL : R < L / 2) (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (h₁ : 2 * Real.exp (-(3*(b/4)*(R/4))) ≤ κ) (h₂ : 1 ≤ κ * ballSum v R b) :
    (∀ z ≤ 1/4, (2 - 4*κ) * ballSum v R b ≤ ballSum v R (z*b)) ∧
    ∀ z < 1, ballSum v R b ≤ (1/2 + κ) ^ ((1-z)/3) * ballSum v R (z*b) := by
  set M := ballSum v R b
  have hM : 0 < M := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hκ h
    linarith
  constructor
  · intro z hz
    have h₃ := ballSum_step hv hR hRL (c := b/4) (by linarith)
    rw [show 4 * (b/4) = b by ring] at h₃
    have h₄ : ballSum v R (b/4) ≤ ballSum v R (z*b) := ballSum_anti v R (by nlinarith)
    have h₅ : (1 + 2 * Real.exp (-(3*(b/4)*(R/4)))) * ballSum v R (b/4) ≤
        (1+κ) * ballSum v R (b/4) :=
      mul_le_mul_of_nonneg_right (by linarith) (ballSum_nonneg _ _ _)
    have h₆ : (2-κ) * M ≤ (1+κ) * ballSum v R (z*b) := by
      have := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1+κ by linarith)
      linarith
    have h₇ : (1+κ) * ((2-4*κ) * M) ≤ (2-κ) * M := by nlinarith
    exact le_of_mul_le_mul_left (h₇.trans h₆) (by linarith)
  · intro z hz
    have h4 : 0 < 4 - z := by linarith
    have h₃ := ballSum_step hv hR hRL (c := b) hb
    have h₅ : 2 * Real.exp (-(3*b*(R/4))) ≤ κ := by
      refine le_trans ?_ h₁
      have : Real.exp (-(3*b*(R/4))) ≤ Real.exp (-(3*(b/4)*(R/4))) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hb hR])
      linarith
    have h₆ : ballSum v R (4*b) ≤ (1/2 + κ) * M := by
      have := mul_le_mul_of_nonneg_right h₅ hM.le
      linarith
    have h₇ := ballSum_holder v R b hz
    set A := ballSum v R (z*b)
    have hA : 0 ≤ A := ballSum_nonneg _ _ _
    have hexp : 0 < (1-z)/(4-z) := div_pos (by linarith) h4
    have hc : 0 < 1/2 + κ := by linarith
    have h₈ : M ≤ A ^ (3/(4-z)) * ((1/2+κ) * M) ^ ((1-z)/(4-z)) :=
      h₇.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ballSum_nonneg _ _ _) h₆ hexp.le) (by positivity))
    -- divide by the power of M and take roots
    have h₉ : M ^ (3/(4-z)) ≤ A ^ (3/(4-z)) * (1/2+κ) ^ ((1-z)/(4-z)) := by
      have e : M = M ^ (3/(4-z)) * M ^ ((1-z)/(4-z)) := by
        rw [← Real.rpow_add hM]
        have : 3/(4-z) + (1-z)/(4-z) = 1 := by field_simp; ring
        rw [this, Real.rpow_one]
      rw [Real.mul_rpow hc.le hM.le] at h₈
      have hMp : 0 < M ^ ((1-z)/(4-z)) := by positivity
      apply le_of_mul_le_mul_right _ hMp
      calc M ^ (3/(4-z)) * M ^ ((1-z)/(4-z)) = M := e.symm
        _ ≤ _ := h₈
        _ = _ := by ring
    have h₁₀ := Real.rpow_le_rpow (by positivity) h₉ (show 0 ≤ (4-z)/3 by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le,
      ← Real.rpow_mul hA, ← Real.rpow_mul hc.le,
      show 3/(4-z) * ((4-z)/3) = 1 by field_simp, Real.rpow_one, Real.rpow_one,
      show (1-z)/(4-z) * ((4-z)/3) = (1-z)/3 by field_simp] at h₁₀
    linarith

end FiniteMath.SecondTerm
end
