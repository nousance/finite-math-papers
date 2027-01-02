module

public import Review.ExpansionSecondProof.Failures
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-! # One column at a vector with controlled Fourier sum -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical
open ZMod (stdAddChar)
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {q m : ℕ} [NeZero q]

theorem norm_phi_le_one {l : Fin 5 → ℝ} (hl : Law l) (t : ZMod q) : ‖phi l t‖ ≤ 1 := by
  unfold phi
  refine (norm_sum_le _ _).trans ?_
  rw [← hl.sum_one]
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul, norm_char, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hl.nonneg a)]

theorem norm_phi_orig_le_fm {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/1000) (hδ : |δ| ≤ 1/1000)
    (t : ZMod q) : ‖phi (orig ρ δ) t‖ ≤ fm (2 * t) := by
  apply le_of_sq_le_sq _ (fm_nonneg _)
  rw [fm_sq]
  refine (norm_phi_orig_sq_le hρ (by linarith) t).trans ?_
  have h₁ : δ ^ 2 ≤ (1/1000) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have h₂ : (0.99 : ℝ) ≤ (1-ρ) ^ 2 := by nlinarith
  have h₃ : (0.98 : ℝ) ≤ (1-ρ)^2 * (1 - 4*δ^2) := by nlinarith
  nlinarith [sn_nonneg (2 * t)]

/-- At a residue of order four the transform is small. -/
theorem norm_phi_order_four {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (t : ZMod q) (h₁ : 2 * t ≠ 0)
    (h₂ : 2 * (2 * t) = 0) : ‖phi (orig ρ δ) t‖ ≤ ρ + 2 * |δ| := by
  have e₁ : (stdAddChar (2 * t) : ℂ) = -1 := by
    have h₃ : (stdAddChar (2 * t) : ℂ) * stdAddChar (2 * t) = 1 := by
      rw [← AddChar.map_add_eq_mul, ← two_mul, h₂, AddChar.map_zero_eq_one]
    have h₄ : (stdAddChar (2 * t) : ℂ) ≠ 1 := by
      intro h
      apply h₁
      apply ZMod.injective_stdAddChar
      rw [h, AddChar.map_zero_eq_one]
    exact (mul_self_eq_one_iff.mp h₃).resolve_left h₄
  have e₂ : sn (2 * t) = 1 := by unfold sn; rw [e₁]; norm_num
  have e₃ : sn t = 1/2 := by
    have h₃ : (stdAddChar t : ℂ) * stdAddChar t = -1 := by
      rw [← AddChar.map_add_eq_mul, ← two_mul, e₁]
    set z := (stdAddChar t : ℂ)
    have hr := congrArg Complex.re h₃
    have hi := congrArg Complex.im h₃
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, neg_zero] at hr hi
    have h₄ : z.re * z.im = 0 := by linarith
    have h₅ : z.re = 0 := by
      rcases mul_eq_zero.mp h₄ with h | h
      · exact h
      · rw [h] at hr; nlinarith [sq_nonneg z.re]
    change (1 - z.re) / 2 = 1/2
    rw [h₅]; norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_phi_orig_sq, e₂, e₃]
  have h₃ : (1-ρ)^2 * |δ|^2 ≤ |δ|^2 := by
    apply mul_le_of_le_one_left (sq_nonneg _)
    nlinarith
  have h₄ : |δ|^2 = δ^2 := sq_abs δ
  have h₅ : 0 ≤ ρ * |δ| := mul_nonneg hρ (abs_nonneg _)
  nlinarith

theorem card_kernel_le (n : ℕ) (hn : 0 < n) :
    (univ.filter fun h : ZMod q => n • h = 0).card ≤ n := by
  have := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod q) hn
  convert this

/-- Doubling the frequency is at most two to one. -/
theorem sum_double_le (F : ZMod q → ℝ) (hF : ∀ g, 0 ≤ F g) (P : ZMod q → Prop)
    [DecidablePred P] :
    ∑ h ∈ univ.filter (fun h : ZMod q => P (2 * h)), F (2 * h) ≤
      2 * ∑ g ∈ univ.filter P, F g := by
  have hfib (g : ZMod q) : (univ.filter fun h : ZMod q => 2 * h = g).card ≤ 2 := by
    rcases (univ.filter fun h : ZMod q => 2 * h = g).eq_empty_or_nonempty with h | ⟨h₀, h₀'⟩
    · rw [h]; simp
    · refine le_trans (card_le_card_of_injOn (fun h => h - h₀) ?_ ?_) (card_kernel_le 2 two_pos)
      · intro h hh
        have h₁ := (mem_filter.mp hh).2
        have h₂ := (mem_filter.mp h₀').2
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [nsmul_eq_mul]
        push_cast
        rw [mul_sub, h₁, h₂, sub_self]
      · intro a _ b _ hab
        exact sub_left_injective hab
  rw [mul_sum]
  have hmap : ∀ h ∈ univ.filter (fun h : ZMod q => P (2 * h)), 2 * h ∈ univ.filter P :=
    fun h hh => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hh).2⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun g _ => ?_
  rw [sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2], sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hF g)
  have : (((univ.filter fun h : ZMod q => P (2 * h)).filter fun h => 2 * h = g).card) ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hfib g)
  exact_mod_cast this

/-- The probability of one column, by the order of the doubled frequency. -/
theorem column_le {l : Fin m → Fin 5 → ℝ} (hl : ∀ i, Law (l i)) (v : Fin m → ZMod q)
    (I : Finset (Fin m)) (hI : ∀ i ∈ I, ∀ t : ZMod q, ‖phi (l i) t‖ ≤ fm (2 * t)) {K : ℕ}
    {σ ω τ : ℝ} (hσ₀ : 0 ≤ σ) (hω₀ : 0 ≤ ω)
    (hσ : ∀ h : ZMod q, 2 * h ≠ 0 → 2 * (2 * h) = 0 → ∏ i, ‖phi (l i) (h * v i)‖ ≤ σ)
    (hω : ∀ h : ZMod q, 3 ≤ addOrderOf (2 * h) → addOrderOf (2 * h) < K →
      ∏ i, ‖phi (l i) (h * v i)‖ ≤ ω)
    (hτ : highSum K v I ≤ τ) :
    q * mass (weight l) (fun y => test v y = 0) ≤
      (if Odd q then 1 else 2 + 4*σ) + 2 * K^2 * ω + 2 * τ := by
  let G (h : ZMod q) : ℝ := ∏ i, ‖phi (l i) (h * v i)‖
  have hG₀ (h : ZMod q) : 0 ≤ G h := prod_nonneg fun _ _ => norm_nonneg _
  have hG₁ (h : ZMod q) : G h ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_phi_le_one (hl i) _
  have hGI (h : ZMod q) : G h ≤ ∏ i ∈ I, fm (2 * h * v i) := by
    calc G h ≤ ∏ i ∈ I, ‖phi (l i) (h * v i)‖ := by
          simp only [G]
          rw [← prod_mul_prod_compl I]
          exact mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
            (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_phi_le_one (hl i) _)
      _ ≤ _ := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => by
          have := hI i hi (h * v i)
          rwa [← mul_assoc] at this
  have hsplit (h : ZMod q) : G h ≤
      (if 2 * h = 0 then 1 else 0) + (if 2 * h ≠ 0 ∧ 2 * (2 * h) = 0 then σ else 0) +
      (if 3 ≤ addOrderOf (2 * h) ∧ addOrderOf (2 * h) < K then ω else 0) +
      (if K ≤ addOrderOf (2 * h) then ∏ i ∈ I, fm (2 * h * v i) else 0) := by
    have t₂ : 0 ≤ if 2 * h ≠ 0 ∧ 2 * (2 * h) = 0 then σ else 0 := by split <;> simp [hσ₀]
    have t₃ : 0 ≤ if 3 ≤ addOrderOf (2 * h) ∧ addOrderOf (2 * h) < K then ω else 0 := by
      split <;> simp [hω₀]
    have t₄ : 0 ≤ if K ≤ addOrderOf (2 * h) then ∏ i ∈ I, fm (2 * h * v i) else 0 := by
      split
      · exact prod_nonneg fun _ _ => fm_nonneg _
      · exact le_rfl
    by_cases h₁ : 2 * h = 0
    · rw [ite_eq_left h₁]; linarith [hG₁ h]
    have t₁ : (0:ℝ) ≤ if 2 * h = 0 then 1 else 0 := by split <;> norm_num
    by_cases h₂ : 2 * (2 * h) = 0
    · have : G h ≤ if 2 * h ≠ 0 ∧ 2 * (2 * h) = 0 then σ else 0 := by
        rw [ite_eq_left ⟨h₁, h₂⟩]; exact hσ h h₁ h₂
      linarith
    have h₃ : 3 ≤ addOrderOf (2 * h) := by
      have p₀ := addOrderOf_pos (2 * h)
      have p₁ : addOrderOf (2 * h) ≠ 1 := fun e => h₁ (AddMonoid.addOrderOf_eq_one_iff.mp e)
      have p₂ : addOrderOf (2 * h) ≠ 2 := fun e => h₂ (by
        have := addOrderOf_nsmul_eq_zero (2 * h)
        rw [e, nsmul_eq_mul] at this
        exact_mod_cast this)
      omega
    by_cases h₄ : addOrderOf (2 * h) < K
    · have : G h ≤ if 3 ≤ addOrderOf (2 * h) ∧ addOrderOf (2 * h) < K then ω else 0 := by
        rw [ite_eq_left ⟨h₃, h₄⟩]; exact hω h h₃ h₄
      linarith
    · have : G h ≤ if K ≤ addOrderOf (2 * h) then ∏ i ∈ I, fm (2 * h * v i) else 0 := by
        rw [ite_eq_left (not_lt.mp h₄)]; exact hGI h
      linarith
  refine (mass_test_le l v).trans ((sum_le_sum fun h _ => hsplit h).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have b₄ : ∑ h : ZMod q, (if K ≤ addOrderOf (2 * h) then ∏ i ∈ I, fm (2 * h * v i) else 0) ≤
      2 * τ := by
    rw [← sum_filter]
    refine (sum_double_le (fun g => ∏ i ∈ I, fm (g * v i))
      (fun g => prod_nonneg fun _ _ => fm_nonneg _) fun g => K ≤ addOrderOf g).trans ?_
    exact mul_le_mul_of_nonneg_left hτ (by norm_num)
  have b₃ : ∑ h : ZMod q, (if 3 ≤ addOrderOf (2 * h) ∧ addOrderOf (2 * h) < K then ω else 0) ≤
      2 * K^2 * ω := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hω₀
    have hsub : (univ.filter fun h : ZMod q => 3 ≤ addOrderOf (2 * h) ∧ addOrderOf (2 * h) < K) ⊆
        (range K).biUnion fun d => univ.filter fun h : ZMod q => 0 < d ∧ (2 * d) • h = 0 := by
      intro h hh
      obtain ⟨h₁, h₂⟩ := (mem_filter.mp hh).2
      refine mem_biUnion.mpr ⟨addOrderOf (2 * h), mem_range.mpr h₂, mem_filter.mpr ⟨mem_univ _,
        by omega, ?_⟩⟩
      have := addOrderOf_nsmul_eq_zero (2 * h)
      rw [nsmul_eq_mul] at this ⊢
      push_cast
      linear_combination this
    have h₁ : (univ.filter fun h : ZMod q => 3 ≤ addOrderOf (2 * h) ∧
        addOrderOf (2 * h) < K).card ≤ 2 * K^2 := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      refine (sum_le_card_nsmul _ _ (2 * K) fun d hd => ?_).trans ?_
      · have hd := mem_range.mp hd
        by_cases hd₀ : 0 < d
        · simp only [hd₀, true_and]
          exact (card_kernel_le _ (by omega)).trans (by omega)
        · simp [hd₀]
      · rw [card_range, smul_eq_mul]; exact le_of_eq (by ring)
    exact_mod_cast h₁
  have b₁₂ : ∑ h : ZMod q, (if 2 * h = 0 then (1:ℝ) else 0) +
      ∑ h : ZMod q, (if 2 * h ≠ 0 ∧ 2 * (2 * h) = 0 then σ else 0) ≤
        if Odd q then 1 else 2 + 4*σ := by
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have e₂ : (univ.filter fun h : ZMod q => 2 * h = 0) = univ.filter fun h => 2 • h = 0 := by
      ext h; simp [nsmul_eq_mul]
    by_cases ho : Odd q
    · have hu : IsUnit (2 : ZMod q) := by
        have : IsUnit ((2 : ℕ) : ZMod q) :=
          (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr ho)
        exact_mod_cast this
      have h₁ : (univ.filter fun h : ZMod q => 2 * h = 0) = {0} := by
        ext h; simp [hu.mul_right_eq_zero]
      have h₂ : (univ.filter fun h : ZMod q => 2 * h ≠ 0 ∧ 2 * (2 * h) = 0) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro h _ ⟨a, b⟩
        exact a (hu.mul_right_eq_zero.mp b)
      rw [ite_eq_left ho, h₁, h₂]
      simp
    · rw [ite_eq_right ho]
      have h₁ : ((univ.filter fun h : ZMod q => 2 * h = 0).card : ℝ) ≤ 2 := by
        rw [e₂]; exact_mod_cast card_kernel_le 2 two_pos
      have h₂ : ((univ.filter fun h : ZMod q => 2 * h ≠ 0 ∧ 2 * (2 * h) = 0).card : ℝ) ≤ 4 := by
        have : (univ.filter fun h : ZMod q => 2 * h ≠ 0 ∧ 2 * (2 * h) = 0).card ≤ 4 := by
          refine le_trans (card_le_card fun h hh => ?_) (card_kernel_le 4 (by norm_num))
          have := (mem_filter.mp hh).2.2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [nsmul_eq_mul]
          push_cast
          linear_combination this
        exact_mod_cast this
      have := mul_le_mul_of_nonneg_right h₂ hσ₀
      linarith
  linarith

/-- A frequency of order d acts as zero exactly on the multiples of d. -/
theorem freq_mul_eq_zero (g x : ZMod q) : g * x = 0 ↔ addOrderOf g ∣ x.val := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- Every frequency of small order moves many coordinates. -/
def Spread (γ : ℝ) (K : ℕ) (v : Fin m → ZMod q) : Prop :=
  ∀ g : ZMod q, 3 ≤ addOrderOf g → addOrderOf g < K →
    γ * m ≤ ((univ.filter fun i => g * v i ≠ 0).card : ℝ)

theorem sn_ge_order {t : ZMod q} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) (hdt : d • t = 0) :
    4 / (d:ℝ)^2 ≤ sn t := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  refine le_trans ?_ (sn_ge t)
  have h₁ : (q : ℤ) ∣ d * t.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← nsmul_eq_mul]
    exact hdt
  have h₂ : t.valMinAbs ≠ 0 := fun h => ht ((ZMod.valMinAbs_eq_zero t).mp h)
  have h₃ : (q : ℤ) ≤ |d * t.valMinAbs| :=
    Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by exact_mod_cast hd.ne') h₂)) ((dvd_abs _ _).mpr h₁)
  have h₄ : (q : ℝ) ≤ d * |(t.valMinAbs : ℝ)| := by
    have : (q : ℝ) ≤ |(d : ℝ) * (t.valMinAbs : ℝ)| := by exact_mod_cast h₃
    rwa [abs_mul, abs_of_pos hd₀] at this
  have h₅ : 1 / (d:ℝ) ≤ |(t.valMinAbs : ℝ) / q| := by
    rw [abs_div, abs_of_pos hq₀, div_le_div_iff₀ hd₀ hq₀]
    linarith
  have h₆ := pow_le_pow_left₀ (by positivity) h₅ 2
  rw [sq_abs, div_pow, one_pow] at h₆
  calc 4 / (d:ℝ)^2 = 4 * (1 / (d:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₆ (by norm_num)

/-- The product at a frequency of small order. -/
theorem low_product_le {K : ℕ} (v : Fin m → ZMod q) (I : Finset (Fin m)) {s : ℝ} (g : ZMod q)
    (hg : 3 ≤ addOrderOf g) (hg' : addOrderOf g < K)
    (hs : s ≤ ((I.filter fun i => g * v i ≠ 0).card : ℝ)) :
    ∏ i ∈ I, fm (g * v i) ≤ Real.exp (-(s / (K:ℝ)^2)) := by
  have hK₀ : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h₁ (i : Fin m) : fm (g * v i) ≤ Real.exp (-(if g * v i ≠ 0 then 1/(K:ℝ)^2 else 0)) := by
    by_cases h : g * v i = 0
    · rw [ite_eq_right (not_not.mpr h), neg_zero, Real.exp_zero]; exact fm_le_one _
    · rw [ite_eq_left h]
      have h₂ := fm_pow_le (g * v i) 1
      rw [pow_one] at h₂
      refine h₂.trans (Real.exp_le_exp.mpr ?_)
      have hd₀ : (0:ℝ) < addOrderOf g := by exact_mod_cast (by omega : 0 < addOrderOf g)
      have h₃ := sn_ge_order h (d := addOrderOf g) (by omega) (by
        rw [nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero, zero_mul])
      have h₄ : 4 / (K:ℝ)^2 ≤ 4 / (addOrderOf g : ℝ)^2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact pow_le_pow_left₀ hd₀.le (by exact_mod_cast hg'.le) 2
      have h₅ : 4 / (K:ℝ)^2 = 4 * (1/(K:ℝ)^2) := by ring
      have h₆ : 0 < 1/(K:ℝ)^2 := by positivity
      push_cast
      linarith
  refine (prod_le_prod₀ (fun _ _ => fm_nonneg _) fun i _ => h₁ i).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [sum_neg_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  exact neg_le_neg (div_le_div_of_nonneg_right hs (by positivity))

end FiniteMath.SecondTerm
end
