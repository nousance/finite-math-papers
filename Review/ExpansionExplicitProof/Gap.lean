module

public import Review.ExpansionExplicitProof.Expansion
public import Review.ExpansionProof.Support

@[expose] public section

/-! # Fair masses just below a dyadic cutoff

A fair mass is a multiple of 2^(-s), where s counts the active coordinates. The
support bound applied to half the cutoff then leaves an explicit gap. -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Module Expansion Expansion.Strips Expansion.Pivot
open scoped Classical

variable {m k : ℕ}

/-- The fair mass is a dyadic rational whose exponent is the number of active labels. -/
theorem fair_dyadic (V : Core.Space m) :
    ∃ N : ℕ, fair V = N / 2 ^ (active V).card := by
  have h : fair V = wordMass 0 (1/2) (1/2) (activeTest V) := by
    rw [← actual_restrict (by norm_num : (0 : ℝ) + 1/2 + 1/2 = 1)]
    exact (Core.column_fair V).symm
  have hy (y : Word (active V).card) : colMass 0 (1/2) (1/2) y =
      if ∀ i, y i ≠ 0 then (1/2 : ℝ) ^ (active V).card else 0 := by
    unfold colMass
    split
    · next h =>
      rw [prod_congr rfl (g := fun _ => (1/2 : ℝ)) fun i _ => ?_, prod_const, card_univ,
        Fintype.card_fin]
      have hi := h i
      generalize y i = u at hi ⊢
      fin_cases u <;> simp at hi ⊢
    · next h =>
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  refine ⟨(univ.filter fun y : Word (active V).card => activeTest V y ∧ ∀ i, y i ≠ 0).card, ?_⟩
  rw [h, wordMass, card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [hy, one_div_pow]
  by_cases h₁ : activeTest V y <;> by_cases h₂ : ∀ i, y i ≠ 0 <;> simp [h₁, h₂]

/-- Below 2^(-h), a mass on at most s ≥ h active labels loses at least 2^(-s). -/
theorem fair_gap {h s : ℕ} {V : Core.Space m} (hs : (active V).card ≤ s) (hh : h ≤ s)
    (hf : fair V < (1/2)^h) : fair V ≤ (1/2)^h - (1/2)^s := by
  obtain ⟨N, hN⟩ := fair_dyadic V
  have hp : (0:ℝ) < 2^s := by positivity
  have h₁ : fair V * 2^s = (N * 2^(s - (active V).card) : ℕ) := by
    rw [hN, ← Nat.add_sub_of_le hs, pow_add]
    push_cast
    rw [Nat.add_sub_cancel_left]
    field_simp
  have h₂ : (1/2 : ℝ)^h * 2^s = (2^(s-h) : ℕ) := by
    rw [← Nat.add_sub_of_le hh, pow_add, Nat.add_sub_cancel_left, ← mul_assoc, ← mul_pow]
    norm_num
  have h₃ : (1/2 : ℝ)^s * 2^s = 1 := by rw [← mul_pow]; norm_num
  have h₄ := mul_lt_mul_of_pos_right hf hp
  rw [h₁, h₂] at h₄
  have h₅ : N * 2^(s - (active V).card) + 1 ≤ 2^(s-h) := by exact_mod_cast h₄
  refine le_of_mul_le_mul_right ?_ hp
  rw [sub_mul, h₁, h₂, h₃, le_sub_iff_add_le]
  exact_mod_cast h₅

/-- The largest active support at half the endpoint cutoff. -/
def reach (n : ℕ) : ℕ := (Icc 1 n).sup fun d => d * ell (n+1-d)

theorem le_reach {n : ℕ} (hn : 1 ≤ n) : n ≤ reach n := by
  have h : 1 ≤ ell 1 := (ell_isGreatest le_rfl).1.1
  refine le_trans ?_ (le_sup (f := fun d => d * ell (n+1-d)) (mem_Icc.mpr ⟨hn, le_rfl⟩))
  rw [Nat.add_sub_cancel_left]
  exact Nat.le_mul_of_pos_right _ h

/-- Every fair mass at least 2^(-n) uses at most `reach n` coordinates. -/
theorem active_le_reach {n : ℕ} {V : Core.Space m} (hf : (1/2 : ℝ)^n ≤ fair V) :
    (active V).card ≤ reach n := by
  have h := active_card_le hf
  have hd := codim_le_of_le_fair hf
  rcases Nat.eq_zero_or_pos (m - finrank ℝ V) with h₀ | h₀
  · rw [h₀, zero_mul] at h
    exact h.trans (Nat.zero_le _)
  · exact h.trans (le_sup (f := fun d => d * ell (n+1-d)) (mem_Icc.mpr ⟨h₀, hd⟩))

/-- The general gap below the endpoint cutoff 2^(-n). -/
theorem general_gap (n : ℕ) :
    FairGap ((1/2)^n) (max ((1/2)^(n+1)) ((1/2)^n - (1/2)^reach (n+1))) 0 := by
  intro m V _ hf
  rcases le_or_gt ((1/2 : ℝ)^(n+1)) (fair V) with h | h
  · exact le_max_of_le_right (fair_gap (active_le_reach h)
      ((Nat.le_succ n).trans (le_reach (Nat.succ_pos n))) hf)
  · exact le_max_of_le_left h.le

/-! ### The sharper support bound at deficit two -/

theorem mu_succ (s : ℕ) : mu (s+1) ≤ mu s := by
  have h : (s+1).choose ((s+1)/2) ≤ 2 * s.choose (s/2) := by
    rcases Nat.eq_zero_or_pos ((s+1)/2) with h | h
    · rw [h, Nat.choose_zero_right]
      exact (Nat.choose_pos (Nat.div_le_self s 2)).trans_le (Nat.le_mul_of_pos_left _ two_pos)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hj, Nat.choose_succ_succ, two_mul]
      exact Nat.add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)
  unfold mu
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : ((s+1).choose ((s+1)/2) : ℝ) ≤ 2 * s.choose (s/2) := by exact_mod_cast h
  calc
    _ ≤ (2 * s.choose (s/2) : ℝ) * 2^s := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem mu_antitone : Antitone mu := antitone_nat_of_succ_le mu_succ

/-- A single normalized equation of length s costs μ(s), and every other pivot 1/2. -/
theorem fair_le_mu {V : Core.Space m} (P : Core.Chart V k) (i : Fin m) (hd : 1 ≤ m - k) :
    fair V ≤ (1/2)^(m-k-1) * mu ((used (P.form i)).card + 1) := by
  have hk : k ≤ m := by simpa using Fintype.card_le_of_embedding P.idx
  have hs : (used (P.form i)).card ≤ k := by simpa using card_le_univ (used (P.form i))
  have h : ((Core.accepted V).card : ℝ) ≤ ((((used (P.form i)).card + 1).choose
      (((used (P.form i)).card + 1)/2) * 2^(k+1-((used (P.form i)).card + 1)) : ℕ) : ℝ) := by
    exact_mod_cast chart_count P i
  have hs' : (used (P.form i)).card + 1 ≤ k+1 := Nat.succ_le_succ hs
  unfold fair mu
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  generalize (used (P.form i)).card + 1 = s at hs' ⊢
  have he : (2 : ℝ)^m = 2^(m-k-1) * (2^s * 2^(k+1-s)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [he]
  push_cast
  rw [one_div_pow]
  field_simp

private theorem pivot_length {V : Core.Space m} (P : Core.Chart V k) (i : Fin m) {d L : ℕ}
    (hd : m - k = d+1) (hL : (1/2 : ℝ)^d * mu (L+1) < 127/1024) (hf : 127/1024 ≤ fair V) :
    (Pivot.support P i).card ≤ L := by
  have h := fair_le_mu P i (by omega)
  rw [hd, Nat.add_sub_cancel] at h
  refine (card_insert_le _ _).trans ?_
  rw [card_image_of_injective _ P.idx.injective]
  by_contra! hs
  have := mul_le_mul_of_nonneg_left (mu_antitone hs) (by positivity : 0 ≤ (1/2 : ℝ)^d)
  linarith

/-- For codimension at least two and mass at least 127/1024, at most 16 labels are active. -/
theorem active_le_sixteen {V : Core.Space m} (hV : finrank ℝ V + 2 ≤ m)
    (hf : 127/1024 ≤ fair V) : (active V).card ≤ 16 := by
  obtain ⟨P⟩ := Core.exists_chart V
  have hd₃ : m - finrank ℝ V ≤ 3 := by
    by_contra! h
    have hc : ((Core.accepted V).card : ℝ) ≤ 2 ^ finrank ℝ V := by
      exact_mod_cast Core.card_le V
    have hp : (2 : ℝ) ^ finrank ℝ V * 2^4 ≤ 2^m := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hf' : fair V ≤ 1/16 := by
      unfold fair
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hcard (L : ℕ) (h : ∀ i, (Pivot.support P i).card ≤ L) :
      (active V).card ≤ (m - finrank ℝ V) * L := by
    refine (card_le_card (active_subset P)).trans ?_
    have h' := card_biUnion_le_card_mul (pivots P) (Pivot.support P) L (fun i _ => h i)
    rwa [card_pivots] at h'
  rcases (by omega : m - finrank ℝ V = 2 ∨ m - finrank ℝ V = 3) with hd | hd
  · have h := hcard 8 fun i => pivot_length P i (d := 1) hd
      (by norm_num [mu, Nat.choose]) hf
    rwa [hd] at h
  · have h := hcard 2 fun i => pivot_length P i (d := 2) hd
      (by norm_num [mu, Nat.choose]) hf
    rw [hd] at h
    omega

/-- The gap below 1/8 at codimension at least two. -/
theorem two_gap : FairGap ((1/2)^3) (1/8 - 1/2^16) 2 := by
  intro m V hV hf
  rcases le_or_gt (127/1024) (fair V) with h | h
  · refine (fair_gap (active_le_sixteen hV h) (by norm_num) hf).trans ?_
    norm_num
  · refine h.le.trans ?_
    norm_num

/-! ### The remainder bases of Theorems 1 and 2 -/

/-- The remainder base θ in Theorem 1. -/
def θ : ℝ := 1/8 * Real.exp (-z)

/-- The remainder base in Theorem 2 at deficits a and b. -/
def remainder (a b : ℕ) : ℝ :=
  (1/2)^(a+b-1) * Real.exp (-min z ((1/2)^reach (a+b)))

private theorem exp_lt {x : ℝ} (hx : 0 < x) : 1 - 2*x < Real.exp (-x) := by
  linarith only [Real.add_one_le_exp (-x), hx]

private theorem z_pos : 0 < z := by unfold z; norm_num

theorem theta_bounds : 0 < θ ∧ θ < 1/8 ∧ 1/8 - 1/2^16 < θ ∧ (1/2)^3 * Real.exp (-(2*z)) < θ := by
  have h₁ : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith [z_pos])
  have h₂ : Real.exp (-(2*z)) < Real.exp (-z) := Real.exp_lt_exp.mpr (by linarith [z_pos])
  have h₃ := exp_lt z_pos
  have h₄ : z ≤ 1/2^16 := by unfold z; norm_num
  unfold θ
  refine ⟨by positivity, by linarith, by linarith, by linarith⟩

theorem remainder_bounds (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let B := (1/2 : ℝ)^(a+b-1)
    0 < remainder a b ∧ remainder a b < B ∧
      max ((1/2)^(a+b)) (B - (1/2)^reach (a+b)) < remainder a b ∧
      B * Real.exp (-(2*z)) < remainder a b := by
  intro B
  have hB : 0 < B := by positivity
  have hB' : B ≤ 1/2 := by
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show 1 ≤ a+b-1 by omega)
    rwa [pow_one] at h
  have hx : 0 < (1/2 : ℝ)^reach (a+b) := by positivity
  let x := min z ((1/2)^reach (a+b))
  have hx₀ : 0 < x := lt_min z_pos hx
  have hxz : x ≤ z := min_le_left _ _
  have hxr : x ≤ (1/2 : ℝ)^reach (a+b) := min_le_right _ _
  have h₁ : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h₂ : Real.exp (-(2*z)) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith [z_pos])
  have h₃ := exp_lt hx₀
  have hz : z ≤ 1/4 := by unfold z; norm_num
  have hhalf : (1/2 : ℝ)^(a+b) = B * (1/2) := by
    unfold B
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  refine ⟨by unfold remainder; positivity, mul_lt_of_lt_one_right hB h₁,
    max_lt ?_ ?_, mul_lt_mul_of_pos_left h₂ hB⟩
  · rw [hhalf]
    exact mul_lt_mul_of_pos_left (by linarith) hB
  · refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h₃ hB)
    have := mul_le_mul_of_nonneg_right hB' hx₀.le
    linarith

end FiniteMath.Boundary.Explicit
end
