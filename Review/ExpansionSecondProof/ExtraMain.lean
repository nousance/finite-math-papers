module

public import Review.ExpansionSecondProof.ExtraOther

@[expose] public section

/-! # The probability of an extra vertex -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n r : ℕ}

/-- The base below 3/4. -/
def nu : ℝ := 3/4 * Real.exp (-(1/10^12))

theorem nu_lt : nu < 3/4 := by
  unfold nu
  have : Real.exp (-(1/10^12 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

theorem nu_gt : 0.74 < nu := by
  unfold nu
  have := Real.add_one_le_exp (-(1/10^12 : ℝ))
  linarith

theorem theta_nu : theta / nu < 1/2 := by
  rw [div_lt_iff₀ (lt_trans (by norm_num) nu_gt)]
  unfold theta nu
  have : Real.exp (-(5/10^12 : ℝ)) < Real.exp (-(1/10^12)) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Extra vertices that are not signed triples are rare, uniformly in the number of rows. -/
theorem other_window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    (n:ℝ) * δ^2 ≤ T → ∀ r < n,
      mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) Other ≤ 4 * nu^n := by
  obtain ⟨w₁, hw₁, h₁⟩ := two_terms_window T
  obtain ⟨w₂, hw₂, hw₂'⟩ : ∃ w₂ > 0, theta / nu < 1/2 - 2*w₂ :=
    ⟨(1/2 - theta/nu)/4, by linarith [theta_nu], by linarith [theta_nu]⟩
  refine ⟨min w₁ (min w₂ (1/1000)), lt_min hw₁ (lt_min hw₂ (by norm_num)), ?_⟩
  filter_upwards [h₁, eventually_ge_atTop 1,
    eventually_absorb 20 5 1 (a := 0.501) (b := nu) (by norm_num) (lt_trans (by norm_num) nu_gt)]
    with n h₁ hn a₁ ρ δ hρ hρ' hδ hT r hrn
  simp only [le_min_iff] at hρ' hδ
  obtain ⟨r₁, r₂, r₃⟩ := hρ'
  obtain ⟨d₁, d₂, d₃⟩ := hδ
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hr : r ≤ m := by omega
  rw [Nat.add_sub_cancel] at a₁
  set w := min w₂ (1/1000) with hw
  have hW : Win w ρ δ := ⟨hρ, le_min r₂ r₃, le_min d₂ d₃⟩
  have hw' : w ≤ 1/1000 := min_le_right _ _
  have hw'' : w ≤ w₂ := min_le_left _ _
  have hl := hW.law (by linarith)
  have hc (a) : entry3 ρ δ a ≤ 0.501 := (hW.letter_le (by linarith) a).trans (by linarith)
  have hrow := Law.weight (ι := Fin (m+1)) fun _ => hl
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hrow
  have e₁ : mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun M => Other (smp hr M)) =
      mass (weight fun _ : Fin r => weight fun _ : Fin (m+1) => entry3 ρ δ) Other :=
    mass_marginal' hrow (Fin.castLEEmb (Nat.le_succ_of_le hr)) Other
  rw [← e₁, mass_split _ (fun M => Hits (Q (m+1) 2 ∪ Q (m+1) 4) (app hr M))]
  have g₁ := mass_hits_app hl hc (by norm_num) (by norm_num) hr
  have g₂ := mass_fresh_vertex hW hw' hr
  have g₃ := (le_abs_self _).trans (h₁ ρ δ hρ r₁ d₁ hT).2.2.2
  have hnu : 0 < nu := lt_trans (by norm_num) nu_gt
  have g₄ : mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun M => Other (smp hr M) ∧ ¬ Hits (Q (m+1) 2 ∪ Q (m+1) 4) (app hr M)) ≤ 3 * nu^(m+1) := by
    have h₂ := g₂.trans g₃
    have h₃ : (theta/nu)^(m+1) ≤ (1/2 - 2*w)^(m+1) :=
      pow_le_pow_left₀ (div_nonneg (lt_trans (by norm_num) theta_gt).le hnu.le) (by linarith) _
    have h₄ := (mul_le_mul_of_nonneg_right h₃ (mass_nonneg hlaw.nonneg
      (fun M => Other (smp hr M) ∧ ¬ Hits (Q (m+1) 2 ∪ Q (m+1) 4) (app hr M)))).trans h₂
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h₄
    have hth : 0 < theta^(m+1) := pow_pos (lt_trans (by norm_num) theta_gt) _
    refine le_of_mul_le_mul_left ?_ hth
    linarith
  have g₅ : (10 * ((m+1:ℕ):ℝ)^0 * (((m+1:ℕ):ℝ)+1)^4) * (((m+1:ℕ):ℝ) + 2) * 0.501^m ≤
      20 * (((m+1:ℕ):ℝ)+1)^5 * 0.501^m := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h0 : (0:ℝ) ≤ ((m+1:ℕ):ℝ) := Nat.cast_nonneg _
    have h1 : (0:ℝ) ≤ (((m+1:ℕ):ℝ)+1)^4 := by positivity
    rw [pow_zero, mul_one, pow_succ _ 4]
    nlinarith
  linarith

/-! ## Success and copies -/

/-- The combination with coefficients z of the rows of A. -/
def comb (z : Fin r → ℤ) (A : Fin r → Fin n → Fin 3) (j : Fin n) : ℤ := dot3 z (flip3 A j)

/-- A triple whose sum is a row or its negative. -/
def Copy (A : Fin r → Fin n → Fin 3) : Prop := ∃ q ∈ Q r 3, ∃ i, ∃ s : Bool,
  ∀ j, comb (lv q) A j = bv s * letter3 (A i j)

theorem bv_abs (b : Bool) : |bv b| = 1 := by cases b <;> simp [bv]

theorem exists_bv {s : ℤ} (h : |s| = 1) : ∃ b, bv b = s := by
  rcases (abs_eq (by norm_num)).mp h with h | h
  · exact ⟨true, by rw [h]; rfl⟩
  · exact ⟨false, by rw [h]; rfl⟩

theorem copy_le {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c) :
    mass (weight fun _ : Fin r => weight fun _ : Fin n => l) Copy ≤ (8 * (r:ℝ)^4) * c^n := by
  have hrow := Law.weight (ι := Fin r) fun _ => hl
  have hlaw := Law.weight (ι := Fin r) fun _ => Law.weight (ι := Fin n) fun _ => hl
  refine (mass_mono hlaw.nonneg (F := fun A => ∃ p ∈ Q r 3 ×ˢ (univ : Finset (Fin r × Bool)),
    ∀ j, comb (lv p.1) A j = bv p.2.2 * letter3 (A p.2.1 j)) fun A hA => ?_).trans ?_
  · obtain ⟨q, hq, i, s, h⟩ := hA
    exact ⟨(q, i, s), mem_product.mpr ⟨hq, mem_univ _⟩, h⟩
  refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := c^n) fun p hp => ?_).trans ?_
  · obtain ⟨q, i, s⟩ := p
    have hq := (mem_product.mp hp).1
    dsimp only at hq ⊢
    let z (k : Fin r) : ℤ := lv q k - if k = i then bv s else 0
    have hz : z ≠ 0 := by
      obtain ⟨k, hk, hki⟩ : ∃ k ∈ q.1, k ≠ i :=
        exists_mem_ne (by rw [(mem_Q.mp hq).1]; norm_num) i
      intro h0
      have := congrFun h0 k
      simp only [z] at this
      rw [ite_eq_right hki, sub_zero] at this
      exact lv_ne.mpr hk this
    have hdot (y : Fin r → Fin 3) : dot3 z y = dot3 (lv q) y - bv s * letter3 (y i) := by
      unfold dot3
      simp only [z, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    refine (mass_mono hlaw.nonneg (F := fun A => ∀ j, dot3 z (flip3 A j) = 0) fun A hA j => ?_).trans ?_
    · rw [hdot]; exact sub_eq_zero.mpr (hA j)
    · exact (le_of_eq (mass_columns fun y => dot3 z y = 0)).trans
        (pow_le_pow_left₀ (mass_nonneg hrow.nonneg _) (mass_dot3_le hl hc hc₀ z hz 0) _)
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    have := mul_le_mul_of_nonneg_right (card_Q3_le r) (show (0:ℝ) ≤ r*2 by positivity)
    calc _ ≤ 4 * (r:ℝ)^3 * (r*2) := this
      _ = _ := by ring

theorem suc_inSpan {A : Fin r → Fin n → Fin 3} {z : Fin r → ℤ} {y : Fin n → Fin 3} {s : ℤ}
    (h : ∀ j, letter3 (y j) = s * comb z A j) : InSpan A y := by
  refine ⟨fun i => (s * z i : ℤ), fun j => ?_⟩
  rw [h j]
  unfold comb dot3 flip3
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The word of a successful combination with sign s. -/
def wordOf (s : ℤ) (z : Fin r → ℤ) (A : Fin r → Fin n → Fin 3) (j : Fin n) : Fin 3 :=
  if s * comb z A j = 1 then 1 else 2

theorem wordOf_spec {s : ℤ} (hs : |s| = 1) {z : Fin r → ℤ} {A : Fin r → Fin n → Fin 3}
    (h : Suc z A) (j : Fin n) : letter3 (wordOf s z A j) = s * comb z A j := by
  have : |s * comb z A j| = 1 := by rw [abs_mul, hs, one_mul]; exact h j
  unfold wordOf
  rcases (abs_eq (by norm_num)).mp this with h | h <;> rw [h] <;> simp [letter3]

/-- Outside copies, both signs of a successful triple are extra. -/
theorem extra_of_suc {A : Fin r → Fin n → Fin 3} (hA : ¬ Copy A) {q : Lab r} (hq : q ∈ Q r 3)
    (h : Suc (lv q) A) {s : ℤ} (hs : |s| = 1) {y : Fin n → Fin 3}
    (hy : ∀ j, letter3 (y j) = s * comb (lv q) A j) : Extra A y := by
  refine ⟨fun j hj => ?_, suc_inSpan hy, fun i t ht hcopy => hA ?_⟩
  · have h₁ := hy j
    rw [hj] at h₁
    have h₂ : |s * comb (lv q) A j| = 1 := by rw [abs_mul, hs, one_mul]; exact h j
    rw [← h₁] at h₂
    simp [letter3] at h₂
  · obtain ⟨b, hb⟩ := exists_bv (s := s * t) (by rw [abs_mul, hs, ht, one_mul])
    refine ⟨q, hq, i, b, fun j => ?_⟩
    have h₁ : s * comb (lv q) A j = t * letter3 (A i j) := (hy j).symm.trans (hcopy j)
    have h₂ : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    rw [hb]
    linear_combination s * h₁ - comb (lv q) A j * h₂

/-- The exceptional samples. -/
def Exc (A : Fin r → Fin n → Fin 3) : Prop :=
  (Other A ∨ Copy A) ∨ ∃ q ∈ Q r 3, ∃ q' ∈ Q r 3, q ≠ q' ∧ Suc (lv q) A ∧ Suc (lv q') A

/-- The probability of an extra vertex and of the exceptional samples. -/
theorem extra_window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    (n:ℝ) * δ^2 ≤ T → ∀ r < n,
      |mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) (fun A => ∃ y, Extra A y) -
        tripleMean ρ δ r n| ≤ 6 * nu^n ∧
      mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) Exc ≤ 6 * nu^n := by
  obtain ⟨w₁, hw₁, h₁⟩ := other_window T
  refine ⟨min w₁ (1/1000), lt_min hw₁ (by norm_num), ?_⟩
  have hnu : (0.65:ℝ) < nu := lt_trans (by norm_num) nu_gt
  filter_upwards [h₁, eventually_absorb 16 6 0 (a := 0.65) (b := nu) (by norm_num) hnu,
    eventually_absorb 8 4 0 (a := 0.501) (b := nu) (by norm_num) (lt_trans (by norm_num) hnu)]
    with n h₁ a₁ a₂ ρ δ hρ hρ' hδ hT r hrn
  rw [Nat.sub_zero] at a₁ a₂
  have hW : Win (1/1000) ρ δ := ⟨hρ, hρ'.trans (min_le_right _ _), hδ.trans (min_le_right _ _)⟩
  have hl := hW.law (by norm_num)
  have hc (a) : entry3 ρ δ a ≤ 0.501 := (hW.letter_le (by norm_num) a).trans (by norm_num)
  have hlaw := Law.weight (ι := Fin r) fun _ => Law.weight (ι := Fin n) fun _ => hl
  have g₁ := h₁ ρ δ hρ (hρ'.trans (min_le_left _ _)) (hδ.trans (min_le_left _ _)) hT r hrn
  have hrn' : (r:ℝ) ≤ (n:ℝ)+1 := by
    have : (r:ℝ) ≤ n := by exact_mod_cast hrn.le
    linarith
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have g₂ : mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) Copy ≤ nu^n := by
    refine (copy_le hl hc (by norm_num)).trans (le_trans ?_ a₂)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrn' 4) (by norm_num)
  have hcard : ((Q r 3).card : ℝ)^2 ≤ 16 * ((n:ℝ)+1)^6 := by
    calc _ ≤ (4 * (r:ℝ)^3)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_Q3_le r) 2
      _ = 16 * (r:ℝ)^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrn' 6) (by norm_num)
  have g₃ := bonferroni hlaw.nonneg (Q r 3) (fun q A => Suc (lv q) A) (b := (0.65:ℝ)^n)
    (by positivity) fun q hq q' hq' hne => two_suc hW le_rfl hq hq' hne
  rw [sum_suc hl] at g₃
  have g₄ : ((Q r 3).card : ℝ)^2 * 0.65^n ≤ nu^n :=
    (mul_le_mul_of_nonneg_right hcard (by positivity)).trans a₁
  have g₅ : mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ)
      (fun A => ∃ q ∈ Q r 3, ∃ q' ∈ Q r 3, q ≠ q' ∧ Suc (lv q) A ∧ Suc (lv q') A) ≤ nu^n := by
    refine (mass_mono hlaw.nonneg (F := fun A => ∃ p ∈ (Q r 3).offDiag,
      Suc (lv p.1) A ∧ Suc (lv p.2) A) fun A hA => ?_).trans ?_
    · obtain ⟨q, hq, q', hq', hne, h⟩ := hA
      exact ⟨(q, q'), mem_offDiag.mpr ⟨hq, hq', hne⟩, h⟩
    · refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := (0.65:ℝ)^n) fun p hp => ?_).trans
        (le_trans ?_ g₄)
      · obtain ⟨h₁, h₂, h₃⟩ := mem_offDiag.mp hp
        exact two_suc hW le_rfl h₁ h₂ h₃
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [offDiag_card]
        calc (((Q r 3).card * (Q r 3).card - (Q r 3).card : ℕ) : ℝ) ≤
              (((Q r 3).card * (Q r 3).card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
          _ = _ := by push_cast; ring
  constructor
  · have u₁ : mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ)
        (fun A => ∃ y, Extra A y) ≤
        mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ)
          (fun A => ∃ q ∈ Q r 3, Suc (lv q) A) +
        mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) Other := by
      refine (mass_mono hlaw.nonneg fun A hA => ?_).trans (mass_or_le hlaw.nonneg _ _)
      obtain ⟨y, hy⟩ := hA
      by_cases ht : TriOf A y
      · obtain ⟨q, hq, s, hs, h⟩ := ht
        refine Or.inl ⟨q, hq, fun j => ?_⟩
        have h₁ := congrArg abs (h j)
        rw [abs_mul, hs, one_mul] at h₁
        rw [← h₁]
        have := hy.1 j
        revert this
        generalize y j = a
        fin_cases a <;> simp [letter3]
      · exact Or.inr ⟨y, hy, ht⟩
    have u₂ : mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ)
          (fun A => ∃ q ∈ Q r 3, Suc (lv q) A) ≤
        mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) (fun A => ∃ y, Extra A y) +
        mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) Copy := by
      refine (mass_mono hlaw.nonneg fun A hA => ?_).trans (mass_or_le hlaw.nonneg _ _)
      obtain ⟨q, hq, h⟩ := hA
      by_cases hC : Copy A
      · exact Or.inr hC
      · exact Or.inl ⟨wordOf 1 (lv q) A,
          extra_of_suc hC hq h (s := 1) (by norm_num) (wordOf_spec (by norm_num) h)⟩
    rw [abs_le] at g₃ ⊢
    have : (0:ℝ) ≤ nu^n := pow_nonneg (by linarith) n
    constructor <;> linarith
  · have v₁ := mass_or_le hlaw.nonneg (fun A : Fin r → Fin n → Fin 3 => Other A ∨ Copy A)
      (fun A => ∃ q ∈ Q r 3, ∃ q' ∈ Q r 3, q ≠ q' ∧ Suc (lv q) A ∧ Suc (lv q') A)
    have v₂ := mass_or_le hlaw.nonneg (Other (r := r) (n := n)) Copy
    change mass _ (fun A => (Other A ∨ Copy A) ∨ _) ≤ _
    linarith

theorem tk_fair {j : ℕ} (hj : j ≤ 3) : tk 0 0 j = 3/4 := by
  unfold tk
  rw [fair_mass, Fintype.card_fin]
  have : (univ.filter fun b : Fin 3 → Bool =>
      |∑ i : Fin 3, (if (i:ℕ) < j then -1 else 1) * letter3 (sg (b i))| = 1).card = 6 := by
    interval_cases j <;> decide
  refine Eq.trans (congrArg (fun k : ℕ => (k:ℝ) * (1/2)^3) (Eq.trans ?_ this)) (by norm_num)
  congr!

theorem tripleMean_fair (r n : ℕ) : tripleMean 0 0 r n = 4 * r.choose 3 * (3/4)^n := by
  unfold tripleMean
  rw [tk_fair (by norm_num), tk_fair (by norm_num)]; ring

end FiniteMath.SecondTerm
end
