module

public import Review.ExpansionSecondProof.Exclude
public import Review.ExpansionSecondProof.Typical

@[expose] public section

/-! # Counting after fixing the positions of the zeros -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- A product of mixtures is a mixture of products. -/
theorem weight_mix {ι R S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] (β : ι → S → ℝ)
    (l : ι → S → R → ℝ) (A : ι → R) :
    weight (fun i r => ∑ s, β i s * l i s r) A =
      ∑ B : ι → S, weight β B * weight (fun i => l i (B i)) A := by
  unfold weight
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun B _ => prod_mul_distrib

variable {m N : ℕ}

/-- The letter law given the mask: a zero or an unbiased nonzero sign up to δ. -/
def lam (δ : ℝ) (b : Bool) : Fin 5 → ℝ := orig (if b then 1 else 0) δ

theorem law_lam {δ : ℝ} (hδ : |δ| ≤ 1/1000) (b : Bool) : Law (lam δ b) := by
  apply law_orig <;> first | (split <;> norm_num) | linarith

theorem orig_split (ρ δ : ℝ) (a : Fin 5) : orig ρ δ a = ∑ b, bern ρ b * lam δ b a := by
  rw [Fintype.sum_bool]
  fin_cases a <;> simp [orig, bern, lam]

/-- The law of the positions of the zeros. -/
def maskLaw (ρ : ℝ) (m N : ℕ) : (Fin N → Fin m → Bool) → ℝ :=
  weight fun _ : Fin N => weight fun _ : Fin m => bern ρ

/-- The conditional law of the columns. -/
def condLaw (δ : ℝ) (μ : Fin N → Fin m → Bool) : (Fin N → Fin m → Fin 5) → ℝ :=
  weight fun j => weight fun i => lam δ (μ j i)

theorem mask_split (ρ δ : ℝ) (x : Fin N → Fin m → Fin 5) :
    weight (fun _ : Fin N => origCol ρ δ m) x = ∑ μ, maskLaw ρ m N μ * condLaw δ μ x := by
  have h₁ : origCol ρ δ m = fun y => ∑ ν : Fin m → Bool,
      weight (fun _ : Fin m => bern ρ) ν * weight (fun i => lam δ (ν i)) y := by
    funext y
    rw [← weight_mix (fun _ : Fin m => bern ρ) (fun _ b => lam δ b) y]
    unfold origCol
    congr 1
    funext i a
    exact orig_split ρ δ a
  have h₂ := weight_mix (fun _ : Fin N => weight fun _ : Fin m => bern ρ)
    (fun _ ν => weight fun i => lam δ (ν i)) x
  rw [h₁]
  exact h₂

theorem mass_mask (ρ δ : ℝ) (E : (Fin N → Fin m → Fin 5) → Prop) :
    mass (weight fun _ : Fin N => origCol ρ δ m) E =
      ∑ μ, maskLaw ρ m N μ * mass (condLaw δ μ) E := by
  simp only [mass_eq_sum, mask_split, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun μ _ => sum_congr rfl fun x _ => by ring

theorem law_mask {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) : Law (maskLaw ρ m N) :=
  Law.weight fun _ => Law.weight fun _ => law_bern hρ hρ'

theorem law_cond {δ : ℝ} (hδ : |δ| ≤ 1/1000) (μ : Fin N → Fin m → Bool) : Law (condLaw δ μ) :=
  Law.weight fun j => Law.weight fun i => law_lam hδ (μ j i)

/-- Few zeros in every row and every column. -/
def GoodMask (s : ℝ) (μ : Fin N → Fin m → Bool) : Prop :=
  (∀ j, ((univ.filter fun i => μ j i = true).card : ℝ) ≤ s) ∧
    ∀ i, ((univ.filter fun j => μ j i = true).card : ℝ) ≤ s

/-- A bound for the number of zeros among given positions. -/
theorem mass_many_zeros {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (P : Fin N → Fin m → Prop)
    [∀ j i, Decidable (P j i)] {T s : ℝ}
    (hT : 0 ≤ T) {M : ℕ} (hM : ∑ j, (univ.filter fun i => P j i).card ≤ M) :
    mass (maskLaw ρ m N) (fun μ => s < ∑ j, ∑ i, if P j i ∧ μ j i = true then (1:ℝ) else 0) ≤
      Real.exp (-(T * s)) * (1 + ρ * Real.exp T) ^ M := by
  have hlaw := law_mask (m := m) (N := N) hρ hρ'
  let f (μ : Fin N → Fin m → Bool) : ℝ :=
    ∏ j, ∏ i, Real.exp (T * if P j i ∧ μ j i = true then (1:ℝ) else 0)
  have hf (μ : Fin N → Fin m → Bool) :
      f μ = Real.exp (T * ∑ j, ∑ i, if P j i ∧ μ j i = true then (1:ℝ) else 0) := by
    simp only [f, ← Real.exp_sum, ← mul_sum]
  have h₁ : ∑ μ, maskLaw ρ m N μ * f μ ≤ (1 + ρ * Real.exp T) ^ M := by
    have h1 : 1 ≤ 1 + ρ * Real.exp T := by
      have := mul_nonneg hρ (Real.exp_pos T).le; linarith
    have e₁ (j : Fin N) : ∑ ν : Fin m → Bool, weight (fun _ : Fin m => bern ρ) ν *
        ∏ i, Real.exp (T * if P j i ∧ ν i = true then (1:ℝ) else 0) =
        ∏ i, ∑ b, bern ρ b * Real.exp (T * if P j i ∧ b = true then (1:ℝ) else 0) := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun ν _ => prod_mul_distrib.symm
    have e₂ : ∑ μ, maskLaw ρ m N μ * f μ = ∏ j, ∏ i, ∑ b, bern ρ b *
        Real.exp (T * if P j i ∧ b = true then (1:ℝ) else 0) := by
      simp only [← e₁]
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun μ _ => ?_
      simp only [f, maskLaw]
      unfold weight
      rw [prod_mul_distrib]
    rw [e₂]
    have e₃ (j : Fin N) (i : Fin m) : ∑ b, bern ρ b *
        Real.exp (T * if P j i ∧ b = true then (1:ℝ) else 0) ≤
          if P j i then 1 + ρ * Real.exp T else 1 := by
      rw [Fintype.sum_bool]
      by_cases h : P j i
      · simp [bern, h]; linarith
      · simp [bern, h]
    have e₄ (j : Fin N) : ∏ i, (∑ b, bern ρ b *
        Real.exp (T * if P j i ∧ b = true then (1:ℝ) else 0)) ≤
          (1 + ρ * Real.exp T) ^ (univ.filter fun i => P j i).card := by
      refine (prod_le_prod₀ (fun i _ => sum_nonneg fun b _ => mul_nonneg
        ((law_bern hρ hρ').nonneg b) (Real.exp_pos _).le) fun i _ => e₃ j i).trans_eq ?_
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    refine (prod_le_prod₀ (fun j _ => prod_nonneg fun i _ => sum_nonneg fun b _ => mul_nonneg
        ((law_bern hρ hρ').nonneg b) (Real.exp_pos _).le) fun j _ => e₄ j).trans ?_
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ h1 hM
  have h₂ : Real.exp (T * s) *
      mass (maskLaw ρ m N) (fun μ => s < ∑ j, ∑ i, if P j i ∧ μ j i = true then (1:ℝ) else 0) ≤
        ∑ μ, maskLaw ρ m N μ * f μ := by
    unfold mass
    rw [mul_sum]
    refine sum_le_sum fun μ _ => ?_
    have hμ := hlaw.nonneg μ
    split
    next h =>
      rw [mul_comm, hf]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt h) hT)) hμ
    next => rw [mul_zero]; exact mul_nonneg hμ (by rw [hf]; exact (Real.exp_pos _).le)
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
  exact h₂.trans h₁

theorem mass_bad_mask {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {T s : ℝ} (hT : 0 ≤ T) :
    mass (maskLaw ρ m N) (fun μ => ¬ GoodMask s μ) ≤
      (N + m) * (Real.exp (-(T * s)) * (1 + ρ * Real.exp T) ^ (N + m)) := by
  have hlaw := law_mask (m := m) (N := N) hρ hρ'
  refine (mass_mono hlaw.nonneg (F := fun μ =>
    (∃ j ∈ (univ : Finset (Fin N)), s < ∑ j', ∑ i, if j' = j ∧ μ j' i = true then (1:ℝ) else 0) ∨
    ∃ i ∈ (univ : Finset (Fin m)), s < ∑ j, ∑ i', if i' = i ∧ μ j i' = true then (1:ℝ) else 0)
    fun μ hμ => ?_).trans ((mass_or_le hlaw.nonneg _ _).trans ?_)
  · unfold GoodMask at hμ
    rw [not_and_or, not_forall, not_forall] at hμ
    rcases hμ with ⟨j, hj⟩ | ⟨i, hi⟩
    · left
      refine ⟨j, mem_univ _, ?_⟩
      rw [sum_eq_single j (fun j' _ hj' => sum_eq_zero fun i _ => ite_eq_right fun h => hj' h.1)
        (by simp)]
      simp only [true_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact not_le.mp hj
    · right
      refine ⟨i, mem_univ _, ?_⟩
      have (j : Fin N) : (∑ i', if i' = i ∧ μ j i' = true then (1:ℝ) else 0) =
          if μ j i = true then 1 else 0 := by
        rw [sum_eq_single i (fun i' _ hi' => ite_eq_right fun h => hi' h.1) (by simp)]
        simp
      simp only [this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact not_le.mp hi
  · rw [add_mul]
    have c₁ (j : Fin N) : ∑ j', (univ.filter fun _ : Fin m => j' = j).card ≤ N + m := by
      have h (j' : Fin N) : (univ.filter fun _ : Fin m => j' = j).card = if j' = j then m else 0 := by
        by_cases h : j' = j <;> simp [h]
      simp only [h, sum_ite_eq', mem_univ, ite_true]
      omega
    have c₂ (i : Fin m) : ∑ _j : Fin N, (univ.filter fun i' : Fin m => i' = i).card ≤ N + m := by
      rw [filter_eq', ite_eq_left (mem_univ i), card_singleton, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    refine add_le_add ?_ ?_
    · refine (mass_exists_mem_le_card hlaw.nonneg _ _ fun j _ => mass_many_zeros hρ hρ'
        (fun j' _ => j' = j) hT (M := N + m) (c₁ j)).trans_eq ?_
      rw [card_univ, Fintype.card_fin]
    · refine (mass_exists_mem_le_card hlaw.nonneg _ _ fun i _ => mass_many_zeros hρ hρ'
        (fun _ i' => i' = i) hT (M := N + m) (c₂ i)).trans_eq ?_
      rw [card_univ, Fintype.card_fin]

/-! ## One good witness under the conditional law -/

/-- The numerical requirements at the size m. -/
structure Sizes (b γ s : ℝ) (K m : ℕ) : Prop where
  s_nonneg : 0 ≤ s
  s_le : s ≤ 0.01 * m
  high : 2 * Real.exp (-(b*m)) ≤ 1/2000
  low : 2 * (K:ℝ)^2 * Real.exp (-((γ*m - s)/(K:ℝ)^2)) ≤ 1/2000

theorem cond_column {q : ℕ} [NeZero q] {δ b γ s : ℝ} {K : ℕ} (hS : Sizes b γ s K m)
    (hδ : |δ| ≤ 1/10^4) {v : Fin m → ZMod q} (hg : Good b γ K v) (ν : Fin m → Bool)
    (hν : ((univ.filter fun i => ν i = true).card : ℝ) ≤ s) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσ : ∀ h : ZMod q, 2 * h ≠ 0 → 2 * (2 * h) = 0 →
      ∏ i, ‖phi (lam δ (ν i)) (h * v i)‖ ≤ σ) :
    q * mass (weight fun i => lam δ (ν i)) (fun y => test v y = 0) ≤
      (if Odd q then 1 else 2 + 4*σ) + 1/1000 := by
  have hδ' : |δ| ≤ 1/1000 := hδ.trans (by norm_num)
  have hl (i : Fin m) := law_lam hδ' (ν i)
  let I := univ.filter fun i => ¬ ν i = true
  have hI (i : Fin m) (hi : i ∈ I) (t : ZMod q) : ‖phi (lam δ (ν i)) t‖ ≤ fm (2 * t) := by
    have : lam δ (ν i) = orig 0 δ := by
      unfold lam; rw [ite_eq_right (mem_filter.mp hi).2]
    rw [this]
    exact norm_phi_orig_le_fm le_rfl (by norm_num) hδ' t
  have hcard : ((univ.filter fun i => ν i = true).card : ℝ) + I.card = m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => ν i = true)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h := column_le hl v I hI (K := K) (σ := σ)
    (ω := Real.exp (-((γ*m - s)/(K:ℝ)^2))) (τ := Real.exp (-(b*m))) hσ₀
    (Real.exp_pos _).le hσ (fun h h₁ h₂ => ?_) ?_
  · refine h.trans ?_
    have := hS.high
    have := hS.low
    linarith
  · have h₃ : ∏ i, ‖phi (lam δ (ν i)) (h * v i)‖ ≤ ∏ i ∈ I, fm (2 * h * v i) := by
      calc _ ≤ ∏ i ∈ I, ‖phi (lam δ (ν i)) (h * v i)‖ := by
            rw [← prod_mul_prod_compl I]
            exact mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
              (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_phi_le_one (hl i) _)
        _ ≤ _ := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => by
            have := hI i hi (h * v i)
            rwa [← mul_assoc] at this
    refine h₃.trans (low_product_le v I (2 * h) h₁ h₂ ?_)
    have h₄ := hg.2 (2 * h) h₁ h₂
    have h₅ : (univ.filter fun i => 2 * h * v i ≠ 0).card ≤
        (I.filter fun i => 2 * h * v i ≠ 0).card + (univ.filter fun i => ν i = true).card := by
      refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
      have hi := (mem_filter.mp hi).2
      by_cases hn : ν i = true
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hn⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hn⟩, hi⟩)
    have h₆ : ((univ.filter fun i => 2 * h * v i ≠ 0).card : ℝ) ≤
        ((I.filter fun i => 2 * h * v i ≠ 0).card : ℝ) +
          ((univ.filter fun i => ν i = true).card : ℝ) := by exact_mod_cast h₅
    linarith
  · by_contra! hc
    refine hg.1 ⟨I, ?_, hc⟩
    have := hS.s_le
    linarith

/-- The annihilation probability of a good witness given the mask. -/
theorem cond_kills_le {q : ℕ} [NeZero q] {δ b γ s : ℝ} {K : ℕ} (hS : Sizes b γ s K m)
    (hδ : |δ| ≤ 1/10^4) {v : Fin m → ZMod q} (hv : PrimV v) (hg : Good b γ K v)
    {μ : Fin N → Fin m → Bool} (hμ : GoodMask s μ) :
    mass (condLaw δ μ) (KillsV v) ≤
      ((if Odd q then 1 else 2) / (q:ℝ)) ^ N * Real.exp (0.001 * N + 1.4 * s) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hδ' : |δ| ≤ 1/1000 := hδ.trans (by norm_num)
  have h₁ := mass_forall (fun j : Fin N => weight fun i => lam δ (μ j i)) fun _ y => test v y = 0
  have h₂ : mass (condLaw δ μ) (KillsV v) =
      ∏ j, mass (weight fun i => lam δ (μ j i)) (fun y => test v y = 0) := h₁
  rw [h₂]
  have he : (1.001 : ℝ) ≤ Real.exp 0.001 := by
    have := Real.add_one_le_exp (0.001 : ℝ); norm_num at this ⊢; linarith
  have hnn (j : Fin N) : 0 ≤ mass (weight fun i => lam δ (μ j i)) (fun y => test v y = 0) :=
    mass_nonneg (Law.weight fun i => law_lam hδ' (μ j i)).nonneg _
  by_cases ho : Odd q
  · have h₃ (j : Fin N) : mass (weight fun i => lam δ (μ j i)) (fun y => test v y = 0) ≤
        1/q * Real.exp 0.001 := by
      have h := cond_column hS hδ hg (μ j) (hμ.1 j) (σ := 0) le_rfl
        fun h h₁ h₂ => absurd (two_dvd_of_four h₁ h₂) ho.not_two_dvd_nat
      rw [ite_eq_left ho] at h
      rw [one_div_mul_eq_div, le_div_iff₀' hq₀]
      linarith
    refine (prod_le_prod₀ (fun j _ => hnn j) fun j _ => h₃ j).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ite_eq_left ho, ← Real.exp_natCast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := hS.s_nonneg
    exact Real.exp_le_exp.mpr (by linarith)
  · have h2 : 2 ∣ q := (Nat.not_odd_iff_even.mp ho).two_dvd
    obtain ⟨i₀, hi₀⟩ := hv.exists_odd h2
    have he4 : (4:ℝ) ≤ Real.exp 1.4 := by
      have h := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.7 by norm_num)
      have e : Real.exp 1.4 = Real.exp 0.7 * Real.exp 0.7 := by rw [← Real.exp_add]; norm_num
      rw [e]
      have h' := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.7 by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h'
      nlinarith
    have h₃ (j : Fin N) : mass (weight fun i => lam δ (μ j i)) (fun y => test v y = 0) ≤
        2/q * (Real.exp 0.001 * Real.exp (1.4 * if μ j i₀ = true then 1 else 0)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hq₀]
      by_cases hj : μ j i₀ = true
      · have h := cond_column hS hδ hg (μ j) (hμ.1 j) (σ := 1) zero_le_one fun h _ _ =>
          prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_phi_le_one (law_lam hδ' _) _
        rw [ite_eq_right ho] at h
        rw [ite_eq_left hj, mul_one]
        nlinarith
      · have h := cond_column hS hδ hg (μ j) (hμ.1 j) (σ := 0 + 2*|δ|) (by positivity)
          fun h h₁ h₂ => four_product_le (fun i => law_lam hδ' (μ j i)) le_rfl zero_le_one
            (by unfold lam; rw [ite_eq_right hj]) hi₀ h h₁ h₂
        rw [ite_eq_right ho] at h
        rw [ite_eq_right hj, mul_zero, Real.exp_zero, mul_one]
        linarith
    refine (prod_le_prod₀ (fun j _ => hnn j) fun j _ => h₃ j).trans ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_fin,
      ite_eq_right ho, ← Real.exp_natCast_mul, ← Real.exp_sum, ← mul_sum, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := hμ.2 i₀
    exact Real.exp_le_exp.mpr (by linarith)

/-! ## The count relative to the annihilators modulo two -/

/-- The annihilators modulo two read off from the mask. -/
def evens (μ : Fin N → Fin m → Bool) : Finset (Fin m → ZMod 2) :=
  univ.filter fun w => ∀ j, ∑ i, (if μ j i = true then 0 else w i) = 0

theorem evens_iff {δ : ℝ} {μ : Fin N → Fin m → Bool} {x : Fin N → Fin m → Fin 5}
    (hx : condLaw δ μ x ≠ 0) (w : Fin m → ZMod 2) : KillsV w x ↔ w ∈ evens μ := by
  have hlet (j : Fin N) (i : Fin m) :
      w i * (val (x j i) : ZMod 2) = if μ j i = true then 0 else w i := by
    have h₁ : lam δ (μ j i) (x j i) ≠ 0 := by
      intro h
      apply hx
      unfold condLaw weight
      exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) h)
    by_cases hj : μ j i = true
    · rw [ite_eq_left hj]
      unfold lam at h₁
      rw [ite_eq_left hj] at h₁
      revert h₁
      generalize x j i = a
      fin_cases a <;> simp [orig, val]
    · rw [ite_eq_right hj]
      unfold lam at h₁
      rw [ite_eq_right hj] at h₁
      have hneg : (-1 : ZMod 2) = 1 := by decide
      revert h₁
      generalize x j i = a
      fin_cases a <;> simp [orig, val, hneg]
  unfold evens KillsV
  simp only [mem_filter, mem_univ, true_and]
  refine forall_congr' fun j => ?_
  unfold test
  rw [sum_congr rfl fun i _ => hlet j i]

/-- An eligible order all of whose annihilators are good. -/
def Counted (b γ : ℝ) (K h : ℕ) (x : Fin N → Fin m → Fin 5) : Prop :=
  (∃ v ∈ box m h, PrimV (res h v) ∧ KillsV (res h v) x) ∧
    ∀ d, d ∣ h → ∀ [NeZero d], ∀ v : Fin m → ZMod d, PrimV v → KillsV v x → Good b γ K v

theorem mass_counted_le {h : ℕ} (hh : h ≠ 0) {δ b γ s : ℝ} {K : ℕ} (hS : Sizes b γ s K m)
    (hδ : |δ| ≤ 1/10^4) {μ : Fin N → Fin m → Bool} (hμ : GoodMask s μ) (hN : m ≤ N) :
    mass (condLaw δ μ) (Counted b γ K h) ≤
      2 / (h:ℝ) * (h.divisors.card * Real.exp (0.001 * N + 1.4 * s)) := by
  have hδ' : |δ| ≤ 1/1000 := hδ.trans (by norm_num)
  have hlaw := law_cond hδ' μ
  have : NeZero h := ⟨hh⟩
  have hh₀ : (0:ℝ) < h := by exact_mod_cast NeZero.pos h
  set E := Real.exp (0.001 * N + 1.4 * s)
  have hE : 0 < E := Real.exp_pos _
  -- the candidates
  let T (d : ℕ) : Finset (Fin m → ℕ) := (box m d).filter fun v =>
    (∃ _ : NeZero d, PrimV (res d v) ∧ Good b γ K (res d v)) ∧ (2 ∣ d → res 2 v ∈ evens μ)
  let F : ℝ := if 2 ∣ h then (evens μ).card else 1
  have hevens : (1:ℝ) ≤ (evens μ).card := by
    have : 0 < (evens μ).card := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, fun j =>
      sum_eq_zero fun i _ => by split <;> rfl⟩⟩
    exact_mod_cast this
  have hF : 1 ≤ F := by simp only [F]; split <;> linarith
  have hlow (x : Fin N → Fin m → Fin 5) (hx : condLaw δ μ x ≠ 0) (hc : Counted b γ K h x) :
      h * F ≤ 2 * ∑ d ∈ h.divisors, ∑ v ∈ T d, if KillsV (res d v) x then (1:ℝ) else 0 := by
    obtain ⟨⟨v₀, hv₀, hp, hk⟩, hgood⟩ := hc
    have hsub (d : ℕ) (hd : d ∈ h.divisors) : prims d x ⊆ (T d).filter fun v => KillsV (res d v) x := by
      intro v hv
      obtain ⟨hv, hp', hk'⟩ := mem_filter.mp hv
      have hdh := Nat.dvd_of_mem_divisors hd
      have : NeZero d := ⟨fun h0 => hh (by rw [h0] at hdh; exact Nat.eq_zero_of_zero_dvd hdh)⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv, ⟨this, hp', hgood d hdh _ hp' hk'⟩, fun h2 => ?_⟩, hk'⟩
      rw [← evens_iff hx]
      have := hk'.red h2
      convert this using 1
      funext i
      unfold red res
      rw [map_natCast]
    have hcount : ((univ.filter fun u : Fin m → ZMod h => KillsV u x).card : ℝ) ≤
        ∑ d ∈ h.divisors, ∑ v ∈ T d, if KillsV (res d v) x then (1:ℝ) else 0 := by
      refine (Nat.cast_le.mpr (card_ann_le x)).trans ?_
      push_cast
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (hsub d hd)
    by_cases h2 : 2 ∣ h
    · have h₁ := order_mul_card_le h2 hp hk
      have e : (univ.filter fun w : Fin m → ZMod 2 => KillsV w x) = evens μ := by
        ext w
        rw [← evens_iff hx w]
        simp
      rw [e] at h₁
      have h₂ : (h:ℝ) * (evens μ).card ≤
          2 * ((univ.filter fun u : Fin m → ZMod h => KillsV u x).card : ℝ) := by exact_mod_cast h₁
      simp only [F, ite_eq_left h2]
      linarith
    · have h₁ := order_le_card hp hk
      have h₂ : (h:ℝ) ≤ ((univ.filter fun u : Fin m → ZMod h => KillsV u x).card : ℝ) := by
        exact_mod_cast h₁
      simp only [F, ite_eq_right h2, mul_one]
      have : (0:ℝ) ≤ ((univ.filter fun u : Fin m → ZMod h => KillsV u x).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
  have hterm (d : ℕ) (hd : d ∈ h.divisors) :
      ∑ v ∈ T d, mass (condLaw δ μ) (KillsV (res d v)) ≤ F * E := by
    have hdh := Nat.dvd_of_mem_divisors hd
    have hd₀ : NeZero d := ⟨fun h0 => hh (by rw [h0] at hdh; exact Nat.eq_zero_of_zero_dvd hdh)⟩
    have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    refine (sum_le_card_nsmul _ _ (((if Odd d then 1 else 2) / (d:ℝ)) ^ N * E) fun v hv => ?_).trans ?_
    · obtain ⟨_, ⟨_, hp, hg⟩, _⟩ := mem_filter.mp hv
      exact cond_kills_le hS hδ hp hg hμ
    · rw [nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hE.le
      by_cases ho : Odd d
      · have h₁ : ((T d).card : ℝ) ≤ (d:ℝ)^m := by
          have := card_filter_le (box m d) fun v => (∃ _ : NeZero d, PrimV (res d v) ∧
            Good b γ K (res d v)) ∧ (2 ∣ d → res 2 v ∈ evens μ)
          rw [card_box] at this
          exact_mod_cast this
        rw [ite_eq_left ho]
        calc ((T d).card : ℝ) * (1/(d:ℝ))^N ≤ (d:ℝ)^m * (1/(d:ℝ))^m := by
              apply mul_le_mul h₁ _ (by positivity) (by positivity)
              exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact hd₁) hN
          _ = 1 := by rw [← mul_pow, mul_one_div, div_self (by linarith), one_pow]
          _ ≤ F := hF
      · have h2 : 2 ∣ d := (Nat.not_odd_iff_even.mp ho).two_dvd
        have hh2 : 2 ∣ h := h2.trans hdh
        have h₁ : ((T d).card : ℝ) ≤ (evens μ).card * ((d/2 : ℕ):ℝ)^m := by
          have h₂ : T d ⊆ (box m d).filter fun v => res 2 v ∈ evens μ := fun v hv => by
            obtain ⟨hv, _, h₃⟩ := mem_filter.mp hv
            exact mem_filter.mpr ⟨hv, h₃ h2⟩
          exact_mod_cast (card_le_card h₂).trans (card_parity_le h2 (evens μ))
        have hd2 : ((d/2 : ℕ):ℝ) = d/2 := Nat.cast_div h2 (by norm_num)
        have hd2' : (2:ℝ) ≤ d := by
          exact_mod_cast Nat.le_of_dvd (NeZero.pos d) h2
        rw [ite_eq_right ho]
        rw [hd2] at h₁
        calc ((T d).card : ℝ) * (2/(d:ℝ))^N ≤ (evens μ).card * ((d:ℝ)/2)^m * (2/(d:ℝ))^m := by
              apply mul_le_mul h₁ _ (by positivity) (by positivity)
              exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact hd2') hN
          _ = (evens μ).card := by
              rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀ (by linarith)]
              norm_num
          _ = F := by simp only [F, ite_eq_left hh2]
  have hmain : h * F * mass (condLaw δ μ) (Counted b γ K h) ≤ 2 * (h.divisors.card * (F * E)) := by
    calc h * F * mass (condLaw δ μ) (Counted b γ K h)
        ≤ ∑ x, condLaw δ μ x * (2 * ∑ d ∈ h.divisors, ∑ v ∈ T d,
            if KillsV (res d v) x then (1:ℝ) else 0) := by
          unfold mass
          rw [mul_sum]
          refine sum_le_sum fun x _ => ?_
          have hnn : 0 ≤ 2 * ∑ d ∈ h.divisors, ∑ v ∈ T d,
              if KillsV (res d v) x then (1:ℝ) else 0 :=
            mul_nonneg zero_le_two (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
          by_cases hc : Counted b γ K h x
          · rw [ite_eq_left hc]
            by_cases hx : condLaw δ μ x = 0
            · rw [hx]; simp
            · rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (hlow x hx hc) (hlaw.nonneg x)
          · rw [ite_eq_right hc, mul_zero]
            exact mul_nonneg (hlaw.nonneg x) hnn
      _ = 2 * ∑ d ∈ h.divisors, ∑ v ∈ T d, mass (condLaw δ μ) (KillsV (res d v)) := by
          simp only [mass_eq_sum, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun d _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring
      _ ≤ 2 * ∑ _d ∈ h.divisors, F * E :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) zero_le_two
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hF₀ : 0 < F := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos hh₀ hF₀)
  refine hmain.trans_eq ?_
  field_simp

end FiniteMath.SecondTerm
end
