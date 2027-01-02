module

public import Review.ExpansionSecondProof.Bounded

@[expose] public section

/-! # Right relations at a moderate order are far from the integers -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical Nat
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m N : ℕ}

/-- Some primitive relation at a modest order is close to the integers after doubling. -/
def Near (D X : ℕ) (τ : ℝ) (B : Fin m → Fin N → Fin 5) : Prop :=
  ∃ Q, Modest D X Q ∧ ∃ w : Fin N → ZMod Q, PrimV w ∧ (∀ i, test w (B i) = 0) ∧
    ∃ _ : NeZero Q, ∑ i, sn (2 * w i) < τ * m

theorem card_near_le {Q : ℕ} [NeZero Q] (hQ : Odd Q) {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    ((univ.filter fun w : Fin N → ZMod Q => ∑ i, sn (2 * w i) < τ * m).card : ℝ) ≤
      Real.exp m * (1 + 2 * Q * Real.sqrt τ) ^ N := by
  have h2 : IsUnit (2 : ZMod Q) := by
    have : IsUnit ((2 : ℕ) : ZMod Q) :=
      (ZMod.isUnit_iff_coprime 2 Q).mpr (Nat.coprime_two_left.mpr hQ)
    exact_mod_cast this
  have h₁ (w : Fin N → ZMod Q) (hw : ∑ i, sn (2 * w i) < τ * m) :
      1 ≤ Real.exp m * ∏ i, Real.exp (-(1/τ * sn (2 * w i))) := by
    rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff, sum_neg_distrib, ← mul_sum]
    have : 1/τ * ∑ i, sn (2 * w i) ≤ m := by
      rw [one_div, inv_mul_le_iff₀ hτ]; exact hw.le
    linarith
  have hθ : ∑ x : ZMod Q, Real.exp (-(1/τ * sn (2 * x))) ≤ 1 + 2 * Q * Real.sqrt τ := by
    refine (Equiv.sum_comp (Units.mulLeft h2.unit)
      (fun x => Real.exp (-(1/τ * sn x)))).trans_le ?_
    refine (theta_le (by positivity)).trans_eq ?_
    rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
  calc ((univ.filter fun w : Fin N → ZMod Q => ∑ i, sn (2 * w i) < τ * m).card : ℝ)
      = ∑ w ∈ univ.filter (fun w : Fin N → ZMod Q => ∑ i, sn (2 * w i) < τ * m), (1 : ℝ) := by
        simp
    _ ≤ ∑ w ∈ univ.filter (fun w : Fin N → ZMod Q => ∑ i, sn (2 * w i) < τ * m),
          Real.exp m * ∏ i, Real.exp (-(1/τ * sn (2 * w i))) :=
        sum_le_sum fun w hw => h₁ w (mem_filter.mp hw).2
    _ ≤ ∑ w : Fin N → ZMod Q, Real.exp m * ∏ i, Real.exp (-(1/τ * sn (2 * w i))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = Real.exp m * (∑ x : ZMod Q, Real.exp (-(1/τ * sn (2 * x)))) ^ N := by
        rw [← mul_sum]
        congr 1
        have := Fintype.prod_sum (fun (_ : Fin N) (x : ZMod Q) => Real.exp (-(1/τ * sn (2 * x))))
        rw [prod_const, card_univ, Fintype.card_fin] at this
        exact this.symm
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) hθ _

/-- The cost of the metric count. -/
def nearCost (D : ℕ) (τ : ℝ) : ℝ := 16 * Real.exp 1 * (1/D + 2 * Real.sqrt τ)

theorem mass_near {l : Fin (m+1) → Fin 5 → ℝ} (hl : ∀ j, Law (l j)) {D X : ℕ} (hD : 2 ≤ D)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    mass (weight fun _ : Fin m => weight l) (fun B => Near D X τ B ∧ ¬ BigAtom l D X B) ≤
      3 * X ^ 2 * nearCost D τ ^ m := by
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  let S := (Icc 2 X).filter fun Q => D < Q ∧ Odd Q
  let Ev (Q : ℕ) (B : Fin m → Fin (m+1) → Fin 5) : Prop :=
    ∃ _ : NeZero Q, ∃ w : Fin (m+1) → ZMod Q,
      (∑ i, sn (2 * w i) < τ * m ∧ atomOf l w ≤ 16 / Q) ∧ ∀ i, test w (B i) = 0
  refine (mass_mono hlaw.nonneg (F := fun B => ∃ Q ∈ S, Ev Q B) ?_).trans ?_
  · rintro B ⟨⟨Q, hQ, w, hw, hrel, h0, hnear⟩, hB⟩
    refine ⟨Q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hQ.one_lt, hQ.le⟩, ?_, odd_of_modest hD hQ⟩, h0, w,
      ⟨hnear, ?_⟩, hrel⟩
    · have hp := Nat.minFac_prime (n := Q) (by have := hQ.one_lt; omega)
      exact (hQ.primes _ hp (Nat.minFac_dvd Q)).trans_le
        (Nat.minFac_le (by have := hQ.one_lt; omega))
    · by_contra! h
      exact hB ⟨Q, hQ, w, hw, hrel, h⟩
  refine (mass_exists_mem_le_card hlaw.nonneg S _ (c := 3 * X * nearCost D τ ^ m) ?_).trans ?_
  · intro Q hQ
    obtain ⟨hQ, hDQ, hodd⟩ := mem_filter.mp hQ
    obtain ⟨hQ2, hQX⟩ := mem_Icc.mp hQ
    have : NeZero Q := ⟨by omega⟩
    have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    let C := univ.filter fun w : Fin (m+1) → ZMod Q =>
      ∑ i, sn (2 * w i) < τ * m ∧ atomOf l w ≤ 16 / Q
    have h₁ : mass (weight fun _ : Fin m => weight l) (Ev Q) ≤ C.card * (16 / Q) ^ m := by
      refine (mass_mono hlaw.nonneg (F := fun B => ∃ w ∈ C, ∀ i, test w (B i) = 0) ?_).trans
        (mass_exists_mem_le_card hlaw.nonneg C _ fun w hw => ?_)
      · rintro B ⟨_, w, hw, h⟩
        exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, h⟩
      · have := mass_forall (fun _ : Fin m => weight l) (fun _ y => test w y = 0)
        rw [this, prod_const, card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (mass_nonneg (Law.weight hl).nonneg _) (mem_filter.mp hw).2.2 m
    refine h₁.trans ?_
    have h₂ : (C.card : ℝ) ≤ Real.exp m * (1 + 2 * Q * Real.sqrt τ) ^ (m+1) := by
      refine le_trans ?_ (card_near_le hodd hτ m)
      exact_mod_cast card_le_card (monotone_filter_right (univ : Finset (Fin (m+1) → ZMod Q))
        fun _ _ (h : _ ∧ _) => h.1)
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
    have hs : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr hτ'
    have hs₀ := Real.sqrt_nonneg τ
    have h₃ : 1 + 2 * Q * Real.sqrt τ ≤ 3 * X := by
      have : (Q : ℝ) ≤ X := by exact_mod_cast hQX
      have : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
      nlinarith
    have h₄ : Real.exp m * (1 + 2 * Q * Real.sqrt τ) ^ m * (16 / Q) ^ m ≤ nearCost D τ ^ m := by
      have e : Real.exp m = Real.exp 1 ^ m := by rw [← Real.exp_natCast_mul, mul_one]
      rw [e, ← mul_pow, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have : Real.exp 1 * (1 + 2 * Q * Real.sqrt τ) * (16 / Q) =
          16 * Real.exp 1 * (1/Q + 2 * Real.sqrt τ) := by field_simp
      rw [this, nearCost]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 1/(Q : ℝ) ≤ 1/D :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hDQ.le)
      linarith
    calc Real.exp m * (1 + 2 * Q * Real.sqrt τ) ^ (m+1) * (16 / Q) ^ m
        = (1 + 2 * Q * Real.sqrt τ) *
          (Real.exp m * (1 + 2 * Q * Real.sqrt τ) ^ m * (16 / Q) ^ m) := by ring
      _ ≤ 3 * X * nearCost D τ ^ m := mul_le_mul h₃ h₄ (by positivity) (by positivity)
  · have hS : (S.card : ℝ) ≤ X := by
      have := card_filter_le (Icc 2 X) fun Q => D < Q ∧ Odd Q
      rw [Nat.card_Icc] at this
      exact_mod_cast this.trans (by omega)
    have hc : 0 ≤ nearCost D τ := by unfold nearCost; positivity
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    ring

/-- The estimate at small orders: outside a rare event a matrix without a short rational
relation has no near relation. -/
theorem mass_small_order {l : Fin (m+1) → Fin 5 → ℝ} {a β G R τ : ℝ} {k L D X r : ℕ}
    (hG : 2 ≤ G) (hR : 0 ≤ R) (hβ : 0 < β)
    (hβ' : β ≤ 1/2) (h₁ : 4 * G ≤ Real.exp (a * R ^ 2 / 2)) (h₂ : 16 * G ≤ k)
    (h₃ : 4 * β ≤ a) (h₄ : 2 * β * (k * R) ^ 2 ≤ Real.log 2) (h₅ : (k * R) ^ 2 < L / 2)
    (hD : 2 ≤ D) (hD' : L ! * 2 ^ L ≤ D) (hl : ∀ j, Law (l j)) (hm : ∀ j, Mild a (l j))
    (hr : r ≤ m) (hrX : Real.log X < (r+1) * (β/4)) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ Near D X τ B) ≤
      X ^ 3 * 2 ^ (2*m+1) * (32 ^ r * (2/G) ^ (m - r)) + 3 * X ^ 2 * nearCost D τ ^ m := by
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  refine le_trans ?_ (add_le_add (mass_bigAtom hG hR hβ hβ' h₁ h₂ h₃ h₄ h₅ hD hD' hl hm hr hrX)
    (mass_near hl hD hτ hτ'))
  refine le_trans (mass_mono hlaw.nonneg fun B hB => ?_) (mass_or_le hlaw.nonneg _ _)
  by_cases h : BigAtom l D X B
  · exact Or.inl ⟨hB.1, h⟩
  · exact Or.inr ⟨hB.2, h⟩

end FiniteMath.SecondTerm
end
