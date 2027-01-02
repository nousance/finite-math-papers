module

public import Review.ExpansionSecondProof.Relations
public import Review.ExpansionSecondProof.Asym

@[expose] public section

/-! # The lemma on removing a column -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Filter Topology
open scoped Classical Nat
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- The orders of the large-prime case, without their lower bound. -/
structure Large (D m q : ℕ) : Prop where
  one_lt : 1 < q
  primes : ∀ p, p.Prime → p ∣ q → D < p
  prime_or_le : q.Prime ∨ (q : ℝ) ≤ Real.exp (0.62 * m)

theorem Large.split {D m q Y J : ℕ} (h : Large D m q) (hY : 2 ≤ Y) (hJ : 1 ≤ J)
    (hYJ : Real.exp (0.62 * m) ≤ (Y : ℝ) ^ J) : Split D Y J q := by
  have hq₀ : q ≠ 0 := by have := h.one_lt; omega
  have hpos : ∀ p ∈ q.primeFactors, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  refine ⟨h.one_lt, h.primes, ?_, ?_⟩
  · rcases h.prime_or_le with hp | hle
    · rw [hp.primeFactors]
      exact (card_filter_le _ _).trans (by simpa using hJ)
    · have h₁ : q ≤ Y ^ J := by exact_mod_cast hle.trans hYJ
      have h₂ : Y ^ (q.primeFactors.filter (Y < ·)).card ≤ q := by
        rw [← prod_const]
        calc ∏ _p ∈ q.primeFactors.filter (Y < ·), Y ≤ ∏ p ∈ q.primeFactors.filter (Y < ·), p :=
              prod_le_prod fun p hp => (mem_filter.mp hp).2.le
          _ ≤ ∏ p ∈ q.primeFactors, p :=
              prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ => hpos p hp
          _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      exact (Nat.pow_le_pow_iff_right (by omega)).mp (h₂.trans h₁)
  · rcases h.prime_or_le with hp | hle
    · rw [hp.primeFactors]
      by_cases hqY : q ≤ Y
      · rw [filter_singleton, ite_eq_left hqY, prod_singleton]
        exact hqY.trans (Nat.le_self_pow (by omega) Y)
      · rw [filter_singleton, ite_eq_right hqY, prod_empty]
        exact Nat.one_le_pow _ _ (by omega)
    · have h₁ : q ≤ Y ^ J := by exact_mod_cast hle.trans hYJ
      refine le_trans ?_ h₁
      calc ∏ p ∈ q.primeFactors.filter (· ≤ Y), p ≤ ∏ p ∈ q.primeFactors, p :=
            prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ => hpos p hp
        _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)

/-- The event excluded by the lemma. -/
def Stuck (D L : ℕ) (ε : ℝ) {m N : ℕ} (B : Fin m → Fin N → Fin 5) : Prop :=
  FullRow B ∧ NoShort L B ∧ ∃ q, Large D m q ∧ (∃ v, PrimZ q v ∧ Kills q v B) ∧
    ε * m < ((univ.filter fun j => ¬ Can q B j).card : ℝ)

theorem exists_small_cost {c : ℝ} (hc : 0 < c) : ∃ L₀ D₀ : ℕ, ∀ L ≥ L₀, ∀ D ≥ D₀,
    rectCost (1/20) D L ≤ c := by
  have h₁ : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h₂ : Tendsto (fun n : ℕ => 2 / Real.sqrt (1/20 * (n + 1 : ℕ))) atTop (𝓝 0) := by
    apply Tendsto.const_div_atTop
    apply Real.tendsto_sqrt_atTop.comp
    apply Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨D₀, hD⟩ := eventually_atTop.mp (h₁.eventually (ge_mem_nhds (half_pos hc)))
  obtain ⟨L₀, hL⟩ := eventually_atTop.mp (h₂.eventually (ge_mem_nhds (half_pos hc)))
  refine ⟨L₀, D₀, fun L hL' D hD' => ?_⟩
  unfold rectCost
  linarith [hD D hD', hL L hL']

set_option maxHeartbeats 1600000 in
/-- The estimate at one dimension, with all constants given. -/
theorem removal_step {ε G R β τ b η F : ℝ} {k J L D m : ℕ}
    (hG2 : 2 ≤ G) (hGe : G = Real.exp 20) (hk : 16 * G ≤ k) (hR : 0 ≤ R) (hβ : 0 < β)
    (hβ₁ : β ≤ 1/80) (hβ₂ : 2 * β * (k * R) ^ 2 ≤ Real.log 2)
    (h4G : 4 * G ≤ Real.exp (1/20 * R ^ 2 / 2)) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hb : 0 < b) (hbβ : b ≤ β/1000) (hbτ : b ≤ τ/1000) (hb' : b ≤ 1/1000)
    (hJ : 0.62 ≤ b * J) (hJ1 : 1 ≤ J) (hη : 0 < η) (hηε : η * (4 * (J+1)) ≤ ε)
    (hη' : η ≤ 1/2) (hF : 0 < F) (hFη : F * η = 10) (hLW : (k * R) ^ 2 < (L : ℝ) / 2)
    (hD2 : 2 ≤ D) (hDL : L ! * 2 ^ L ≤ D) (hDF : Real.exp F ≤ D) (hD₀ : (0 : ℝ) < D)
    (hnear : nearCost D τ ≤ Real.exp (-9)) (hrc : rectCost (1/20) D L ≤ Real.exp (-(8/η)))
    (hrc₀ : 0 ≤ rectCost (1/20) D L) (hrc1 : rectCost (1/20) D L ≤ 1)
    (hm : 100 ≤ m) (hpoly : 1024 * ((m:ℝ)+1)^6 ≤ Real.exp (1/100*m))
    (hτm : 32 * ((m:ℝ)+1)^1 ≤ Real.exp (τ/100*m)) (hεm : 4 * ((J:ℝ)+1) ≤ ε/2*m)
    (hβm : 2 ≤ β/1000*m) {l : Fin (m+1) → Fin 5 → ℝ} (hl : ∀ j, Law (l j))
    (hmild : ∀ j, Mild (1/20) (l j)) :
    mass (weight fun _ : Fin m => weight l) (Stuck D L ε) ≤ Real.exp (-(3*m)) := by
  have hl2 := log_two_gt
  have hl2' := log_two_lt
  have hG₀ : 0 < G := by linarith
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm100 : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  -- sizes
  let Y := ⌈Real.exp (b*m)⌉₊
  have hYge : Real.exp (b*m) ≤ Y := Nat.le_ceil _
  have hY1 : 1 < Real.exp (b*m) := Real.one_lt_exp_iff.mpr (by positivity)
  have hY2 : 2 ≤ Y := by
    have : (1 : ℝ) < Y := hY1.trans_le hYge
    have : 1 < Y := by exact_mod_cast this
    omega
  have hYle : (Y : ℝ) ≤ 2 * Real.exp (b*m) := by
    have := (Nat.ceil_lt_add_one (Real.exp_pos (b*m)).le).le
    linarith
  have hYJ : Real.exp (0.62 * m) ≤ (Y : ℝ) ^ J := by
    calc Real.exp (0.62 * m) ≤ Real.exp (J * (b*m)) := by
          apply Real.exp_le_exp.mpr; nlinarith
      _ = Real.exp (b*m) ^ J := Real.exp_natCast_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hYge J
  let X := Y ^ 2
  have hXle : (X : ℝ) ≤ 4 * Real.exp (2*b*m) := by
    calc (X : ℝ) = (Y : ℝ) ^ 2 := by simp [X]
      _ ≤ (2 * Real.exp (b*m)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hYle 2
      _ = 4 * (Real.exp (b*m) * Real.exp (b*m)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hX₀ : (0 : ℝ) < X := by
    have : 0 < X := by positivity
    exact_mod_cast this
  let r := m / 20
  have hrm : r ≤ m := Nat.div_le_self _ _
  have hr₁ : (m : ℝ) / 20 < r + 1 := by
    have : m < 20 * (m/20 + 1) := by omega
    have h : (m : ℝ) < 20 * ((m/20 : ℕ) + 1) := by exact_mod_cast this
    change (m : ℝ)/20 < ((m/20 : ℕ) : ℝ) + 1
    linarith
  have hr₂ : (r : ℝ) ≤ m/20 := Nat.cast_div_le
  have hrX : Real.log X < (r+1) * (β/4) := by
    have h₁ : Real.log X ≤ Real.log 4 + 2*b*m := by
      have := Real.log_le_log hX₀ hXle
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    have h₂ : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have h₃ : (m : ℝ)/20 * (β/4) < (r+1) * (β/4) := mul_lt_mul_of_pos_right hr₁ (by positivity)
    have h₄ : 2*b*m ≤ β/500 * m := by nlinarith
    nlinarith
  let K₀ := ⌊(1-η)*m⌋₊
  have hK₀ : (K₀ : ℝ) ≤ (1-η)*m := Nat.floor_le (by nlinarith)
  have hK₀' : (1-η)*m < K₀ + 1 := Nat.lt_floor_add_one _
  have hK₀m : K₀ ≤ m := by
    have : (K₀ : ℝ) ≤ m := hK₀.trans (by nlinarith)
    exact_mod_cast this
  let K := η*m
  -- the deterministic part
  have hdet : ∀ B : Fin m → Fin (m+1) → Fin 5, Stuck D L ε B →
      (NoShort L B ∧ Near D X τ B) ∨ (NoShort L B ∧ Narrow D K₀ B) ∨
        (ManyZeros D X K B ∧ ¬ Near D X τ B) := by
    rintro B ⟨hfull, hns, q, hq, ⟨v, hv, hkill⟩, hlarge⟩
    by_contra! hno
    obtain ⟨h₁, h₂, h₃⟩ := hno
    have hnear := h₁ hns
    have hbound := card_not_can (Y := Y) (by omega) (K := K) (Nat.lt_succ_self m) hfull
      (h₂ hns) (fun h => hnear (h₃ h)) (by positivity) (hq.split hY2 hJ1 hYJ) hv hkill
    have h₄ : (((m+1) - K₀ : ℕ) : ℝ) ≤ η*m + 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h₅ : ((J : ℝ)+1) * (((m+1 - K₀ : ℕ) : ℝ) + K) ≤ ε*m := by
      have hJ₀ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
      calc ((J : ℝ)+1) * (((m+1 - K₀ : ℕ) : ℝ) + K) ≤ (J+1) * (2*(η*m) + 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); simp only [K]; linarith
        _ = (η * (4*(J+1))) * m / 2 + 2 * (J+1) := by ring
        _ ≤ ε * m / 2 + 2*(J+1) := by
            have := mul_le_mul_of_nonneg_right hηε hm₀.le; linarith
        _ ≤ _ := by linarith
    linarith
  -- the three bounds
  have hpoly' : (1024 : ℝ) ≤ Real.exp (1/100*m) := by
    refine le_trans ?_ hpoly
    have : (1 : ℝ) ≤ ((m:ℝ)+1)^6 := one_le_pow₀ (by linarith)
    linarith
  have hX1 : (X : ℝ) ≤ Real.exp (1/50*m) := by
    refine hXle.trans ?_
    calc 4 * Real.exp (2*b*m) ≤ Real.exp (1/100*m) * Real.exp (1/100*m) := by
          apply mul_le_mul (by linarith) _ (Real.exp_pos _).le (Real.exp_pos _).le
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hXpow (n : ℕ) : (X : ℝ)^n ≤ Real.exp (n * (1/50*m)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hX₀.le hX1 n
  have hpow2 (n : ℕ) (x : ℝ) (hx : (n : ℝ) * Real.log 2 ≤ x) : (2 : ℝ)^n ≤ Real.exp x := by
    rw [← Real.exp_log (show (0:ℝ) < 2^n by positivity), Real.log_pow]
    exact Real.exp_le_exp.mpr hx
  have B₁ : mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ Near D X τ B) ≤
      2 * Real.exp (-(4*m)) := by
    refine (mass_small_order hG2 hR hβ (by linarith) h4G hk (by linarith) hβ₂ hLW hD2
      hDL hl hmild hrm hrX hτ hτ1).trans ?_
    rw [two_mul (Real.exp _)]
    apply add_le_add
    · have e₁ : (2 : ℝ)^(2*m+1) ≤ Real.exp (1.41*m) := by
        apply hpow2; push_cast; nlinarith
      have e₂ : (32 : ℝ)^r ≤ Real.exp (0.18*m) := by
        rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul]
        apply hpow2; push_cast; nlinarith
      have e₃ : (2/G)^(m-r) ≤ Real.exp (-(18*m)) := by
        have h₁ : 2/G = Real.exp (Real.log 2 - 20) := by
          rw [Real.exp_sub, Real.exp_log (by norm_num), hGe]
        rw [h₁, ← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        have h₂ : ((m - r : ℕ) : ℝ) = m - r := Nat.cast_sub hrm
        rw [h₂]
        nlinarith
      calc (X:ℝ)^3 * 2^(2*m+1) * (32^r * (2/G)^(m-r))
          ≤ Real.exp ((3:ℕ) * (1/50*m)) * Real.exp (1.41*m) *
            (Real.exp (0.18*m) * Real.exp (-(18*m))) := by
            have := hXpow 3
            gcongr
        _ = Real.exp ((3:ℕ) * (1/50*m) + 1.41*m + (0.18*m + -(18*m))) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
    · have h₁ : nearCost D τ ^ m ≤ Real.exp (-(9*m)) := by
        calc nearCost D τ ^ m ≤ Real.exp (-9) ^ m :=
              pow_le_pow_left₀ (by unfold nearCost; positivity) hnear m
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
      calc 3 * (X:ℝ)^2 * nearCost D τ ^ m
          ≤ Real.exp (1/100*m) * Real.exp ((2:ℕ) * (1/50*m)) * Real.exp (-(9*m)) := by
            have := hXpow 2
            have : (3:ℝ) ≤ Real.exp (1/100*m) := by linarith
            have hn₀ : 0 ≤ nearCost D τ ^ m := pow_nonneg (by unfold nearCost; positivity) m
            gcongr
        _ = Real.exp (1/100*m + (2:ℕ) * (1/50*m) + -(9*m)) := by
            rw [Real.exp_add, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
  have B₂ : mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ Narrow D K₀ B) ≤
      Real.exp (-(4*m)) := by
    refine (rect_test (by norm_num) hl hmild hD2 hDL hrc1).trans ?_
    have h₁ : rectCost (1/20) D L ^ (m - K₀) ≤ Real.exp (-(8*m)) := by
      calc rectCost (1/20) D L ^ (m - K₀) ≤ Real.exp (-(8/η)) ^ (m - K₀) :=
            pow_le_pow_left₀ hrc₀ hrc _
        _ = Real.exp (((m - K₀ : ℕ) : ℝ) * -(8/η)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have h₂ : η*m ≤ ((m - K₀ : ℕ) : ℝ) := by
            rw [Nat.cast_sub hK₀m]; linarith
          have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 8/η by positivity)
          have h₄ : η*m*(8/η) = 8*m := by field_simp
          linarith
    have h₅ : (1 + m * (2 * (m+1)^2 : ℕ) : ℝ) ≤ Real.exp (1/100*m) := by
      refine le_trans ?_ hpoly
      push_cast
      have h₆ : (1:ℝ) ≤ (m:ℝ)+1 := by linarith
      have h₇ : ((m:ℝ)+1)^3 ≤ ((m:ℝ)+1)^6 := pow_le_pow_right₀ h₆ (by norm_num)
      have h₈ : (1:ℝ) ≤ ((m:ℝ)+1)^3 := one_le_pow₀ h₆
      nlinarith [sq_nonneg ((m:ℝ)+1)]
    have e₁ : (2:ℝ)^(m+1) ≤ Real.exp (0.71*m) := by apply hpow2; push_cast; nlinarith
    have e₂ : (2:ℝ)^m ≤ Real.exp (0.71*m) := by apply hpow2; nlinarith
    calc (2:ℝ)^(m+1) * 2^m * (1 + m * (2 * (m+1)^2 : ℕ)) * rectCost (1/20) D L ^ (m-K₀)
        ≤ Real.exp (0.71*m) * Real.exp (0.71*m) * Real.exp (1/100*m) * Real.exp (-(8*m)) := by
          gcongr
      _ = Real.exp (0.71*m + 0.71*m + 1/100*m + -(8*m)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have B₃ : mass (weight fun _ : Fin m => weight l)
      (fun B => ManyZeros D X K B ∧ ¬ Near D X τ B) ≤ Real.exp (-(4*m)) := by
    refine (mass_manyZeros hl (by norm_num) hmild (by omega) hF.le).trans ?_
    have h₁ : F * K = 10*m := by simp only [K]; rw [← mul_assoc, hFη]
    have h₂ : ((m:ℝ)+1) * (Real.exp F / D) ≤ m+1 := by
      have : Real.exp F / D ≤ 1 := by rw [div_le_one hD₀]; exact hDF
      nlinarith
    have h₃ : (m:ℝ) * ((X:ℝ)^2 * Real.exp (-(1/20 * (τ*m)))) ≤ 1 := by
      have e₁ : (X:ℝ)^2 ≤ 16 * Real.exp (4*b*m) := by
        calc (X:ℝ)^2 ≤ (4 * Real.exp (2*b*m))^2 := pow_le_pow_left₀ hX₀.le hXle 2
          _ = 16 * (Real.exp (2*b*m) * Real.exp (2*b*m)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
      have e₂ : (m:ℝ) * 16 ≤ Real.exp (τ/100*m) := by
        refine le_trans ?_ hτm; rw [pow_one]; linarith
      calc (m:ℝ) * ((X:ℝ)^2 * Real.exp (-(1/20 * (τ*m))))
          ≤ m * (16 * Real.exp (4*b*m) * Real.exp (-(1/20 * (τ*m)))) := by gcongr
        _ = m * 16 * (Real.exp (4*b*m) * Real.exp (-(1/20 * (τ*m)))) := by ring
        _ ≤ Real.exp (τ/100*m) * (Real.exp (4*b*m) * Real.exp (-(1/20 * (τ*m)))) := by gcongr
        _ = Real.exp (τ/100*m + (4*b*m + -(1/20 * (τ*m)))) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc (X:ℝ)^3 * Real.exp (-(F*K) + (m+1) * (Real.exp F / D) +
          m * ((X:ℝ)^2 * Real.exp (-(1/20 * (τ*m)))))
        ≤ Real.exp ((3:ℕ) * (1/50*m)) * Real.exp (-(10*m) + (m+1) + 1) := by
          have := hXpow 3
          rw [h₁]
          gcongr
      _ = Real.exp ((3:ℕ) * (1/50*m) + (-(10*m) + (m+1) + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
  refine (mass_mono hlaw.nonneg hdet).trans ((mass_or_le hlaw.nonneg _ _).trans
    ((add_le_add B₁ ((mass_or_le hlaw.nonneg _ _).trans (add_le_add B₂ B₃))).trans ?_))
  have h₁ : 4 * Real.exp (-(4*m)) ≤ Real.exp (-(3*m)) := by
    calc 4 * Real.exp (-(4*m)) ≤ Real.exp (1/100*m) * Real.exp (-(4*m)) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (1/100*m + -(4*m)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Lemma (removing a column). The support bound and the threshold for the primes are
fixed before the laws and the dimension. -/
theorem removal {ε : ℝ} (hε : 0 < ε) :
    ∃ L D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ m : ℕ in atTop, ∀ l : Fin (m+1) → Fin 5 → ℝ,
      (∀ j, Law (l j)) → (∀ j, Mild (1/20) (l j)) →
        mass (weight fun _ : Fin m => weight l) (Stuck D L ε) ≤ Real.exp (-(3*m)) := by
  -- constants of the auxiliary comparison
  let G := Real.exp 20
  have hG2 : 2 ≤ G := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hG₀ : 0 < G := by linarith
  let k := ⌈16 * G⌉₊
  have hk : 16 * G ≤ k := Nat.le_ceil _
  have hk₀ : (0 : ℝ) < k := by linarith
  let R : ℝ := 30
  let W : ℝ := (k * R) ^ 2
  have hW : 0 < W := by positivity
  have hl2 := log_two_gt
  have hl2' := log_two_lt
  let β := min (1/80) (Real.log 2 / (2 * W))
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ₁ : β ≤ 1/80 := min_le_left _ _
  have hβ₂ : 2 * β * (k * R) ^ 2 ≤ Real.log 2 := by
    have h : β ≤ Real.log 2 / (2 * W) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    change 2 * β * W ≤ _
    linarith
  have h4G : 4 * G ≤ Real.exp (1/20 * R ^ 2 / 2) := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    calc 4 * G ≤ Real.exp 2 * Real.exp 20 := mul_le_mul_of_nonneg_right this hG₀.le
      _ = Real.exp 22 := by rw [← Real.exp_add]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num [R])
  -- the metric constant
  let s := Real.exp (-10) / 128
  have hs : 0 < s := by positivity
  let τ := s ^ 2
  have hτ : 0 < τ := by positivity
  have hsτ : Real.sqrt τ = s := Real.sqrt_sq hs.le
  have hs1 : s ≤ 1 := by
    have : Real.exp (-10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    simp only [s]; linarith
  have hτ1 : τ ≤ 1 := pow_le_one₀ hs.le hs1
  -- the exponent of the group size
  let b := min (β/1000) (τ/1000)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbβ : b ≤ β/1000 := min_le_left _ _
  have hbτ : b ≤ τ/1000 := min_le_right _ _
  have hb' : b ≤ 1/1000 := hbτ.trans (by linarith)
  let J := ⌈0.62 / b⌉₊
  have hJ : 0.62 ≤ b * J := by
    have : 0.62 / b ≤ J := Nat.le_ceil _
    rwa [div_le_iff₀' hb] at this
  have hJ1 : 1 ≤ J := Nat.ceil_pos.mpr (by positivity)
  let η := min (ε / (4 * (J+1))) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η * (4 * (J+1)) ≤ ε := by
    have : η ≤ ε / (4 * (J+1)) := min_le_left _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hη' : η ≤ 1/2 := min_le_right _ _
  let F := 10 / η
  have hF : 0 < F := by positivity
  have hFη : F * η = 10 := div_mul_cancel₀ _ hη.ne'
  obtain ⟨L₁, D₁, hcost⟩ := exists_small_cost (Real.exp_pos (-(8/η)))
  let L := max L₁ (⌈2 * W⌉₊ + 1)
  have hL₁ : L₁ ≤ L := le_max_left _ _
  have hLW : (k * R) ^ 2 < (L : ℝ) / 2 := by
    have h₁ : 2 * W ≤ ⌈2 * W⌉₊ := Nat.le_ceil _
    have h₂ : (⌈2 * W⌉₊ + 1 : ℕ) ≤ L := le_max_right _ _
    have h₃ : ((⌈2 * W⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast h₂
    push_cast at h₃
    change W < _
    linarith
  let D₀ := max (max D₁ 2) (max (L ! * 2 ^ L) (max ⌈Real.exp F⌉₊ ⌈128 * Real.exp 10⌉₊))
  refine ⟨L, D₀, fun D hD => ?_⟩
  have hDD₁ : D₁ ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have hD2 : 2 ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hDL : L ! * 2 ^ L ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hDF : Real.exp F ≤ D := by
    have h : ⌈Real.exp F⌉₊ ≤ D :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hD10 : 128 * Real.exp 10 ≤ D := by
    have h : ⌈128 * Real.exp 10⌉₊ ≤ D :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hD₀ : (0 : ℝ) < D := by linarith [Real.exp_pos 10]
  have hnear : nearCost D τ ≤ Real.exp (-9) := by
    unfold nearCost
    rw [hsτ]
    have h₁ : 1 / (D : ℝ) ≤ s := by
      rw [div_le_iff₀ hD₀]
      have : s * (128 * Real.exp 10) = 1 := by
        simp only [s]; rw [Real.exp_neg]; field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left hD10 hs.le
    calc 16 * Real.exp 1 * (1/D + 2 * s) ≤ 16 * Real.exp 1 * (3 * s) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = 48/128 * (Real.exp 1 * Real.exp (-10)) := by simp only [s]; ring
      _ = 48/128 * Real.exp (-9) := by rw [← Real.exp_add]; norm_num
      _ ≤ _ := by linarith [Real.exp_pos (-9)]
  have hrc : rectCost (1/20) D L ≤ Real.exp (-(8/η)) := hcost L hL₁ D hDD₁
  have hrc₀ := rectCost_nonneg (1/20) D L
  have hrc1 : rectCost (1/20) D L ≤ 1 := hrc.trans (Real.exp_le_one_iff.mpr (by
    have : 0 < 8/η := by positivity
    linarith))
  filter_upwards [eventually_ge_atTop 100, eventually_poly_le 1024 6 (show (0:ℝ) < 1/100 by norm_num),
    eventually_poly_le 32 1 (show (0:ℝ) < τ/100 by positivity),
    eventually_linear_le (4 * (J+1)) (show (0:ℝ) < ε/2 by positivity),
    eventually_linear_le 2 (show (0:ℝ) < β/1000 by positivity)]
    with m hm hpoly hτm hεm hβm l hl hmild
  exact removal_step hG2 rfl hk (by norm_num) hβ hβ₁ hβ₂ h4G hτ hτ1 hb hbβ hbτ hb' hJ hJ1 hη hηε
    hη' hF hFη hLW hD2 hDL hDF hD₀ hnear hrc hrc₀ hrc1 hm hpoly hτm hεm hβm hl hmild

end FiniteMath.SecondTerm
end
