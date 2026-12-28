module

public import Review.BlocksBudgetProof.Below
public import Review.LostBudgetProof.Equal

set_option linter.unusedSectionVars false
@[expose] public section

/-! # A budget of T trials spent on groups of one size -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

variable {ι : Type*} [Fintype ι]

def riskEqual (R : Kind ι) (b h T : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (N : ℕ) (_ : (Fintype.card ι).choose b * (n*N) ≤ T), risk R b h n N

def riskDrawnEqual (R : Kind ι) {b : ℕ} (w : Blk ι b → ℝ) (h T : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (N : ℕ) (_ : n*N ≤ T), riskDrawn R w h n N

theorem empty_balanced (R : Kind ι) (b h T : ℕ) : riskEqual R b h T ≤ risk R b h 0 0 :=
  iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le _ (Nat.zero_le _)))

theorem empty_drawn (R : Kind ι) {b : ℕ} (w : Blk ι b → ℝ) (h T : ℕ) :
    riskDrawnEqual R w h T ≤ riskDrawn R w h 0 0 :=
  iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le _ (Nat.zero_le _)))

def rateEqual (h T : ℕ) : ℝ :=
  if h = 1 then (T:ℝ)^(-(1/2:ℝ)) else (T:ℝ)^(-(((2*h-1 : ℕ):ℝ)/((8*h-6 : ℕ):ℝ)))

theorem exponent {h : ℕ} (hh : 1 ≤ h) :
    ((2*h-1 : ℕ):ℝ)/((8*h-6 : ℕ):ℝ) = ((2*h-1 : ℕ):ℝ)/(4*((2*h-1 : ℕ):ℝ)-2) := by
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

theorem exponent_four {h : ℕ} (hh : 1 ≤ h) : 1/((4*h-2 : ℕ):ℝ) = 1/(2*((2*h-1 : ℕ):ℝ)) := by
  congr 1
  rw [show 4*h-2 = 2*(2*h-1) by omega]; push_cast; ring

/-- The rate is at least the rate of the budget. -/
theorem rate_ge {h n N T : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) (hN : 1 ≤ N) (hT : n*N ≤ T) :
    rateEqual h T ≤ rate h n N := by
  unfold rateEqual rate
  split_ifs with h1
  · have : (0:ℝ) < (n:ℝ)*N := by
      have : 0 < n*N := Nat.mul_pos hn hN
      exact_mod_cast this
    exact Real.rpow_le_rpow_of_nonpos this (by exact_mod_cast hT) (by norm_num)
  · rw [exponent hh, exponent_four hh]
    exact LostBudget.balance hn hN hT (by exact_mod_cast (by omega : 1 ≤ 2*h-1))

theorem rateEqual_pos {h T : ℕ} (hT : 1 ≤ T) : 0 < rateEqual h T := by
  have : (0:ℝ) < T := by exact_mod_cast hT
  unfold rateEqual; split_ifs <;> positivity

theorem rateEqual_le_one {h T : ℕ} (hT : 1 ≤ T) : rateEqual h T ≤ 1 := by
  have : (1:ℝ) ≤ T := by exact_mod_cast hT
  unfold rateEqual
  split_ifs
  · exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)
  · exact Real.rpow_le_one_of_one_le_of_nonpos this (by
      have : 0 ≤ ((2*h-1 : ℕ):ℝ)/((8*h-6 : ℕ):ℝ) := by positivity
      linarith)

/-- For small budgets the rate is bounded below. -/
theorem rateEqual_small {h T K : ℕ} (hh : 1 ≤ h) (hT : 1 ≤ T) (hK : T ≤ K) : 1 ≤ K * rateEqual h T := by
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have T1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have : (T:ℝ)^(-(1:ℝ)) ≤ rateEqual h T := by
    unfold rateEqual
    split_ifs
    · exact Real.rpow_le_rpow_of_exponent_le T1 (by norm_num)
    · refine Real.rpow_le_rpow_of_exponent_le T1 (neg_le_neg ?_)
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (by omega : 2*h-1 ≤ 8*h-6)
  rw [Real.rpow_neg_one] at this
  calc (1:ℝ) = T * (T:ℝ)⁻¹ := by field_simp
    _ ≤ K * rateEqual h T := mul_le_mul (by exact_mod_cast hK) this (by positivity) (by positivity)

/-- A size with the rate of the budget. -/
theorem good_size {h : ℕ} (hh : 1 ≤ h) {T : ℕ} (hT : 1 ≤ T) (big : (2*h-1)^3 ≤ T) :
    ∃ n N : ℕ, 1 ≤ n ∧ 1 ≤ N ∧ n*N ≤ T ∧ 2*h-1 ≤ n ∧ (h = 1 → n = 1 ∧ N = T) ∧
      rate h n N ≤ 6 * rateEqual h T := by
  by_cases h1 : h = 1
  · subst h1
    have p := rateEqual_pos (h := 1) hT
    refine ⟨1, T, le_rfl, hT, by omega, by omega, fun _ => ⟨rfl, rfl⟩, ?_⟩
    have : rate 1 1 T = rateEqual 1 T := by simp [rate, rateEqual]
    linarith
  · obtain ⟨n, N, a, b, c, d, e⟩ := LostBudget.choose_size hT (L := 2*h-1) (by omega) big
    refine ⟨n, N, a, b, c, d, fun k => absurd k h1, ?_⟩
    rw [rate, rateEqual, if_neg h1, if_neg h1, exponent hh, exponent_four hh]
    exact e

/-- Rounding the budget changes the rate by a constant factor. -/
theorem rateEqual_scale {h T T' K : ℕ} (hh : 1 ≤ h) (hT : 1 ≤ T) (hK : 1 ≤ K) (l : T ≤ K * T') :
    rateEqual h T' ≤ K * rateEqual h T := by
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have K1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have K0 : (0:ℝ) < K := by linarith
  have key : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → (T':ℝ)^(-α) ≤ K * (T:ℝ)^(-α) := by
    intro α a0 a1
    have le : (T:ℝ)/K ≤ T' := by rw [div_le_iff₀ K0, mul_comm]; exact_mod_cast l
    calc (T':ℝ)^(-α) ≤ ((T:ℝ)/K)^(-α) := Real.rpow_le_rpow_of_nonpos (by positivity) le (by linarith)
      _ = (K:ℝ)^α * (T:ℝ)^(-α) := by
          rw [Real.div_rpow T0.le K0.le, Real.rpow_neg K0.le α]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Fit.rpow_le_self' K1 a1) (by positivity)
  unfold rateEqual
  split_ifs
  · exact key _ (by norm_num) (by norm_num)
  · refine key _ (by positivity) (div_le_one_of_le₀ ?_ (by positivity))
    exact_mod_cast (by omega : 2*h-1 ≤ 8*h-6)

theorem equal_balanced (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateEqual h T) ≤ riskEqual R b h T ∧
        riskEqual R b h T ≤ ENNReal.ofReal (C * rateEqual h T) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a₁, C₁, a10, H⟩ := order_balanced m b h hb hm h0 hh
  obtain ⟨a₂, a20, H2⟩ := LostRisk.below m h (by omega) h0
  set M := m.choose b with hM
  have M0 : 0 < M := Nat.choose_pos hm.le
  set Q := M * ((2*h-1)^3 + 1) with hQ
  refine ⟨min a₁ (min (a₂/2) (1/2)), 6*max C₁ 0*((2*M : ℕ):ℝ) + Q, by positivity,
    fun R hR T hT => ⟨?_, ?_⟩⟩
  · have r0 := rateEqual_pos (h := h) hT
    have r1 := rateEqual_le_one (h := h) hT
    refine le_iInf fun n => le_iInf fun N => le_iInf fun hnN => ?_
    rw [Fintype.card_fin, ← hM] at hnN
    have small {v : ℝ} (hv : min a₁ (min (a₂/2) (1/2)) ≤ v) :
        ENNReal.ofReal (min a₁ (min (a₂/2) (1/2)) * rateEqual h T) ≤ ENNReal.ofReal v :=
      ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (by positivity) r1).trans hv)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine le_iInf₂ fun S hS => ?_
      obtain ⟨μ, lμ, ⟨s, hs, z⟩, l⟩ := no_data (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp)
        (hS.1 fun _ j => j.elim0)
      refine ((small ((min_le_right _ _).trans (min_le_right _ _))).trans l).trans ?_
      rw [← error_no_groups S μ]
      exact le_iSup₂_of_le μ ⟨lμ, s, hs.trans h0, z⟩ le_rfl
    · by_cases hn : 2*h-1 ≤ n
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (H R hR n N hn hN).1
        refine mul_le_mul (min_le_left _ _) (rate_ge h0 (by omega) hN ?_) r0.le a10.le
        exact (Nat.le_mul_of_pos_left _ M0).trans hnN
      · refine le_iInf₂ fun S hS => ?_
        have l := H2 id n (M*N) (by rw [largest_id (by omega), one_mul]; omega) (Nat.mul_pos M0 hN)
        obtain ⟨μ, lμ, aμ, l⟩ := from_labels (by omega) a20 l (kept_kind hR) hS
        refine ((small ((min_le_right _ _).trans (min_le_left _ _))).trans l).trans ?_
        exact le_iSup₂_of_le μ ⟨lμ, aμ⟩ le_rfl
  · have r0 := rateEqual_pos (h := h) hT
    have C0 : 0 ≤ max C₁ 0 := le_max_right _ _
    by_cases big : Q ≤ T
    · have hT' : (2*h-1)^3 + 1 ≤ T/M := by
        rw [Nat.le_div_iff_mul_le M0, mul_comm]; exact big
      obtain ⟨n, N, hn, hN, le, hL, _, r⟩ := good_size h0 (T := T/M) (by omega) (by omega)
      refine (iInf_le_of_le n (iInf_le_of_le N (iInf_le_of_le ?_ le_rfl))).trans
        ((H R hR n N hL hN).2.trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [Fintype.card_fin, ← hM]
        exact (Nat.mul_le_mul_left M le).trans (Nat.mul_div_le T M)
      · have sc : rateEqual h (T/M) ≤ ((2*M : ℕ):ℝ) * rateEqual h T := by
          refine rateEqual_scale h0 hT (by omega) ?_
          have h1 : T/M ≥ 1 := by omega
          have := Nat.div_add_mod T M
          have := Nat.mod_lt T M0
          nlinarith
        have rn : 0 ≤ rate h n N := by unfold rate; split_ifs <;> positivity
        calc C₁ * rate h n N ≤ max C₁ 0 * (6 * (((2*M : ℕ):ℝ) * rateEqual h T)) :=
              mul_le_mul (le_max_left _ _) (r.trans (mul_le_mul_of_nonneg_left sc (by norm_num))) rn C0
          _ ≤ _ := by
              have : 0 ≤ (Q:ℝ) * rateEqual h T := by positivity
              linarith
    · refine (empty_balanced R b h T).trans
        ((risk_no_groups R h).trans ?_)
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((rateEqual_small h0 hT (K := Q) (by omega)).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ r0.le
      have : 0 ≤ 6*max C₁ 0*((2*M : ℕ):ℝ) := by positivity
      linarith

theorem equal_drawn (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b)
    (w : Blk (Fin m) b → ℝ) (hw : weights w) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateEqual h T) ≤ riskDrawnEqual R w h T ∧
        riskDrawnEqual R w h T ≤ ENNReal.ofReal (C * rateEqual h T) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a₁, C₁, a10, H⟩ := order_drawn m b h hb hm h0 hh w hw
  obtain ⟨a₂, a20, H2⟩ := LostRisk.below m h (by omega) h0
  obtain ⟨p, p0, p1, hp, _⟩ := exists_least hw (by simpa using hm)
  have ρ0 := together_nonneg hw
  have ρ1 : together w ≤ 1 - p := by
    have ne2 : Nonempty {p : Fin m × Fin m // p.1 ≠ p.2} :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩
    refine ciSup_le fun x => ?_
    obtain ⟨B, hB, cB⟩ := Finset.exists_subset_card_eq (s := univ.erase x.1.1) (n := b) (by
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
    have out : x.1.1 ∉ B := fun h => by simpa using hB h
    have s := Finset.sum_filter_add_sum_filter_not univ (fun B : Blk (Fin m) b => x.1.1 ∈ B.1 ∧ x.1.2 ∈ B.1) w
    rw [hw.2] at s
    have mem : (⟨B, cB⟩ : Blk (Fin m) b) ∈
        univ.filter fun B : Blk (Fin m) b => ¬(x.1.1 ∈ B.1 ∧ x.1.2 ∈ B.1) :=
      Finset.mem_filter.mpr ⟨mem_univ _, fun h => out h.1⟩
    have := (hp ⟨B, cB⟩).trans (Finset.single_le_sum (f := w) (fun B _ => (hw.1 B).le) mem)
    have t : Design.hidden w x.1.1 x.1.2 =
        ∑ B ∈ univ.filter fun B : Blk (Fin m) b => x.1.1 ∈ B.1 ∧ x.1.2 ∈ B.1, w B := by
      unfold Design.hidden
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext B; simp
    change Design.hidden w x.1.1 x.1.2 ≤ 1 - p
    rw [t]
    linarith
  set Q := (2*h-1)^3 with hQ
  refine ⟨min a₁ (min (a₂/2) (1/2)), max C₁ 0*(6 + 1/p) + Q, by positivity,
    fun R hR T hT => ⟨?_, ?_⟩⟩
  · have r0 := rateEqual_pos (h := h) hT
    have r1 := rateEqual_le_one (h := h) hT
    refine le_iInf fun n => le_iInf fun N => le_iInf fun hnN => ?_
    have small {v : ℝ} (hv : min a₁ (min (a₂/2) (1/2)) ≤ v) :
        ENNReal.ofReal (min a₁ (min (a₂/2) (1/2)) * rateEqual h T) ≤ ENNReal.ofReal v :=
      ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (by positivity) r1).trans hv)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine le_iInf₂ fun S hS => ?_
      obtain ⟨μ, lμ, ⟨s, hs, z⟩, l⟩ := no_data (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp)
        (hS.1 fun j => j.elim0)
      refine ((small ((min_le_right _ _).trans (min_le_right _ _))).trans l).trans ?_
      rw [← drawnError_no_groups w S μ]
      exact le_iSup₂_of_le μ ⟨lμ, s, hs.trans h0, z⟩ le_rfl
    · by_cases hn : 2*h-1 ≤ n
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (H R hR n N hn hN).1
        refine mul_le_mul (min_le_left _ _) ((rate_ge h0 (by omega) hN hnN).trans ?_) r0.le a10.le
        unfold rateDrawn
        split_ifs
        · exact le_add_of_nonneg_right (pow_nonneg ρ0 N)
        · exact le_rfl
      · refine le_iInf₂ fun S hS => ?_
        have l := H2 id n N (by rw [largest_id (by omega), one_mul]; omega) hN
        obtain ⟨μ, lμ, aμ, l⟩ := drawn_from_labels (by omega) a20 l (kept_kind hR) hw hS
        refine ((small ((min_le_right _ _).trans (min_le_left _ _))).trans l).trans ?_
        exact le_iSup₂_of_le μ ⟨lμ, aμ⟩ le_rfl
  · have r0 := rateEqual_pos (h := h) hT
    have C0 : 0 ≤ max C₁ 0 := le_max_right _ _
    by_cases big : Q ≤ T
    · obtain ⟨n, N, hn, hN, le, hL, single, r⟩ := good_size h0 hT big
      refine (iInf_le_of_le n (iInf_le_of_le N (iInf_le_of_le le le_rfl))).trans
        ((H R hR n N hL hN).2.trans (ENNReal.ofReal_le_ofReal ?_))
      have T0 : (0:ℝ) < T := by exact_mod_cast hT
      have T1 : (1:ℝ) ≤ T := by exact_mod_cast hT
      have rn : 0 ≤ rate h n N := by unfold rate; split_ifs <;> positivity
      have rd : rateDrawn (together w) h n N ≤ (6 + 1/p) * rateEqual h T := by
        unfold rateDrawn
        split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := single h1
          have : together w ^ N ≤ 1/p * rateEqual h N := by
            calc together w ^ N ≤ (1-p)^N := pow_le_pow_left₀ ρ0 ρ1 N
              _ ≤ (Real.exp (-p))^N := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) N
              _ = (Real.exp (p*N))⁻¹ := by rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; ring
              _ ≤ (p*N)⁻¹ := inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (p*N)])
              _ = 1/p * (N:ℝ)^(-(1:ℝ)) := by rw [Real.rpow_neg_one]; field_simp
              _ ≤ _ := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [rateEqual, if_pos h1]
                  exact Real.rpow_le_rpow_of_exponent_le T1 (by norm_num)
          linarith
        · have : 0 ≤ 1/p * rateEqual h T := by positivity
          linarith
      have dn : 0 ≤ rateDrawn (together w) h n N := by
        have := pow_nonneg ρ0 N
        unfold rateDrawn; split_ifs <;> linarith
      calc C₁ * rateDrawn (together w) h n N ≤ max C₁ 0 * ((6 + 1/p) * rateEqual h T) :=
            mul_le_mul (le_max_left _ _) rd dn C0
        _ ≤ _ := by
            have : 0 ≤ (Q:ℝ) * rateEqual h T := by positivity
            linarith
    · refine (empty_drawn R w h T).trans
        ((riskDrawn_no_groups R w h).trans ?_)
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((rateEqual_small h0 hT (K := Q) (by omega)).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ r0.le
      have : 0 ≤ max C₁ 0*(6 + 1/p) := by positivity
      linarith

end Budget
end ChangingBlocks
