module

public import Review.SymmCountLevelsProof.Upper
public import Review.SymmetricLower.Solution

@[expose] public section

/-! # The rational count, given the catalogue of Theorem 10.1 -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

theorem lead_mono {n s t : ℝ} (s0 : 0 ≤ s) (hst : s ≤ t) (htn : t ≤ n) : lead n s ≤ lead n t := by
  refine max_le_max (by gcongr) ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hst) (by linarith : 0 ≤ 4*n - s - t)]

/-- `s ω_s = O(t ω_t)` for `s ≤ t`. -/
theorem omega_mono {s t : ℝ} (s1 : 1 ≤ s) (hst : s ≤ t) : s * omega s ≤ 2 * (t * omega t) := by
  have sp : 0 < s := by linarith
  have tp : 0 < t := by linarith
  have T1 := one_le_scaleT (by linarith : 0 ≤ s)
  have T2 := one_le_scaleT (by linarith : 0 ≤ t)
  have hT : scaleT s ≤ scaleT t := Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hTT : scaleT t ≤ scaleT s + 2*(t/s) := by
    have h1 : t + 2 ≤ (s+2)*(t/s) := by
      have : (s+2)*(t/s) = t + 2*(t/s) := by field_simp
      rw [this]
      have : 1 ≤ t/s := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have h2 : Real.logb 2 (t/s) ≤ 2*(t/s) := by
      have l2 : (1:ℝ)/2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ)); norm_num at this ⊢; linarith
      have p : 0 < t/s := by positivity
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      have := Real.log_le_sub_one_of_pos p
      nlinarith
    calc scaleT t ≤ Real.logb 2 ((s+2)*(t/s)) :=
          Real.logb_le_logb_of_le one_lt_two (by linarith) h1
      _ = scaleT s + Real.logb 2 (t/s) := by
          rw [Real.logb_mul (by linarith) (by positivity)]; rfl
      _ ≤ _ := by linarith
  set l := Real.logb 2 (2*scaleT t) with hl
  have l1 : 1 ≤ l := by
    rw [hl, Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith
  have l2 : Real.logb 2 (2*scaleT s) ≤ l :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have key : s^2 * (Real.logb 2 (2*scaleT s)/scaleT s) ≤ 4 * (t^2 * (l/scaleT t)) := by
    have h1 : s^2 * (Real.logb 2 (2*scaleT s)/scaleT s) ≤ s^2*(l/scaleT s) := by gcongr
    refine h1.trans ?_
    have h2 : s^2/scaleT s ≤ 4*(t^2/scaleT t) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      have h3 : s^2*scaleT t ≤ s^2*scaleT s + 2*(s*t) := by
        calc s^2*scaleT t ≤ s^2*(scaleT s + 2*(t/s)) := by gcongr
          _ = _ := by field_simp
      have h4 : s^2 ≤ t^2 := by gcongr
      have h5 : s*t ≤ t^2 := by nlinarith
      have h6 : 0 ≤ t^2 := sq_nonneg t
      nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ scaleT s)]
    calc s^2*(l/scaleT s) = l*(s^2/scaleT s) := by ring
      _ ≤ l*(4*(t^2/scaleT t)) := by gcongr
      _ = _ := by ring
  unfold omega
  have e1 : s * Real.sqrt (Real.logb 2 (2*scaleT s)/scaleT s) =
      Real.sqrt (s^2 * (Real.logb 2 (2*scaleT s)/scaleT s)) := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (by linarith)]
  have e2 : 2*(t * Real.sqrt (l/scaleT t)) = Real.sqrt (4 * (t^2 * (l/scaleT t))) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq (by linarith)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e1, e2]
  exact Real.sqrt_le_sqrt key

theorem rank_zero_card (n : ℕ) (hollow : Bool) : (family n 0 hollow true).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro X hX Y hY
  have z : ∀ X ∈ family n 0 hollow true, rational X = 0 := by
    intro X hX
    have := (mem_filter.1 hX).2.2
    simp only [ite_true] at this
    rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at this
    exact Matrix.toLin'.injective (this.trans (map_zero _).symm)
  exact rational_inj ((z X hX).trans (z Y hY).symm)

theorem upper_count {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) (hN : Catalogues) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      ((family n t hollow exactRank).card : ℝ) ≤ (2:ℝ)^(lead n t + K*((n:ℝ)*t*omega t)) := by
  obtain ⟨K, K0, hK⟩ := exact_upper hc hN
  refine ⟨2*K+2, by positivity, fun n t hollow ex ht htn => ?_⟩
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have nt : (t:ℝ) ≤ n := by exact_mod_cast htn
  have n0 : (0:ℝ) ≤ n := by linarith
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  set V := (n:ℝ)*t*omega t with hV
  have V0 : 0 ≤ V := by positivity
  have L0 : 0 ≤ lead n t := le_trans (by positivity) (le_max_left _ _)
  have one : ∀ s ≤ t, ((family n s hollow true).card : ℝ) ≤ (2:ℝ)^(lead n t + 2*K*V) := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · refine le_trans (by exact_mod_cast rank_zero_card n hollow) (Real.one_le_rpow one_le_two ?_)
      positivity
    · refine (hK n s hollow hs0 (hs.trans htn)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs0
      have st : (s:ℝ) ≤ t := by exact_mod_cast hs
      have h1 := lead_mono (by linarith) st nt
      have h2 : (n:ℝ)*s*omega s ≤ 2*V := by
        calc (n:ℝ)*s*omega s = n*(s*omega s) := by ring
          _ ≤ n*(2*(t*omega t)) := mul_le_mul_of_nonneg_left (omega_mono s1 st) n0
          _ = _ := by rw [hV]; ring
      have : K*((n:ℝ)*s*omega s) ≤ K*(2*V) := by gcongr
      linarith
  cases ex with
  | true => exact (one t le_rfl).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
  | false =>
    have cov : family n t hollow false ⊆ (range (t+1)).biUnion fun s => family n s hollow true := by
      intro X hX
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
      simp only [Bool.false_eq_true, ite_false] at h2
      exact mem_biUnion.2 ⟨(rational X).rank, mem_range.2 (Nat.lt_succ_of_le h2),
        mem_filter.2 ⟨mem_univ _, h1, by simp⟩⟩
    have tV : (t:ℝ) ≤ 2*V := by
      have h1 := inv_le_omega (by linarith : (0:ℝ) ≤ t)
      have h2 := scaleT_le (by omega : 1 ≤ t)
      have h3 := one_le_scaleT (by linarith : (0:ℝ) ≤ t)
      have h4 : 1 ≤ omega t * scaleT t := by rwa [div_le_iff₀ (by linarith)] at h1
      have h5 : 1 ≤ 2*(t*omega t) := by nlinarith
      calc (t:ℝ) ≤ n*1 := by linarith
        _ ≤ n*(2*(t*omega t)) := by gcongr
        _ = _ := by rw [hV]; ring
    have t2 : (t:ℝ)+1 ≤ (2:ℝ)^(t:ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := t))
    calc ((family n t hollow false).card : ℝ)
        ≤ ((∑ s ∈ range (t+1), (family n s hollow true).card : ℕ) : ℝ) :=
          Nat.cast_le.2 ((card_le_card cov).trans card_biUnion_le)
      _ ≤ ∑ _s ∈ range (t+1), (2:ℝ)^(lead n t + 2*K*V) := by
          push_cast
          exact sum_le_sum fun s hs => one s (Nat.lt_succ_iff.1 (mem_range.1 hs))
      _ = ((t:ℝ)+1) * (2:ℝ)^(lead n t + 2*K*V) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2:ℝ)^(t:ℝ) * (2:ℝ)^(lead n t + 2*K*V) := by gcongr
      _ = (2:ℝ)^((t:ℝ) + (lead n t + 2*K*V)) := by rw [← Real.rpow_add two_pos]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem lower_count (n t : ℕ) (hollow exactRank : Bool) (ht : 2 ≤ t) (hn : t ≤ n) :
    (2:ℝ)^(lead n t - 2*n) ≤ ((family n t hollow exactRank).card : ℝ) := by
  have h := FiniteMath.Verification.SymmetricLower.lower n t ht hn hollow exactRank
  have e : FiniteMath.Verification.SymmetricLower.family n t hollow exactRank =
      family n t hollow exactRank := rfl
  rw [e] at h
  set N := (family n t hollow exactRank).card with hN
  have h' : (2:ℝ)^((max (4*t^2) (4*n*t-t^2) : ℕ) : ℝ) ≤ (2:ℝ)^((16*n : ℕ):ℝ) * (N:ℝ)^8 := by
    rw [Real.rpow_natCast, Real.rpow_natCast]; exact_mod_cast h
  have hle : 8*lead n t ≤ ((max (4*t^2) (4*n*t-t^2) : ℕ) : ℝ) := by
    have h1 : t^2 ≤ 4*n*t := by nlinarith
    rw [Nat.cast_max, Nat.cast_sub h1]
    push_cast
    unfold lead
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
    refine max_le_max (le_of_eq (by ring)) (le_of_eq (by ring))
  have h2 : ((2:ℝ)^(lead n t - 2*n))^8 ≤ (N:ℝ)^8 := by
    have h3 : ((2:ℝ)^(lead n t - 2*n))^8 = (2:ℝ)^(8*lead n t) * ((2:ℝ)^((16*n : ℕ):ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    rw [h3, mul_inv_le_iff₀ (by positivity), mul_comm ((N:ℝ)^8)]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hle).trans h'
  exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (by norm_num)).1 h2

/-- Theorem 1.1 with error `O(n t ω_t)`, given the catalogue of Theorem 10.1. -/
theorem rational_count {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) (hN : Catalogues) :
    ∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t*omega t) := by
  obtain ⟨K, K0, hK⟩ := upper_count hc hN
  refine ⟨K+4, fun n t hollow ex ht htn => ?_⟩
  have up := hK n t hollow ex ht htn
  have lo := lower_count n t hollow ex ht htn
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have N0 : (0:ℝ) < (family n t hollow ex).card := lt_of_lt_of_le (by positivity) lo
  have u := (Real.logb_le_iff_le_rpow one_lt_two N0).2 up
  have l := (Real.le_logb_iff_rpow_le one_lt_two N0).2 lo
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  have nV : (n:ℝ) ≤ 2*((n:ℝ)*t*omega t) := by
    have h1 := inv_le_omega (by linarith : (0:ℝ) ≤ t)
    have h2 := scaleT_le (by omega : 1 ≤ t)
    have h3 := one_le_scaleT (by linarith : (0:ℝ) ≤ t)
    have h4 : 1 ≤ omega t * scaleT t := by rwa [div_le_iff₀ (by linarith)] at h1
    have h5 : 1 ≤ 2*(t*omega t) := by nlinarith
    calc (n:ℝ) = n*1 := by ring
      _ ≤ n*(2*(t*omega t)) := by gcongr
      _ = _ := by ring
  have V0 : 0 ≤ (n:ℝ)*t*omega t := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end FiniteMath.SymmCount
