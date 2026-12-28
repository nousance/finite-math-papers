module

public import Review.CliqueCountProof.CliqueUpperWindow
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Real Filter Finset
open scoped Classical Topology

/-!
# The asymptotic upper bound for the range of clique counts

All logarithms are binary. Write L = log n, U = log L. Taking
s = ceil(U + 2 log U + 8) in the finite theorem forces the logarithmic
deficit to be at least (L − 13s)² / (2(s+4)) − 2 for large n.
-/
noncomputable section
namespace CliqueCounts

def logSize (n : ℕ) : ℝ := logb 2 n
def logLog (n : ℕ) : ℝ := logb 2 (logSize n)

lemma logSize_top : Tendsto logSize atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop

lemma logLog_top : Tendsto logLog atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp logSize_top

lemma log_ratio : Tendsto (fun x : ℝ => logb 2 x / x) atTop (𝓝 0) := by
  simpa using (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero)

lemma second_ratio : Tendsto (fun n => logLog n / logSize n) atTop (𝓝 0) :=
  log_ratio.comp logSize_top

lemma third_ratio : Tendsto (fun n => logb 2 (logLog n) / logLog n) atTop (𝓝 0) :=
  log_ratio.comp logLog_top

lemma spectrum_pos (n : ℕ) : 0 < #(spectrum n) :=
  card_pos.mpr ⟨_,mem_spectrum.mpr ⟨⊥,rfl⟩⟩

lemma log_card {n D : ℕ} (hd : D ≤ n) (h : #(spectrum n) ≤ 2^(n-D+1)) :
    (D:ℝ) - 1 ≤ (n:ℝ) - logb 2 #(spectrum n) := by
  have ht := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < #(spectrum n) by exact_mod_cast spectrum_pos n)
    (show (#(spectrum n):ℝ) ≤ (2:ℝ)^(n-D+1) by exact_mod_cast h)
  rw [logb_pow,logb_self_eq_one (by norm_num),Nat.cast_add,Nat.cast_sub hd,Nat.cast_one] at ht
  linarith

theorem explicit_upper {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (fit : 13*(s:ℝ) ≤ logSize n) (gap : 16*(s:ℝ)^2*logSize n < 2^s) :
    (logSize n - 13*s)^2 / (2*(s+4:ℝ)) - 2 ≤ (n:ℝ) - logb 2 #(spectrum n) := by
  let L := logSize n
  let t := ⌊L / s⌋₊ - 11
  let a := (L - 13*s)^2 / (2*(s+4:ℝ))
  let D := ⌊a⌋₊
  have hsr : (1:ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0:ℝ) < s := by linarith
  have lp : 0 < L := by dsimp [L]; linarith
  have hL : L < 2^s := by
    have hw : (1:ℝ) ≤ 16*(s:ℝ)^2 := by nlinarith
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hw lp.le) gap
  have hn' : n < 2^(2^s) := by
    have hcast : logb 2 (n:ℝ) < ((2^s:ℕ):ℝ) := by push_cast; exact hL
    rw [logb_lt_iff_lt_rpow (by norm_num) (by positivity),rpow_natCast] at hcast
    exact_mod_cast hcast
  have ht : 11 + t = ⌊L/s⌋₊ := by
    apply Nat.add_sub_of_le
    apply Nat.le_floor
    rw [le_div_iff₀ sp]
    unfold L
    norm_num
    linarith
  have ts : (11 + (t:ℝ))*s ≤ L := by
    have hb := (le_div_iff₀ sp).mp (Nat.floor_le (div_nonneg lp.le sp.le))
    rw [← ht] at hb
    push_cast at hb
    exact hb
  have tl : L < ((11 + (t:ℝ)) + 1)*s := by
    have hb := (div_lt_iff₀ sp).mp (Nat.lt_floor_add_one (L / s))
    rw [← ht] at hb
    push_cast at hb
    exact hb
  have hnfit : 2^((11+t)*s) ≤ n := by
    have hb : (((11+t)*s:ℕ):ℝ) ≤ logb 2 (n:ℝ) := by push_cast; exact ts
    rw [le_logb_iff_rpow_le (by norm_num) (by positivity),rpow_natCast] at hb
    exact_mod_cast hb
  have htGap : 16*s^3*t < 2^s := by
    have hts : (s:ℝ)*t ≤ L := by nlinarith
    have hlt : 16*(s:ℝ)^3*t < 2^s := calc
      _ = 16*(s:ℝ)^2*(s*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hts (by positivity)
      _ < _ := gap
    exact_mod_cast hlt
  have dd : (D:ℝ) ≤ a := Nat.floor_le (by unfold a; positivity)
  have hd : 2*((s:ℝ)+4)*D ≤ (L-13*s)^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp dd
  have hD : D ≤ (2^s)^2 := by
    have hle : (D:ℝ) ≤ ((2:ℝ)^s)^2 := calc
      _ ≤ 2*((s:ℝ)+4)*D := by nlinarith [show (0:ℝ) ≤ (s:ℝ)*D by positivity]
      _ ≤ _ := hd
      _ ≤ _ := by
        apply pow_le_pow_left₀ (sub_nonneg.mpr fit)
        linarith
    exact_mod_cast hle
  have hwork : 2*(s+4)*D + s^2*t < s^2*t^2 := by
    change 13*(s:ℝ) ≤ L at fit
    have hsq : (L-13*s)^2 < ((s:ℝ)*t-s)^2 := by
      apply pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    have hpos : 0 < (s:ℝ)^2*((t:ℝ)-1) :=
      mul_pos (sq_pos_of_pos sp) (by
        apply sub_pos.mpr
        apply (lt_of_mul_lt_mul_left _ sp.le)
        nlinarith)
    have res : 2*((s:ℝ)+4)*D + (s:ℝ)^2*t < (s:ℝ)^2*(t:ℝ)^2 := by
      linarith
    exact_mod_cast res
  have hdN : D ≤ n := by
    apply hD.trans
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right (by decide) ?_).trans hnfit
    rw [mul_comm s]
    exact Nat.mul_le_mul_right _ (by omega)
  have lb := log_card hdN (upper_window hs hn' hD hnfit htGap hwork)
  have lt : a < (D:ℝ) + 1 := Nat.lt_floor_add_one a
  change a - 2 ≤ _
  linarith

def spacing (n : ℕ) : ℕ := ⌈logLog n + logb 2 (logLog n) * 2 + 8⌉₊

lemma spacing_ratio : Tendsto (fun n => (spacing n:ℝ) / logLog n) atTop (𝓝 1) := by
  have aux (c : ℝ) :
      Tendsto (fun n => (logLog n + logb 2 (logLog n) * 2 + c) / logLog n) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).add (third_ratio.mul_const 2)).add
      (logLog_top.const_div_atTop c)
    simp only [zero_mul, add_zero] at h
    apply h.congr'
    filter_upwards [logLog_top.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux 8) (aux 9)
  · filter_upwards [logLog_top.eventually (eventually_gt_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hn.le
  · filter_upwards [logLog_top.eventually (eventually_ge_atTop 1)] with n hn
    have hz := logb_nonneg (by norm_num : (1:ℝ) < 2) hn
    have hh := Nat.ceil_lt_add_one
      (show 0 ≤ logLog n + logb 2 (logLog n)*2 + 8 by linarith)
    apply div_le_div_of_nonneg_right _ (by linarith)
    unfold spacing
    linarith

lemma spacing_small : Tendsto (fun n => (spacing n:ℝ) / logSize n) atTop (𝓝 0) := by
  have h := spacing_ratio.mul second_ratio
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [logLog_top.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

private lemma spacing_works :
    ∀ᶠ n in atTop, 0 < spacing n ∧ 13*(spacing n:ℝ) ≤ logSize n ∧
      16*(spacing n:ℝ)^2*logSize n < 2^spacing n := by
  filter_upwards [logLog_top.eventually (eventually_ge_atTop 1),
    logSize_top.eventually (eventually_gt_atTop 0),
    spacing_ratio.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    spacing_small.eventually_lt_const (show (0:ℝ) < 1/13 by norm_num)] with n hu hl h hi
  have hpos : 0 < logLog n := by linarith
  have hceil : logLog n + logb 2 (logLog n)*2 + 8 ≤ (spacing n:ℝ) := Nat.le_ceil _
  have sp : (0:ℝ) < spacing n := by
    have := logb_nonneg (by norm_num : (1:ℝ) < 2) hu
    linarith
  have sh := (div_lt_iff₀ hpos).mp h
  refine ⟨by exact_mod_cast sp, by linarith [(div_lt_iff₀ hl).mp hi], ?_⟩
  have hpow : logSize n * (logLog n)^2 * 256 ≤ 2^spacing n := by
    have key := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hceil
    rw [rpow_natCast, rpow_add (by norm_num), rpow_add (by norm_num),
      show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, rpow_natCast,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num] at key
    norm_num at key
    have hl' : (2:ℝ)^logLog n = logSize n := rpow_logb (by norm_num) (by norm_num) hl
    have hu' : (2:ℝ)^logb 2 (logLog n) = logLog n := rpow_logb (by norm_num) (by norm_num) hpos
    rw [show logb 2 (logLog n)*2 = logb 2 (logLog n)*((2:ℕ):ℝ) by norm_num,
      rpow_mul_natCast (by norm_num),hl',hu'] at key
    exact key
  apply lt_of_lt_of_le _ hpow
  have sq : (spacing n:ℝ)^2 ≤ (2*logLog n)^2 := by gcongr
  have hh := mul_le_mul_of_nonneg_right sq hl.le
  linarith [show 0 < (logLog n)^2*logSize n by positivity]

def normalizedDeficit (n : ℕ) (x : ℝ) := (n-x)*logLog n/(logSize n)^2

private lemma upper_limit :
    Tendsto (fun n => ((logSize n - 13*(spacing n:ℝ))^2 / (2*(spacing n+4:ℝ)) - 2)
      * logLog n / (logSize n)^2) atTop (𝓝 (1/2)) := by
  have ha := ((tendsto_const_nhds (x := (1:ℝ))).sub (spacing_small.const_mul 13)).pow 2
  have hb := (spacing_ratio.add (logLog_top.const_div_atTop 4)).inv₀ (by norm_num)
  have hd := (logSize_top.const_div_atTop 2).mul second_ratio
  have h := ((ha.mul hb).div_const 2).sub hd
  norm_num at h
  apply h.congr'
  filter_upwards [logLog_top.eventually (eventually_gt_atTop 0),
    logSize_top.eventually (eventually_gt_atTop 0)] with n hu hl
  have hs : 0 < (spacing n:ℝ) + 4 := by positivity
  rw [← add_div, inv_div]
  field_simp

/-- The liminf half of the proposed deficit asymptotic, for the actual
spectrum of all finite simple graphs. -/
theorem deficit_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 1/2-ε ≤ normalizedDeficit n (logb 2 #(spectrum n)) := by
  filter_upwards [spacing_works, eventually_gt_atTop 0,
    logLog_top.eventually (eventually_ge_atTop 0),
    upper_limit.eventually_const_lt (sub_lt_self _ he)] with n hs hn hu ht
  exact ht.le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (explicit_upper hn hs.1 hs.2.1 hs.2.2) hu) (sq_nonneg _))

end CliqueCounts
