module

public import Review.CliqueCountProof.CliqueQuadratic

@[expose] public section
/-!
# The moving resolution at binary-logarithmic scale
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

open Real

private lemma real_gap {s K T D : ℕ} {L : ℝ}
    (hs : 16 ≤ s) (hk : 16*s ≤ K) (lo : 12*K ≤ L)
    (ht : L < 8*(K:ℝ)+T+1)
    (hd : (D:ℝ) ≤ (L-12*K)^2/(2*((s:ℝ)+8))) :
    2*(s+8)*D + (16*s)^2 < T^2 := by
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*((s:ℝ)+8))).mp hd
  have hh : (16:ℝ)*s ≤ K := by exact_mod_cast hk
  have hp : (16:ℝ) ≤ s := by exact_mod_cast hs
  have z : L-12*K+16*s < (T:ℝ) := by linarith
  have g := pow_lt_pow_left₀ z (by linarith) (show 2 ≠ 0 by decide)
  have l : 2*((s:ℝ)+8)*D+(16*s)^2 < (T:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (Nat.cast_nonneg (α := ℝ) s)]
  exact_mod_cast l

private lemma size {s K D : ℕ} {L : ℝ} (hs : 16*s ≤ K)
    (lo : 12*K ≤ L) (hi : L ≤ s*(K:ℝ))
    (hd : (D:ℝ) ≤ (L-12*K)^2/(2*((s:ℝ)+8))) : D ≤ K^4 := by
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*((s:ℝ)+8))).mp hd
  have hh : (s:ℝ) ≤ K := by exact_mod_cast (show s ≤ K by omega)
  have hL : L - 12*K ≤ (K:ℝ)^2 := by nlinarith
  have l : (D:ℝ) ≤ (K:ℝ)^4 := by
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr lo) hL 2, Nat.cast_nonneg (α := ℝ) D]
  exact_mod_cast l

theorem explicit {n s : ℕ} (hn : 0 < n) (hs : 16 ≤ s)
    (lo : 12*(2:ℝ)^s ≤ logSize n) (hi : logSize n ≤ s*(2:ℝ)^s) :
    (logSize n - 12*(2:ℝ)^s)^2/(2*((s:ℝ)+8)) - 2 ≤ (n:ℝ)-logb 2 #(spectrum n) := by
  let K : ℕ := 2^s
  let L := logSize n
  let T := ⌊L⌋₊ - 8*K
  let a := (L-12*(K:ℝ))^2/(2*((s:ℝ)+8))
  let D := ⌊a⌋₊
  have hK : 16*s ≤ K := scale_size hs
  have e : (K:ℝ) = (2:ℝ)^s := by unfold K; push_cast; rfl
  have hLo : 12*(K:ℝ) ≤ L := by rwa [e]
  have hHi : L ≤ s*(K:ℝ) := by rwa [e]
  have hp : 0 ≤ L := le_trans (by positivity) hLo
  have hd : (D:ℝ) ≤ a := Nat.floor_le (by dsimp [a]; positivity)
  have ht : 8*K+T = ⌊L⌋₊ :=
    Nat.add_sub_of_le (Nat.le_floor (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]))
  have tl : 8*K+T ≤ s*K := by rw [ht]; exact Nat.floor_le_of_le (by push_cast; exact hHi)
  have ts : T ≤ (s+8)*K := by rw [add_mul]; omega
  have t' := Nat.lt_floor_add_one L
  rw [←ht] at t'
  push_cast at t'
  have gap := real_gap hs hK hLo t' hd
  have dd := size hK hLo hHi hd
  have low : 2^(8*K+T) ≤ n := by
    have he : (↑(8*K+T:ℕ):ℝ) ≤ logb 2 n := ht ▸ Nat.floor_le hp
    rw [le_logb_iff_rpow_le (by norm_num) (by positivity),rpow_natCast] at he
    exact_mod_cast he
  have high : n+1 ≤ 2^(2*K^2) := by
    have hk' : 0 < K := by unfold K; positivity
    have le : s*K < 2*K^2 := by nlinarith
    have hh : logb 2 (n:ℝ) < (↑(2*K^2:ℕ):ℝ) := hHi.trans_lt (by exact_mod_cast le)
    rw [logb_lt_iff_lt_rpow (by norm_num) (by positivity),rpow_natCast] at hh
    exact_mod_cast hh
  have result := upper hs high dd ts low gap
  have le : D ≤ n := by
    apply le_trans ((Nat.le_succ D).trans (initial_size hs dd))
    exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans low
  have h := log_card le result
  rw [← e]
  change a - 2 ≤ _
  have hfloor : a < (D:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

end CliqueCounts.Window
