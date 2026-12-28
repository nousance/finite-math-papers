module

public import Review.LostBothProof.Double
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Choice of the degrees
-/

noncomputable section
open Finset
open scoped Classical Topology Nat
namespace FiniteMath.LostBoth

variable {r : ℕ}

theorem root_pow (hr : 1 ≤ r) {A : ℝ} (hA : 0 ≤ A) : (A^(1/(r:ℝ)))^r = A := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hA (by omega)

/-- The root is large for large h. -/
theorem root_large (hr : 1 ≤ r) {a : ℝ} (ha : 1 ≤ a) (B : ℝ) :
    ∃ H : ℕ, ∀ h ≥ H, B ≤ (a * h)^(1/(r:ℝ)) := by
  obtain ⟨H, hH⟩ := exists_nat_ge ((max B 0)^r)
  refine ⟨H, fun h hh => ?_⟩
  have h0 : (0:ℝ) ≤ a * h := by positivity
  refine (le_max_left B 0).trans (le_of_pow_le_pow_left₀ (n := r) (by omega) (by positivity) ?_)
  rw [root_pow hr h0]
  have h1 : (H:ℝ) ≤ h := by exact_mod_cast hh
  nlinarith [show (0:ℝ) ≤ h by positivity]

theorem pow_scale (hr : 1 ≤ r) {k c : ℝ} (hk : 0 < k) {h s : ℝ} (hs : s^r = c * k * h) :
    (s/k)^r * k^(r-1) = c * h := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [div_pow, hs, Nat.add_sub_cancel, pow_succ]; field_simp

/-- Even degree with at least h orbits. -/
theorem choose_even (hr : 1 ≤ r) {k h : ℕ} (hk : 0 < k) {s : ℝ} (s0 : 0 ≤ s)
    (hs : s^r = ((r+1)! : ℝ) * k * h) : ∃ n, 2 ≤ n ∧ Even n ∧
      h ≤ k^(r-1) * Fintype.card (Stair r n) ∧
      ((k * n + r * (k-1) : ℕ) : ℝ) ≤ s + k * (loss r + 4) + r * k := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  let m := ⌈s/k⌉₊ + loss r
  let n := 2 * (m/2) + 2
  have n1 : m ≤ n := by omega
  have n2 : n ≤ m + 2 := by omega
  refine ⟨n, by omega, ⟨m/2+1, by omega⟩, ?_, ?_⟩
  · have h1 : (s/k)^r ≤ ((n - loss r : ℕ) : ℝ)^r := by
      refine pow_le_pow_left₀ (by positivity) ((Nat.le_ceil _).trans ?_) r
      exact_mod_cast (by omega : ⌈s/k⌉₊ ≤ n - loss r)
    have h2 : ((n - loss r : ℕ) : ℝ)^r ≤ ((r+1)! : ℝ) * Fintype.card (Stair r n) := by
      exact_mod_cast stair_ge hr n
    have h3 := pow_scale hr k0 hs
    have h4 : ((r+1)! : ℝ) * h ≤ ((r+1)! : ℝ) * (k^(r-1) * Fintype.card (Stair r n)) := by
      rw [← h3]
      calc _ ≤ ((r+1)! : ℝ) * Fintype.card (Stair r n) * k^(r-1) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
        _ = _ := by ring
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    exact_mod_cast h5
  · have h1 : (⌈s/k⌉₊ : ℝ) ≤ s/k + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n:ℝ) ≤ s/k + 1 + loss r + 2 := by
      have : (n:ℝ) ≤ (⌈s/k⌉₊ : ℝ) + loss r + 2 := by exact_mod_cast n2
      linarith
    have h3 : (k:ℝ) * n ≤ s + k * (loss r + 3) := by
      calc _ ≤ (k:ℝ) * (s/k + 1 + loss r + 2) := mul_le_mul_of_nonneg_left h2 k0.le
        _ = _ := by field_simp; ring
    have h4 : (((k-1 : ℕ)) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    push_cast
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) r)
    linarith

/-- Degree with at most h orbits of the second kind. -/
theorem choose_high (hr : 1 ≤ r) {k h : ℕ} (hk : 0 < k) {s : ℝ} (s0 : 0 ≤ s)
    (hs : s^r = (r ! : ℝ) * k * h) (big : (k:ℝ) * r ≤ s) : ∃ M : ℕ,
      k^(r-1) * (M+r).choose r ≤ h ∧ s - k * r ≤ ((k * (M+1) : ℕ) : ℝ) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have b : r ≤ ⌊s/k⌋₊ := Nat.le_floor (by rw [le_div_iff₀ k0]; linarith)
  refine ⟨⌊s/k⌋₊ - r, ?_, ?_⟩
  · have h1 : (r ! : ℝ) * ((⌊s/k⌋₊ - r + r).choose r) ≤ (s/k)^r := by
      have := choose_le r (⌊s/k⌋₊ - r)
      have h2 : (r ! : ℝ) * ((⌊s/k⌋₊ - r + r).choose r) ≤ ((⌊s/k⌋₊ - r + r : ℕ) : ℝ)^r := by exact_mod_cast this
      refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ r)
      rw [Nat.sub_add_cancel b]; exact Nat.floor_le (by positivity)
    have h3 := pow_scale hr k0 hs
    have h4 : (r ! : ℝ) * (k^(r-1) * ((⌊s/k⌋₊ - r + r).choose r)) ≤ (r ! : ℝ) * h := by
      rw [← h3]
      calc _ = (r ! : ℝ) * ((⌊s/k⌋₊ - r + r).choose r) * k^(r-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_left h4 (by positivity)
  · have h1 := (Nat.lt_floor_add_one (s/k)).le
    rw [div_le_iff₀ k0] at h1
    push_cast [Nat.cast_sub b]
    linarith

/-- Degree with at least h orbits of the third kind. -/
theorem choose_sure (hr : 1 ≤ r) {k h : ℕ} (hk : 0 < k) (hh : 0 < h) {s : ℝ} (s0 : 0 ≤ s)
    (hs : s^r = (r ! : ℝ) * k * h) : ∃ d : ℕ, 1 ≤ d ∧
      h ≤ k^(r-1) * (d-1+r).choose r ∧ ((k * (d + r) : ℕ) : ℝ) ≤ s + k * (r+1) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have s1 : 0 < s := by
    refine lt_of_le_of_ne s0 fun e => ?_
    rw [← e, zero_pow (by omega)] at hs
    have : (0:ℝ) < (r ! : ℝ) * k * h := by positivity
    linarith
  have d1 : 1 ≤ ⌈s/k⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  refine ⟨⌈s/k⌉₊, d1, ?_, ?_⟩
  · have h1 : (s/k)^r ≤ (r ! : ℝ) * ((⌈s/k⌉₊ - 1 + r).choose r) := by
      have := choose_ge r (⌈s/k⌉₊ - 1)
      rw [Nat.sub_add_cancel d1] at this
      have h2 : (⌈s/k⌉₊ : ℝ)^r ≤ (r ! : ℝ) * ((⌈s/k⌉₊ - 1 + r).choose r) := by exact_mod_cast this
      exact (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) r).trans h2
    have h3 := pow_scale hr k0 hs
    have h4 : (r ! : ℝ) * h ≤ (r ! : ℝ) * (k^(r-1) * ((⌈s/k⌉₊ - 1 + r).choose r)) := by
      rw [← h3]
      calc _ ≤ (r ! : ℝ) * ((⌈s/k⌉₊ - 1 + r).choose r) * k^(r-1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_left h4 (by positivity)
  · have h1 := (Nat.ceil_lt_add_one (a := s/k) (by positivity)).le
    have h2 := mul_le_mul_of_nonneg_left h1 k0.le
    rw [mul_add, mul_div_cancel₀ _ k0.ne'] at h2
    push_cast
    linarith

/-- For large n a small multiple of n makes up for the lower order terms. -/
theorem slack (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, ∀ c : ℕ, δ * n ≤ c →
    (n+r).choose r < (c+r).choose r + (r+1) * Fintype.card (Stair r n) := by
  have l1 : Filter.Tendsto (fun n : ℕ => (1 + (r:ℝ)/n)^r - (1 - (loss r : ℝ)/n)^r) Filter.atTop (𝓝 0) := by
    have a := ((tendsto_const_div_atTop_nhds_zero_nat (r:ℝ)).const_add 1).pow r
    have b := ((tendsto_const_div_atTop_nhds_zero_nat (loss r : ℝ)).const_sub 1).pow r
    simpa using a.sub b
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (l1.eventually (gt_mem_nhds (pow_pos hδ r)))
  refine ⟨max N (max 1 (loss r)), fun n hn c hc => ?_⟩
  have n1 : 1 ≤ n := by omega
  have nl : loss r ≤ n := by omega
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  have key := mul_lt_mul_of_pos_right (hN n (by omega)) (pow_pos n0 r)
  rw [sub_mul, ← mul_pow, ← mul_pow, ← mul_pow, add_mul, sub_mul, div_mul_cancel₀ _ n0.ne',
    div_mul_cancel₀ _ n0.ne', one_mul] at key
  have h1 : (r ! : ℝ) * (n+r).choose r ≤ ((n:ℝ)+r)^r := by exact_mod_cast choose_le r n
  have h2 : ((c:ℝ)+1)^r ≤ (r ! : ℝ) * (c+r).choose r := by exact_mod_cast choose_ge r c
  have h3 : ((n:ℝ) - loss r)^r ≤ ((r+1)! : ℝ) * Fintype.card (Stair r n) := by
    have := stair_ge hr n
    rw [← Nat.cast_sub nl]
    exact_mod_cast this
  have h4 : (δ * n)^r ≤ ((c:ℝ)+1)^r := pow_le_pow_left₀ (by positivity) (by linarith) r
  have h5 : (r ! : ℝ) * (n+r).choose r < (r ! : ℝ) * ((c+r).choose r + (r+1) * Fintype.card (Stair r n)) := by
    rw [Nat.factorial_succ] at h3
    push_cast at h3
    calc _ < _ := lt_of_le_of_lt h1 (by linarith [key] : ((n:ℝ)+r)^r < (δ*n)^r + ((n:ℝ) - loss r)^r)
      _ ≤ _ := by linarith
  exact_mod_cast lt_of_mul_lt_mul_left h5 (by positivity)

/-- Degree for the lower bound. -/
theorem choose_low (hr : 1 ≤ r) {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ B : ℝ, ∀ (h : ℕ) (s : ℝ), B ≤ s → s^r = ((r+1)! : ℝ) * k * h → ∃ n c : ℕ,
      (n+c+r).choose r < (c+r).choose r + (r+1) * Fintype.card (Stair r (n+c)) ∧
      k^(r-1) * Fintype.card (Stair r (n+c)) ≤ h ∧ (1-δ) * s - k * (r+2) ≤ ((k * n : ℕ) : ℝ) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨N, hN⟩ := slack hr hδ
  refine ⟨k * (N + r), fun h s big hs => ?_⟩
  have s0 : 0 ≤ s := le_trans (by positivity) big
  have b : N + r ≤ ⌊s/k⌋₊ := Nat.le_floor (by rw [le_div_iff₀ k0]; push_cast; linarith)
  let m := ⌊s/k⌋₊ - r
  let c := ⌈δ * m⌉₊
  have cm : c ≤ m := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have em : m - c + c = m := Nat.sub_add_cancel cm
  refine ⟨m - c, c, by rw [em]; exact hN m (by omega) c (Nat.le_ceil _), ?_, ?_⟩
  · rw [em]
    have h1 : ((r+1)! : ℝ) * Fintype.card (Stair r m) ≤ (s/k)^r := by
      have h2 : ((r+1)! : ℝ) * Fintype.card (Stair r m) ≤ ((m + r : ℕ) : ℝ)^r := by
        exact_mod_cast stair_le (r := r) m
      refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ r)
      rw [show m + r = ⌊s/k⌋₊ by omega]; exact Nat.floor_le (by positivity)
    have h3 := pow_scale hr k0 hs
    have h4 : ((r+1)! : ℝ) * (k^(r-1) * Fintype.card (Stair r m)) ≤ ((r+1)! : ℝ) * h := by
      rw [← h3]
      calc _ = ((r+1)! : ℝ) * Fintype.card (Stair r m) * k^(r-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_left h4 (by positivity)
  · have h1 := (Nat.lt_floor_add_one (s/k)).le
    rw [div_le_iff₀ k0] at h1
    have h2 : (⌊s/k⌋₊ : ℝ) = m + r := by exact_mod_cast (by omega : ⌊s/k⌋₊ = m + r)
    have h3 : (c:ℝ) ≤ δ * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h4 : (((m - c : ℕ)) : ℝ) = m - c := Nat.cast_sub cm
    push_cast
    rw [h4]
    rw [h2] at h1
    have h5 : (k:ℝ) * ((1-δ) * m - 1) ≤ k * (m - c) := mul_le_mul_of_nonneg_left (by linarith) k0.le
    have h6 : (1-δ) * s ≤ (1-δ) * ((m + r + 1) * k) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h7 : 0 ≤ δ * (k * (r+1)) := by positivity
    nlinarith

end FiniteMath.LostBoth
