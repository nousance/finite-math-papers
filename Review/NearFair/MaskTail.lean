module

public import Review.Tikhomirov.Averaging.Sequential
public import Review.Tikhomirov.Compressible.Estimate
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The thinning-mask tail in the near-fair lattice count

These are estimates for the actual product Bernoulli law. In the thinning
argument the mask parameter is `u = 2*p`; a false coordinate is frozen.
The exponential bound is uniform on the indicated parameter window.
-/

namespace NearFair

open Finset Tikhomirov

noncomputable section

open Classical in
def frozenCount {n : ℕ} (mask : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => mask i = false).card

/-- The union bound over subsets of `r` frozen coordinates. -/
theorem prob_frozen_ge_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n r : ℕ) :
    prob (bernVec u (Fin n)) (fun mask => r ≤ frozenCount mask) ≤
      (n.choose r : ℝ) * (1 - u) ^ r := by
  have h := Averaging.prob_card_ge_le (α := fun _ : Fin n => Bool)
    (μ := fun _ : Fin n => bern u) (fun _ => isLaw_bern hu0 hu1)
    (fun i mask => mask i = false) (sub_nonneg.mpr hu1) Finset.univ
    (fun i _ mask mask' hh => by rw [hh i le_rfl])
    (fun i _ mask => by simp [ind, bern]) r
  convert h using 1 <;> simp only [bernVec, frozenCount, Finset.card_univ, Fintype.card_fin]
  congr
  funext mask
  congr

/-- Choosing `1-u ≤ ε * exp(-1-γ/ε)` gives decay `exp(-γ*n)` beyond
`ε*n` frozen coordinates. The integer cutoff may be any `r ≥ ε*n`. -/
theorem prob_frozen_ge_le_exp {u ε γ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hε : 0 < ε) (hγ : 0 ≤ γ)
    (hu : 1 - u ≤ ε * Real.exp (-1 - γ / ε))
    (n r : ℕ) (hr : ε * (n : ℝ) ≤ r) :
    prob (bernVec u (Fin n)) (fun mask => r ≤ frozenCount mask) ≤
      Real.exp (-γ * n) := by
  have hq0 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hq : (1 - u) / ε ≤ Real.exp (-1 - γ / ε) :=
    (div_le_iff₀ hε).mpr (by simpa only [mul_comm] using hu)
  have hb : -1 - γ / ε ≤ 0 := by
    have := div_nonneg hγ hε.le
    linarith
  have heq : ε * (n : ℝ) * (-1 - γ / ε) + ε * n = -γ * n := by
    field_simp
    ring
  calc
    prob (bernVec u (Fin n)) (fun mask => r ≤ frozenCount mask)
        ≤ (n.choose r : ℝ) * (1 - u) ^ r := prob_frozen_ge_le hu0 hu1 n r
    _ ≤ ((1 / ε) ^ r * Real.exp (ε * n)) * (1 - u) ^ r :=
      mul_le_mul_of_nonneg_right
        (Tikhomirov.Compressible.choose_le_inv_pow_mul_exp hε) (pow_nonneg hq0 r)
    _ = ((1 - u) / ε) ^ r * Real.exp (ε * n) := by
      simp only [div_pow, one_pow]
      ring
    _ ≤ Real.exp (-1 - γ / ε) ^ r * Real.exp (ε * n) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hq0 hε.le) hq r) (Real.exp_pos _).le
    _ = Real.exp ((r : ℝ) * (-1 - γ / ε) + ε * n) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
    _ ≤ Real.exp (-γ * n) := Real.exp_le_exp.mpr (by
      calc (r : ℝ) * (-1 - γ / ε) + ε * n
          ≤ ε * n * (-1 - γ / ε) + ε * n :=
            by linarith [mul_le_mul_of_nonpos_right hr hb]
        _ = -γ * n := heq)

/-- The choice of window for decay `4⁻ⁿ`, in exponential notation. -/
def thinningWindow (ε : ℝ) : ℝ :=
  ε / 2 * Real.exp (-1 - (2 * Real.log 2) / ε)

theorem thinningWindow_pos {ε : ℝ} (hε : 0 < ε) : 0 < thinningWindow ε := by
  unfold thinningWindow
  positivity

/-- Every bias in the thinning window has a mask tail at most `4⁻ⁿ`. -/
theorem prob_thinning_frozen_ge_le_four_inv {p ε : ℝ} (hε : 0 < ε)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hp : 1 / 2 - thinningWindow ε ≤ p)
    (n r : ℕ) (hr : ε * (n : ℝ) ≤ r) :
    prob (bernVec (2 * p) (Fin n)) (fun mask => r ≤ frozenCount mask) ≤
      (1 / 4 : ℝ) ^ n := by
  have hγ : 0 ≤ 2 * Real.log 2 := by positivity
  have hu : 1 - 2 * p ≤ ε * Real.exp (-1 - (2 * Real.log 2) / ε) := by
    unfold thinningWindow at hp
    linarith
  have h := prob_frozen_ge_le_exp (by linarith : 0 ≤ 2 * p)
    (by linarith : 2 * p ≤ 1) hε hγ hu n r hr
  have hexp : Real.exp (-(2 * Real.log 2)) = (1 / 4 : ℝ) := by
    rw [Real.exp_neg, show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hnexp : Real.exp (-(2 * Real.log 2) * (n : ℝ)) = (1 / 4 : ℝ) ^ n := by
    rw [mul_comm, Real.exp_natCast_mul, hexp]
  rwa [hnexp] at h

/-- The exact strict cutoff used in the good-mask argument, including
the case that `ε*n` is an integer. -/
theorem prob_thinning_frozen_gt_le_four_inv {p ε : ℝ} (hε : 0 < ε)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hp : 1 / 2 - thinningWindow ε ≤ p) (n : ℕ) :
    prob (bernVec (2 * p) (Fin n))
      (fun mask => ε * (n : ℝ) < (frozenCount mask : ℝ)) ≤ (1 / 4 : ℝ) ^ n := by
  have hn0 : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
  have hcut : ε * (n : ℝ) ≤ (⌊ε * n⌋₊ + 1 : ℕ) := by
    have h := Nat.lt_floor_add_one (ε * (n : ℝ))
    exact_mod_cast h.le
  refine (prob_mono (isLaw_bernVec (by linarith : 0 ≤ 2 * p)
    (by linarith : 2 * p ≤ 1) (Fin n)).nonneg ?_).trans
    (prob_thinning_frozen_ge_le_four_inv hε hp0 hp1 hp n (⌊ε * n⌋₊ + 1) hcut)
  intro mask hmask
  have h := (Nat.floor_lt hn0).mpr hmask
  omega

/-- The mask error is negligible on every lattice scale `0 < N ≤ 2^n`.
The dimension cutoff depends on `L` only. -/
theorem eventually_mask_tail_le_div {L : ℝ} (hL : 0 < L) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℝ, 0 < N → N ≤ (2 : ℝ) ^ n →
      (1 / 4 : ℝ) ^ n ≤ L / N := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hL))
  refine ⟨n₀, fun n hn N hN hNn => ?_⟩
  apply (le_div_iff₀ hN).mpr
  calc (1 / 4 : ℝ) ^ n * N ≤ (1 / 4 : ℝ) ^ n * 2 ^ n := by gcongr
    _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    _ ≤ L := (hn₀ n hn).le

end

end NearFair
