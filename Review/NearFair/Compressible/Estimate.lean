module

public import Review.NearFair.Compressible.Spectral
public import Review.Tikhomirov.Compressible.Estimate
public import Review.Tikhomirov.TheoremA.Params

@[expose] public section

/-!
# Explicit sparsity and the remaining exponential bookkeeping

The net's entropy cost is at most `exp(n/10000)` for the explicit positive
sparsity parameter below. The finite number of deleted rows enters only the
polynomial prefactor, and is absorbed uniformly after choosing that deficit.
-/

namespace NearFair.Compressible

open Finset Tikhomirov TailSmallBall

noncomputable section

def sparsityRoot (ν : ℝ) : ℝ := 1 / (10000 * (5 / ν + 3))

def sparsity (ν : ℝ) : ℝ := sparsityRoot ν ^ 2

theorem sparsityRoot_pos {ν : ℝ} (hν : 0 < ν) : 0 < sparsityRoot ν := by
  unfold sparsityRoot
  positivity

theorem sparsityRoot_le_one {ν : ℝ} (hν : 0 < ν) : sparsityRoot ν ≤ 1 := by
  unfold sparsityRoot
  have h5 : 0 < 5 / ν := by positivity
  apply (div_le_one (by positivity)).mpr
  linarith

theorem sparsity_pos {ν : ℝ} (hν : 0 < ν) : 0 < sparsity ν := by
  exact sq_pos_of_pos (sparsityRoot_pos hν)

theorem sparsity_le_one {ν : ℝ} (hν : 0 < ν) : sparsity ν ≤ 1 := by
  exact pow_le_one₀ (sparsityRoot_pos hν).le (sparsityRoot_le_one hν)

theorem sparse_net_cost_le {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (n : ℕ) :
    (n.choose ⌊τ ^ 2 * n⌋₊ : ℝ) * (5 / ν) ^ ⌊τ ^ 2 * n⌋₊ ≤
      Real.exp ((n : ℝ) * (τ * (5 / ν + 3))) := by
  have hδ : 0 < τ ^ 2 := by positivity
  have hk : ((⌊τ ^ 2 * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ τ ^ 2 * n := Nat.floor_le (by positivity)
  have hinv : 1 / τ ≤ Real.exp (1 / τ) := Tikhomirov.Compressible.self_le_exp _
  have hinv2 : 1 / τ ^ 2 ≤ Real.exp (2 / τ) := by
    calc 1 / τ ^ 2 = (1 / τ) ^ 2 := by rw [one_div_pow]
      _ ≤ Real.exp (1 / τ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      _ = Real.exp (2 / τ) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h1 : (n.choose ⌊τ ^ 2 * (n : ℝ)⌋₊ : ℝ) ≤
      Real.exp (2 / τ * (τ ^ 2 * n)) * Real.exp (τ ^ 2 * n) :=
    (Tikhomirov.Compressible.choose_le_inv_pow_mul_exp hδ).trans
      (mul_le_mul_of_nonneg_right
        (Tikhomirov.Compressible.pow_le_exp_mul (by positivity) hinv2 (by positivity) hk)
        (Real.exp_pos _).le)
  have h2 : (5 / ν) ^ ⌊τ ^ 2 * (n : ℝ)⌋₊ ≤ Real.exp ((5 / ν) * (τ ^ 2 * n)) :=
    Tikhomirov.Compressible.pow_le_exp_mul (by positivity)
      (Tikhomirov.Compressible.self_le_exp _) (by positivity) hk
  have h3 := mul_le_mul h1 h2 (by positivity)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine h3.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht : τ ^ 2 ≤ τ := by nlinarith
  have htdiv : 2 / τ * τ ^ 2 = 2 * τ := by field_simp
  have he : 2 / τ * (τ ^ 2 * n) + τ ^ 2 * n + (5 / ν) * (τ ^ 2 * n) =
      n * (2 * τ + τ ^ 2 + (5 / ν) * τ ^ 2) := by
    rw [← mul_assoc (2 / τ), htdiv]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have ht5 := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 5 / ν)
  nlinarith

theorem sparse_net_cost_exp {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    (n.choose ⌊sparsity ν * n⌋₊ : ℝ) * (5 / ν) ^ ⌊sparsity ν * n⌋₊ ≤
      Real.exp ((n : ℝ) / 10000) := by
  have h := sparse_net_cost_le hν (sparsityRoot_pos hν) (sparsityRoot_le_one hν) n
  have he : sparsityRoot ν * (5 / ν + 3) = (1 : ℝ) / 10000 := by
    unfold sparsityRoot
    have hpos : 0 < 5 / ν + 3 := by positivity
    field_simp
  rw [he] at h
  simpa only [sparsity, div_eq_mul_inv, one_mul] using h

theorem comp_mono_sparsity {δ δ' ν : ℝ} (hδ : δ ≤ δ') (n : ℕ) :
    Comp n δ ν ⊆ Comp n δ' ν := by
  rintro x ⟨hx, y, hy, hxy⟩
  exact ⟨hx, y, hy.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)), hxy⟩

theorem exp_small_le : Real.exp ((1 : ℝ) / 10000) ≤ (5001 : ℝ) / 5000 := by
  have h := Tikhomirov.Compressible.exp_quarter_le
    (by norm_num : (0 : ℝ) ≤ 1 / 2500) (by norm_num : (1 : ℝ) / 2500 ≤ 1)
  norm_num at h ⊢
  exact h

theorem net_polynomial_remainder {a b : ℝ} (ha : 0 < a)
    (hab : (5001 : ℝ) / 5000 * a < b) (hquarter : (1 : ℝ) / 4 < b)
    (d : ℕ) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → n ≤ m + d →
      (1 / 4 : ℝ) ^ m + (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) * a ^ m ≤ b ^ m := by
  let c : ℝ := max (1 / 4) ((5001 : ℝ) / 5000 * a)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hcb : c < b := max_lt hquarter hab
  let B : ℝ := 1 + (4 * (d : ℝ) + 7) * Real.exp ((d : ℝ) / 10000)
  obtain ⟨m₀, hm₀⟩ := Tikhomirov.TheoremA.exists_poly_mul_pow_le hc hcb B
  refine ⟨m₀, fun m n hm hn => ?_⟩
  have hn' : (n : ℝ) ≤ m + d := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpoly : 4 * (n : ℝ) + 3 ≤ (4 * (d : ℝ) + 7) * ((m : ℝ) + 1) ^ 2 := by
    have hm1 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ 4 * d + 7)
    nlinarith
  have hexp : Real.exp ((n : ℝ) / 10000) ≤
      Real.exp ((d : ℝ) / 10000) * ((5001 : ℝ) / 5000) ^ m := by
    calc Real.exp ((n : ℝ) / 10000) ≤ Real.exp (((m : ℝ) + d) / 10000) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((d : ℝ) / 10000) * Real.exp ((1 : ℝ) / 10000) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le exp_small_le m) (Real.exp_pos _).le
  have hrem : (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) * a ^ m ≤
      (4 * (d : ℝ) + 7) * Real.exp ((d : ℝ) / 10000) * ((m : ℝ) + 1) ^ 2 * c ^ m := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)) (pow_nonneg ha.le m)
    have he : (4 * (d : ℝ) + 7) * ((m : ℝ) + 1) ^ 2 *
        (Real.exp ((d : ℝ) / 10000) * ((5001 : ℝ) / 5000) ^ m) * a ^ m =
        (4 * (d : ℝ) + 7) * Real.exp ((d : ℝ) / 10000) * ((m : ℝ) + 1) ^ 2 *
          (((5001 : ℝ) / 5000) * a) ^ m := by rw [mul_pow]; ring
    rw [he] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) m) (by positivity))
  have hq : (1 / 4 : ℝ) ^ m ≤ ((m : ℝ) + 1) ^ 2 * c ^ m := by
    calc (1 / 4 : ℝ) ^ m ≤ c ^ m := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) m
      _ ≤ ((m : ℝ) + 1) ^ 2 * c ^ m := by
        have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
        simpa using mul_le_mul_of_nonneg_right h1 (pow_nonneg hc.le m)
  calc (1 / 4 : ℝ) ^ m + (4 * (n : ℝ) + 3) * Real.exp ((n : ℝ) / 10000) * a ^ m
      ≤ ((m : ℝ) + 1) ^ 2 * c ^ m +
          (4 * (d : ℝ) + 7) * Real.exp ((d : ℝ) / 10000) * ((m : ℝ) + 1) ^ 2 * c ^ m :=
            add_le_add hq hrem
    _ = B * ((m : ℝ) + 1) ^ 2 * c ^ m := by dsimp [B]; ring
    _ ≤ b ^ m := hm₀ m hm

end

end NearFair.Compressible
