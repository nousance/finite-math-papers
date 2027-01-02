module

public import Review.DiagonalIdentitiesProof.Permute
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # Injections as a permanent

Companion to Paper 8 (Forbidding loops in a dense regular digraph), the display in Appendix A that turns R(H) into the
normalized permanent of a square matrix: T = (H - δJ) / (δn) is padded with n - m zero rows. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalPadding
open Finset Matrix
open scoped Nat Classical

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- The number of injections that choose a one in each row. -/
def inj {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

/-- R(H) = inj(H) / ((n)_m δ^m). -/
def R {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := inj H / (n.descFactorial m * density n d ^ m)

/-- T = (H - δJ) / (δn) in the first m rows and zero in the others. -/
def T {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if h : (i : ℕ) < m then ((if H ⟨i, h⟩ j then 1 else 0) - density n d) / (density n d * n) else 0

/-- The permanent. -/
def per {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ τ : Equiv.Perm (Fin n), ∏ i, C i (τ i)

/-- 𝒫(z) = n^n per(P + z T) / n! with P = J / n. -/
def normalized {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  (n : ℝ) ^ n / n ! * per (Matrix.of (fun _ _ => 1 / (n : ℝ)) + z • T)

/-- 𝒫(1) = R(H). -/
theorem padding {m n d : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) : normalized (T d H) 1 = R d H := by
  let π : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have δ0 : 0 < density n d := div_pos d0 n0
  have f0 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have h : R d H = (#{τ : Equiv.Perm (Fin n) | ∀ i, H i (τ (π i)) = true} : ℝ) / n ! / density n d ^ m := by
    have := _root_.DiagonalIdentities.fraction π.injective H
    have e : (inj H : ℝ) = _root_.DiagonalIdentities.inj H := rfl
    unfold R
    rw [this, e, div_div]
  -- one permutation
  have one : ∀ τ : Equiv.Perm (Fin n), ∏ i, (Matrix.of (fun _ _ => 1 / (n : ℝ)) + (1 : ℝ) • T d H : Matrix (Fin n) (Fin n) ℝ) i (τ i) =
      if ∀ i, H i (τ (π i)) = true then (density n d ^ m)⁻¹ * ((n : ℝ) ^ n)⁻¹ else 0 := by
    intro τ
    have ent : ∀ i j : Fin n, (Matrix.of (fun _ _ => 1 / (n : ℝ)) + (1 : ℝ) • T d H : Matrix (Fin n) (Fin n) ℝ) i j =
        (1 / n) * if h : (i : ℕ) < m then (if H ⟨i, h⟩ j then 1 else 0) * (density n d)⁻¹ else 1 := by
      intro i j
      rw [Matrix.add_apply, Matrix.smul_apply, one_smul]
      unfold T
      rw [Matrix.of_apply, Matrix.of_apply]
      split_ifs <;> field_simp <;> ring
    simp only [ent]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Fin.prod_univ_add]
    have p1 : ∀ i : Fin m, (if h : ((Fin.castAdd k i : Fin (m + k)) : ℕ) < m then
        (if H ⟨(Fin.castAdd k i : Fin (m + k)), h⟩ (τ (Fin.castAdd k i)) then (1 : ℝ) else 0) * (density (m + k) d)⁻¹ else 1) =
        (if H i (τ (π i)) = true then 1 else 0) * (density (m + k) d)⁻¹ := by
      intro i
      rw [dif_pos (by simp)]; rfl
    have p2 : ∀ i : Fin k, (if h : ((Fin.natAdd m i : Fin (m + k)) : ℕ) < m then
        (if H ⟨(Fin.natAdd m i : Fin (m + k)), h⟩ (τ (Fin.natAdd m i)) then (1 : ℝ) else 0) * (density (m + k) d)⁻¹ else 1) = 1 := by
      intro i; rw [dif_neg (by simp)]
    rw [prod_congr rfl fun i _ => p1 i, prod_congr rfl fun i _ => p2 i, prod_const_one, mul_one, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    split_ifs with c
    · rw [prod_congr rfl fun i _ => ite_eq_left (c i), prod_const_one, one_mul, one_div, inv_pow, inv_pow, mul_comm]
    · push Not at c
      obtain ⟨i, hi⟩ := c
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi)]; ring
  unfold normalized per
  rw [h, sum_congr rfl fun τ _ => one τ, ← sum_filter, sum_const, nsmul_eq_mul]
  field_simp

end FiniteMath.Verification.DiagonalPadding
