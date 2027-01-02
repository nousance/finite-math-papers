module

public import Review.DiagonalExpansionProof.Bounds

@[expose] public section

/-! # The first correction

2 z F' = Σ_i U_{i,i} is expanded with the hierarchy until every remaining term is of relative size κ_i / N^3. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open Finsupp (single single_add)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nrm_nat {K : ℕ} {l : ℝ} (m : ℕ) (f : PowerSeries ℝ) : nrm K l ((m : PowerSeries ℝ) * f) = m * nrm K l f := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, nrm_smul, abs_of_nonneg (by positivity)]

theorem split (a : V →₀ ℕ) (h : a.degree ≠ 0) : ∃ (b : V →₀ ℕ) (i : V), a = b + single i 1 ∧ a.degree = b.degree + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hc; push Not at hc
    exact h (by rw [show a = 0 by ext i; simp [hc]]; simp)
  have e : a = (a - single i 1) + single i 1 := by
    ext t; by_cases ht : i = t
    · subst ht; simp; omega
    · simp [Finsupp.single_apply, ht]
  refine ⟨_, i, e, ?_⟩
  conv_lhs => rw [e]
  rw [map_add]; simp

variable (Q : Matrix V V ℝ)

theorem rec1 (hQ : ∀ i j, Q i j = Q j i) (h0 : ∀ i, ∑ j, Q i j = 0) (i k : V) (m : ℕ) :
    M Q (single k m + single i 1) = (m : PowerSeries ℝ) * (B Q i k * M Q (single k (m - 1))) +
      ∑ j, B Q i j * U Q (single k m + single j 2) j := by
  rw [rec_M Q hQ h0]
  simp only [mul_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single k (by intro j _ hj; simp [Finsupp.single_apply, hj.symm]) (by simp), Finsupp.single_eq_same,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul, ← Finsupp.single_tsub]
  ring

theorem rec2 (hQ : ∀ i j, Q i j = Q j i) (h0 : ∀ i, ∑ j, Q i j = 0) (i j k : V) :
    M Q (single j 1 + single k 2 + single i 1) = B Q i j * M Q (single k 2) + 2 * (B Q i k * M Q (single j 1 + single k 1)) +
      ∑ l, B Q i l * U Q (single j 1 + single k 2 + single l 2) l := by
  rw [rec_M Q hQ h0]
  simp only [mul_add, sum_add_distrib]
  congr 1
  have h1 : ∀ l, B Q i l * (((single j 1 + single k 2 : V →₀ ℕ) l : ℝ) • M Q (single j 1 + single k 2 - single l 1)) =
      (if l = j then B Q i j * M Q (single k 2) else 0) +
        (if l = k then 2 * (B Q i k * M Q (single j 1 + single k 1)) else 0) := by
    intro l
    have e1 : (single j 1 + single k 2 - single j 1 : V →₀ ℕ) = single k 2 := by simp
    have e2 : (single j 1 + single k 2 - single k 1 : V →₀ ℕ) = single j 1 + single k 1 := by
      ext t; simp [Finsupp.single_apply]; split_ifs <;> omega
    rw [Finsupp.add_apply, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    push_cast
    by_cases hj : l = j
    · subst hj
      by_cases hk : l = k
      · subst hk
        have e3 : (single l 1 + single l 1 : V →₀ ℕ) = single l 2 := by rw [← single_add]
        simp only [Finsupp.single_eq_same, if_true, e1, e3]
        push_cast; ring
      · simp [Finsupp.single_apply, hk, Ne.symm hk, e1]
    · by_cases hk : l = k
      · subst hk; simp [Finsupp.single_apply, hj, Ne.symm hj, e2]; ring
      · simp [Finsupp.single_apply, hj, hk, Ne.symm hj, Ne.symm hk]
  rw [sum_congr rfl fun l _ => h1 l, sum_add_distrib]
  simp

section
variable {Q} {K : ℕ} {l C N : ℝ} {κ : V → ℝ} (H : Small Q K l C N κ)
include H

/-- Bounds in the six lowest degrees. -/
theorem low (a : V →₀ ℕ) (j : V) :
    ((a.degree = 1 ∨ a.degree = 2) → nrm K l (M Q a) ≤ 10000 * C ^ 4 / N * nrm K l (M Q 0) ∧
      nrm K l (U Q a j) ≤ 10000 * C ^ 4 / N * nrm K l (M Q 0)) ∧
    ((a.degree = 3 ∨ a.degree = 4) → nrm K l (M Q a) ≤ 10000 * C ^ 4 / N ^ 2 * nrm K l (M Q 0) ∧
      nrm K l (U Q a j) ≤ 10000 * C ^ 4 / N ^ 2 * nrm K l (M Q 0)) ∧
    ((a.degree = 5 ∨ a.degree = 6) → nrm K l (M Q a) ≤ 10000 * C ^ 4 / N ^ 3 * nrm K l (M Q 0) ∧
      nrm K l (U Q a j) ≤ 10000 * C ^ 4 / N ^ 3 * nrm K l (M Q 0)) := by
  set Y := nrm K l (M Q 0) with hYd
  have hY : 0 ≤ Y := nrm_nonneg H.l0 _
  have hC := H.C0; have hC1 := H.C1; have hN := H.N0
  have p1 : C ≤ C ^ 2 := by nlinarith
  have p2 : C ^ 2 ≤ C ^ 3 := by nlinarith [sq_nonneg C]
  have p3 : C ^ 3 ≤ C ^ 4 := by nlinarith [pow_pos hC 3]
  have aux : ∀ (c d : ℝ) (m : ℕ), c ≤ d → c / N ^ m * Y ≤ d / N ^ m * Y := fun c d m h => by gcongr
  have rs : ∀ i, ∑ j, nrm K l (B Q i j) ≤ C := fun i => (H.sum i).trans (by nlinarith [H.κ1 i])
  have M2 : ∀ a : V →₀ ℕ, a.degree = 2 → nrm K l (M Q a) ≤ 6 * C / N * Y := fun a h =>
    (max_principle H a).trans (by rw [h]; exact mul_le_mul_of_nonneg_right (g_two H) hY)
  have M4 : ∀ a : V →₀ ℕ, a.degree = 4 → nrm K l (M Q a) ≤ 84 * C ^ 2 / N ^ 2 * Y := fun a h =>
    (max_principle H a).trans (by rw [h]; exact mul_le_mul_of_nonneg_right (g_four H) hY)
  have M6 : ∀ a : V →₀ ℕ, a.degree = 6 → nrm K l (M Q a) ≤ 1848 * C ^ 3 / N ^ 3 * Y := fun a h =>
    (max_principle H a).trans (by rw [h]; exact mul_le_mul_of_nonneg_right (g_six H) hY)
  have U2 : ∀ (a : V →₀ ℕ) j, a.degree = 2 → nrm K l (U Q a j) ≤ 2 * (6 * C / N) * Y := fun a j h =>
    (max_U H a j).trans (by rw [h]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g_two H) (by norm_num)) hY)
  have U4 : ∀ (a : V →₀ ℕ) j, a.degree = 4 → nrm K l (U Q a j) ≤ 2 * (84 * C ^ 2 / N ^ 2) * Y := fun a j h =>
    (max_U H a j).trans (by rw [h]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g_four H) (by norm_num)) hY)
  have U6 : ∀ (a : V →₀ ℕ) j, a.degree = 6 → nrm K l (U Q a j) ≤ 2 * (1848 * C ^ 3 / N ^ 3) * Y := fun a j h =>
    (max_U H a j).trans (by rw [h]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g_six H) (by norm_num)) hY)
  have dg : ∀ (a : V →₀ ℕ) (j : V) (s : ℕ), (a + single j s).degree = a.degree + s := fun a j s => by rw [map_add]; simp
  have Us : ∀ (a : V →₀ ℕ) (j : V), nrm K l (U Q a j) ≤ nrm K l (M Q a) + nrm K l (U Q (a + single j 1) j) := fun a j => by
    rw [U_eq]; exact nrm_sub H.l0 _ _
  have step : ∀ (a : V →₀ ℕ) (u w : ℝ), 0 ≤ u → 0 ≤ w → a.degree ≠ 0 →
      (∀ b : V →₀ ℕ, b.degree + 2 = a.degree → nrm K l (M Q b) ≤ u) →
      (∀ (b : V →₀ ℕ) j, b.degree = a.degree + 1 → nrm K l (U Q b j) ≤ w) →
      nrm K l (M Q a) ≤ C / N * (a.degree - 1 : ℕ) * u + C * w := by
    intro a u w hu hw h h1 h2
    obtain ⟨b, i, e, hd⟩ := split a h
    rw [e]
    have h3 := rec_nrm H b i (u := u) (w := w)
      (fun j hj => h1 _ (by have := deg_sub H b j hj; have : b.degree ≠ 0 := by
                              intro h0; rw [Finsupp.degree_eq_zero_iff] at h0; rw [h0] at hj; simp at hj
                            omega))
      (fun j => h2 _ j (by rw [dg]; omega))
    refine h3.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (rs i) hw))
    refine mul_le_mul_of_nonneg_right ((ent_sum H b i).trans (le_of_eq ?_)) hu
    congr 2
    rw [← e]; omega
  have M1 : ∀ a : V →₀ ℕ, a.degree = 1 → nrm K l (M Q a) ≤ 12 * C ^ 2 / N * Y := by
    intro a h
    have := step a 0 (2 * (6 * C / N) * Y) le_rfl (by positivity) (by omega) (fun b hb => by omega) (fun b j hb => U2 b j (by omega))
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have M3 : ∀ a : V →₀ ℕ, a.degree = 3 → nrm K l (M Q a) ≤ 192 * C ^ 3 / N ^ 2 * Y := by
    intro a h
    have := step a (12 * C ^ 2 / N * Y) (2 * (84 * C ^ 2 / N ^ 2) * Y) (by positivity) (by positivity) (by omega)
      (fun b hb => M1 b (by omega)) (fun b j hb => U4 b j (by omega))
    refine this.trans (le_of_eq ?_)
    rw [h]; push_cast; field_simp; ring
  have M5 : ∀ a : V →₀ ℕ, a.degree = 5 → nrm K l (M Q a) ≤ 4464 * C ^ 4 / N ^ 3 * Y := by
    intro a h
    have := step a (192 * C ^ 3 / N ^ 2 * Y) (2 * (1848 * C ^ 3 / N ^ 3) * Y) (by positivity) (by positivity) (by omega)
      (fun b hb => M3 b (by omega)) (fun b j hb => U6 b j (by omega))
    refine this.trans (le_of_eq ?_)
    rw [h]; push_cast; field_simp; ring
  have r2 : 2 * (6 * C / N) * Y = 12 * C / N ^ 1 * Y := by ring
  have r4 : 2 * (84 * C ^ 2 / N ^ 2) * Y = 168 * C ^ 2 / N ^ 2 * Y := by ring
  have r6 : 2 * (1848 * C ^ 3 / N ^ 3) * Y = 3696 * C ^ 3 / N ^ 3 * Y := by ring
  rw [show 10000 * C ^ 4 / N * Y = 10000 * C ^ 4 / N ^ 1 * Y by rw [pow_one]]
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · have h1 := M1 a h
      have h2 := U2 (a + single j 1) j (by rw [dg, h])
      have h3 := Us a j
      rw [r2] at h2
      have e : 12 * C ^ 2 / N * Y = 12 * C ^ 2 / N ^ 1 * Y := by rw [pow_one]
      have h4 := aux (12 * C) (12 * C ^ 2) 1 (by linarith)
      have h5 := aux (24 * C ^ 2) (10000 * C ^ 4) 1 (by nlinarith)
      have e2 : 24 * C ^ 2 / N ^ 1 * Y = 12 * C ^ 2 / N ^ 1 * Y + 12 * C ^ 2 / N ^ 1 * Y := by ring
      have := nrm_nonneg (K := K) H.l0 (U Q (a + single j 1) j)
      have : 0 ≤ 12 * C ^ 2 / N ^ 1 * Y := by positivity
      constructor <;> linarith
    · have h1 := M2 a h
      have h2 := U2 a j h
      rw [r2] at h2
      have h5 := aux (12 * C) (10000 * C ^ 4) 1 (by nlinarith)
      have e2 : 12 * C / N ^ 1 * Y = 6 * C / N * Y + 6 * C / N * Y := by ring
      have : 0 ≤ 6 * C / N * Y := by positivity
      constructor <;> linarith
  · rintro (h | h)
    · have h1 := M3 a h
      have h2 := U4 (a + single j 1) j (by rw [dg, h])
      have h3 := Us a j
      rw [r4] at h2
      have h4 := aux (168 * C ^ 2) (192 * C ^ 3) 2 (by nlinarith)
      have h5 := aux (384 * C ^ 3) (10000 * C ^ 4) 2 (by nlinarith)
      have e2 : 384 * C ^ 3 / N ^ 2 * Y = 192 * C ^ 3 / N ^ 2 * Y + 192 * C ^ 3 / N ^ 2 * Y := by ring
      have : 0 ≤ 192 * C ^ 3 / N ^ 2 * Y := by positivity
      constructor <;> linarith
    · have h1 := M4 a h
      have h2 := U4 a j h
      rw [r4] at h2
      have h5 := aux (168 * C ^ 2) (10000 * C ^ 4) 2 (by nlinarith)
      have e2 : 168 * C ^ 2 / N ^ 2 * Y = 84 * C ^ 2 / N ^ 2 * Y + 84 * C ^ 2 / N ^ 2 * Y := by ring
      have : 0 ≤ 84 * C ^ 2 / N ^ 2 * Y := by positivity
      constructor <;> linarith
  · rintro (h | h)
    · have h1 := M5 a h
      have h2 := U6 (a + single j 1) j (by rw [dg, h])
      have h3 := Us a j
      rw [r6] at h2
      have h4 := aux (3696 * C ^ 3) (4464 * C ^ 4) 3 (by nlinarith)
      have h5 := aux (8928 * C ^ 4) (10000 * C ^ 4) 3 (by nlinarith [pow_pos hC 4])
      have e2 : 8928 * C ^ 4 / N ^ 3 * Y = 4464 * C ^ 4 / N ^ 3 * Y + 4464 * C ^ 4 / N ^ 3 * Y := by ring
      have : 0 ≤ 4464 * C ^ 4 / N ^ 3 * Y := by positivity
      constructor <;> linarith
    · have h1 := M6 a h
      have h2 := U6 a j h
      rw [r6] at h2
      have h5 := aux (3696 * C ^ 3) (10000 * C ^ 4) 3 (by nlinarith)
      have e2 : 3696 * C ^ 3 / N ^ 3 * Y = 1848 * C ^ 3 / N ^ 3 * Y + 1848 * C ^ 3 / N ^ 3 * Y := by ring
      have : 0 ≤ 1848 * C ^ 3 / N ^ 3 * Y := by positivity
      constructor <;> linarith

end
end DiagonalExpansion
