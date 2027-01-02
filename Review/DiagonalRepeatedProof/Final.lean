module

public import Review.DiagonalRepeatedProof.Increase

@[expose] public section

/-! # Section 5.1 -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRepeated
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open MarginMatch (words)
open scoped Classical

/-- The first requirements alone. -/
theorem first_part {s q : ℕ} (hs : 1 ≤ s) (hF : 0 < pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s))) :
    pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (fun H => Repeated (s + s) H ∧ ∀ i : Fin (s + s + (q + q)), (i : ℕ) < s + s → H i i = true) /
      pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s)) = ((q + q).choose q : ℝ) / (s + s + (q + q)).choose (s + q) := by
  have key : ∀ (u : Fin (s + s + (q + q)) → Bool) (G : Fin (q + q) → Fin (s + s + (q + q)) → Bool),
      (∀ i : Fin (s + s + (q + q)), (i : ℕ) < s + s → build (s := s) u G i i = true) ↔ Top u ∧ True := by
    intro u G
    rw [split3, and_true, ← top_build u G]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨fun i => h1 i (by simp; omega), fun i => h2 i (by simp)⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun i _ => h1 i, fun i _ => h2 i, fun i h => by simp at h⟩
  have h1 := count_top_all (q := q) hs Top (fun _ => True) (fun H => ∀ i : Fin (s + s + (q + q)), (i : ℕ) < s + s → H i i = true) key
  rw [count_top] at h1
  simp only [and_true] at h1
  rw [pr_repeated hs] at hF ⊢
  have b0 : (0 : ℝ) < (s + s + (q + q)).choose (s + q) := by exact_mod_cast Nat.choose_pos (by omega)
  have c2 : (cnt (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) : ℝ) ≠ 0 := by
    intro h; rw [h, div_zero] at hF; exact lt_irrefl _ hF
  have c1 : (cnt (q + q) (s + s + (q + q)) (s + q) q : ℝ) ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div] at hF; exact lt_irrefl _ hF
  have e1 : pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (fun H => Repeated (s + s) H ∧ ∀ i : Fin (s + s + (q + q)), (i : ℕ) < s + s → H i i = true) =
      (((q + q).choose q : ℝ) * cnt (q + q) (s + s + (q + q)) (s + q) q) / cnt (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) := by
    unfold pr; congr 1
    rw [← Nat.cast_mul]; refine congrArg Nat.cast ?_; refine Eq.trans ?_ (h1.trans ?_)
    · convert rfl
    · rfl
  rw [e1]; field_simp

theorem rarity (ε : ℝ) (hε : 0 < ε) : ∃ (t₀ : ℕ) (κ : ℝ), 0 < κ ∧ κ ≤ 1 / 4 ∧ 2 ≤ t₀ ∧ ∀ s q : ℕ, t₀ ≤ s + s →
    ((s + s : ℕ) : ℝ) ≤ κ * (s + s + (q + q) : ℕ) → 4 * (s + s) ≤ s + s + (q + q) →
    0 < pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s)) ∧
      |-Real.log (pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s))) /
        ((s + s : ℕ) * (s + s + (q + q) : ℕ) * Real.log 2) - 1| ≤ ε := by
  obtain ⟨t₁, h⟩ := size
  have l2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((12 / ε) ^ 2)
  refine ⟨2 * t₁ + 2 * N + 2, 1 / 4, by norm_num, le_rfl, by omega, ?_⟩
  intro s q h1 _ h3
  obtain ⟨p0, b⟩ := h s q (by omega) (by omega)
  refine ⟨p0, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = s + s + (q + q) := ⟨_, rfl⟩
  rw [← hn] at b p0 ⊢
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have sN : (N : ℝ) ≤ s := by exact_mod_cast (by omega : N ≤ s)
  have ns : (s : ℝ) ≤ n := by exact_mod_cast (by omega : s ≤ n)
  have s0 : (0 : ℝ) < s := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  set L := -Real.log (pr n n (s + q) (s + q) (Repeated (s + s)))
  have e : ((s + s : ℕ) : ℝ) = 2 * s := by push_cast; ring
  rw [e] at b ⊢
  have D0 : 0 < 2 * (s : ℝ) * n * Real.log 2 := by positivity
  have e2 : L / (2 * s * n * Real.log 2) - 1 = (L - 2 * s * n * Real.log 2) / (2 * s * n * Real.log 2) := by field_simp
  rw [e2, abs_div, abs_of_pos D0, div_le_iff₀ D0]
  refine b.trans ?_
  have rn : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have rs : 0 < Real.sqrt s := Real.sqrt_pos.2 s0
  have rr : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
  have rr' : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt s0.le
  have big : 12 / ε ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (hN.trans sN)
  have big' : 12 / ε ≤ Real.sqrt n := big.trans (Real.sqrt_le_sqrt ns)
  rw [div_le_iff₀ hε] at big big'
  have rs1 : 1 ≤ Real.sqrt s := by rw [Real.one_le_sqrt]; exact s1
  have rn1 : 1 ≤ Real.sqrt n := rs1.trans (Real.sqrt_le_sqrt ns)
  have g1 : 3 * (n : ℝ) ≤ ε / 4 * (s * n) := by
    have : 12 ≤ ε * s := by nlinarith
    nlinarith
  have g2 : 4 * (s : ℝ) * Real.sqrt n ≤ ε / 3 * (s * n) := by
    have : 12 * Real.sqrt n ≤ ε * n := by nlinarith
    nlinarith
  have g3 : 2 * (s : ℝ) ≤ ε / 6 * (s * n) := by
    have : 12 ≤ ε * n := by nlinarith
    nlinarith
  have g4 : ε * (s * n) ≤ ε * (2 * s * n * Real.log 2) := by
    have : (s : ℝ) * n ≤ 2 * s * n * Real.log 2 := by nlinarith [mul_pos s0 n0]
    gcongr
  have g5 : 0 < ε * (s * n) := by positivity
  linarith

theorem final (hw : HansonWrightStatement) (ε : ℝ) (hε : 0 < ε) : ∃ (t₀ : ℕ) (κ : ℝ), 0 < κ ∧ κ ≤ 1 / 4 ∧ 2 ≤ t₀ ∧ ∀ s q : ℕ, t₀ ≤ s + s →
    ((s + s : ℕ) : ℝ) ≤ κ * (s + s + (q + q) : ℕ) → 4 * (s + s) ≤ s + s + (q + q) →
      ∀ π : Fin (s + s + (q + q)) ↪ Fin (s + s + (q + q)), |ratio (s + q) (s + q) π (Repeated (s + s)) -
        (1 + ((s + s : ℕ) : ℝ) ^ 2 / (4 * ((s + s + (q + q) : ℕ) : ℝ) ^ 2))| ≤ ε * (((s + s : ℕ) : ℝ) ^ 2 / (4 * ((s + s + (q + q) : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨C, t₁, C0, t1, h⟩ := increase hw
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C / ε)
  refine ⟨2 * t₁ + 2 * N + 2, min (1 / 4) (ε / (2 * C)), by positivity, min_le_left _ _, by omega, ?_⟩
  intro s q h1 h2 h3 π
  have b := h s q (by omega) (by omega) π
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((s + s + (q + q) : ℕ) : ℝ) := ⟨_, rfl⟩
  have b : |ratio (s + q) (s + q) π (Repeated (s + s)) - (1 + s ^ 2 / n ^ 2)| ≤ C * ((s : ℝ) / n ^ 2 + s ^ 3 / n ^ 3) := by rw [hn]; exact b
  rw [← hn] at h2 ⊢
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have sN : (N : ℝ) ≤ s := by exact_mod_cast (by omega : N ≤ s)
  have n0 : 0 < n := by rw [hn]; exact_mod_cast (by omega : 0 < s + s + (q + q))
  have e : ((s + s : ℕ) : ℝ) = 2 * s := by push_cast; ring
  rw [e] at h2 ⊢
  have e2 : (2 * (s : ℝ)) ^ 2 / (4 * n ^ 2) = s ^ 2 / n ^ 2 := by field_simp; norm_num
  rw [e2]
  refine b.trans ?_
  have k1 : 2 * C / ε ≤ s := hN.trans sN
  rw [div_le_iff₀ hε] at k1
  have k2 : (s : ℝ) ≤ ε / (2 * C) * n := by
    have := h2.trans (mul_le_mul_of_nonneg_right (min_le_right (1 / 4) (ε / (2 * C))) n0.le)
    linarith
  have k3 : C * (s / n) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ n0]
    calc C * s ≤ C * (ε / (2 * C) * n) := by gcongr
      _ = _ := by field_simp
  have a1 : C * ((s : ℝ) / n ^ 2) ≤ ε / 2 * (s ^ 2 / n ^ 2) := by
    calc C * ((s : ℝ) / n ^ 2) = C * (s * (1 / n ^ 2)) := by ring
      _ ≤ (ε / 2 * s) * (s * (1 / n ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  have a2 : C * ((s : ℝ) ^ 3 / n ^ 3) ≤ ε / 2 * (s ^ 2 / n ^ 2) := by
    calc C * ((s : ℝ) ^ 3 / n ^ 3) = (C * (s / n)) * (s ^ 2 / n ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  linarith

end DiagonalRepeated
