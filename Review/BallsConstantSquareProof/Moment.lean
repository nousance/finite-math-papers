module

public import Review.BallsConstantSquareProof.Main
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Moments of N^k, where k is the least order without a constant square. -/

noncomputable section
namespace BallsSq
open Finset
open scoped Classical

variable {m n : ℕ}

def mean (r : Fin m → ℕ) (c : Fin n → ℕ) (F : Table m n → ℝ) : ℝ := (∑ X ∈ tables r c, F X) / #(tables r c)

lemma complete {A B u L : ℝ} (hA : 0 < A) : B * L * u - A * u ^ 2 ≤ B ^ 2 / (4 * A) * L ^ 2 := by
  have : B ^ 2 / (4 * A) * L ^ 2 - (B * L * u - A * u ^ 2) = (B * L - 2 * A * u) ^ 2 / (4 * A) := by field_simp; ring
  have h : 0 ≤ (B * L - 2 * A * u) ^ 2 / (4 * A) := by positivity
  linarith

theorem moment {η : ℝ} (hη : 0 < η) (C a : ℝ) : ∃ K : ℝ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ (r : Fin m → ℕ) (c : Fin n → ℕ),
    (tables r c).Nonempty → (∀ i j, (r i : ℝ) ≤ r j + C * Real.log (m + n)) →
      (∀ j, η * m ≤ c j ∧ (c j : ℝ) ≤ (1 - η) * m) →
        mean r c (fun X => ((m : ℝ) + n) ^ (a * least X)) ≤ Real.exp (K * Real.log (m + n) ^ 2) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = |a| + 2 + |C| * Real.log 2 := ⟨_, rfl⟩
  refine ⟨(2 + |a|) / Real.log 2 + B ^ 2 / (4 * (η * Real.log 2)), fun m n hm hn r c hT hr hc => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = m + n := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log N := ⟨_, rfl⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN2 : 2 ≤ N := by rw [hN]; linarith
  have hN0 : 0 < N := by linarith
  have hL2 : Real.log 2 ≤ L := by rw [hL]; exact Real.log_le_log (by norm_num) hN2
  have hL0 : 0 < L := l2.trans_le hL2
  have hNe : ∀ x : ℝ, N ^ x = Real.exp (L * x) := fun x => by rw [Real.rpow_def_of_pos hN0, hL]
  simp only [← hN, ← hL] at hr ⊢
  have hT' : (0 : ℝ) < #(tables r c) := by exact_mod_cast card_pos.2 hT
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ⌊|C| * L⌋₊ := ⟨_, rfl⟩
  have hΔL : (Δ : ℝ) ≤ |C| * L := by rw [hΔ]; exact Nat.floor_le (by positivity)
  have hrange : ∀ i j, r i ≤ r j + Δ := by
    intro i j
    have h1 := hr i j
    have h2 : C * L ≤ |C| * L := mul_le_mul_of_nonneg_right (le_abs_self C) hL0.le
    have h3 : ((r i : ℝ) - r j) ≤ |C| * L := by linarith
    have h4 : r i - r j ≤ Δ := by
      rw [hΔ]
      refine Nat.le_floor ?_
      rcases le_total (r j) (r i) with h | h
      · rw [Nat.cast_sub h]; exact h3
      · rw [Nat.sub_eq_zero_of_le h]; simp; positivity
    omega
  unfold mean
  rw [div_le_iff₀ hT']
  obtain ⟨E, hE⟩ : ∃ E, E = Real.log 2 + L * |a| + B ^ 2 / (4 * (η * Real.log 2)) * L ^ 2 := ⟨_, rfl⟩
  have term : ∀ u ∈ range (m + 1), (#{X ∈ tables r c | u < least X} : ℝ) * N ^ (|a| * (u + 1 : ℕ)) ≤ Real.exp E * #(tables r c) := by
    intro u _
    have h := square hrange hη.le (fun j => (hc j).1) (fun j => (hc j).2) hT u
    unfold pr at h
    rw [div_le_iff₀ hT'] at h
    have h' : (#{X ∈ tables r c | u < least X} : ℝ) ≤ 2 * m.choose u * n.choose u * 2 ^ ((u : ℝ) * Δ - η * u ^ 2) * #(tables r c) := by
      convert h
    have c1 : (m.choose u : ℝ) ≤ N ^ (u : ℝ) := by
      rw [Real.rpow_natCast]
      have : (m.choose u : ℝ) ≤ m ^ u := by exact_mod_cast (Nat.choose_le_descFactorial m u).trans (Nat.descFactorial_le_pow m u)
      exact this.trans (pow_le_pow_left₀ (by linarith) (by rw [hN]; linarith) u)
    have c2 : (n.choose u : ℝ) ≤ N ^ (u : ℝ) := by
      rw [Real.rpow_natCast]
      have : (n.choose u : ℝ) ≤ n ^ u := by exact_mod_cast (Nat.choose_le_descFactorial n u).trans (Nat.descFactorial_le_pow n u)
      exact this.trans (pow_le_pow_left₀ (by linarith) (by rw [hN]; linarith) u)
    have c3 : (2 : ℝ) ^ ((u : ℝ) * Δ - η * u ^ 2) ≤ Real.exp (Real.log 2 * (u * (|C| * L) - η * u ^ 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ l2.le)
      have := mul_le_mul_of_nonneg_left hΔL (Nat.cast_nonneg (α := ℝ) u)
      linarith
    have hNp : 0 < N ^ (|a| * (u + 1 : ℕ)) := Real.rpow_pos_of_pos hN0 _
    calc _ ≤ (2 * N ^ (u : ℝ) * N ^ (u : ℝ) * Real.exp (Real.log 2 * (u * (|C| * L) - η * u ^ 2)) * #(tables r c)) * N ^ (|a| * (u + 1 : ℕ)) := by
          refine mul_le_mul_of_nonneg_right (h'.trans (mul_le_mul_of_nonneg_right ?_ hT'.le)) hNp.le
          gcongr
      _ = Real.exp (Real.log 2 + L * u + L * u + Real.log 2 * (u * (|C| * L) - η * u ^ 2) + L * (|a| * (u + 1 : ℕ))) * #(tables r c) := by
          simp only [Real.exp_add, Real.exp_log (show (0 : ℝ) < 2 by norm_num), hNe]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hT'.le
          have := complete (A := η * Real.log 2) (B := B) (u := u) (L := L) (by positivity)
          rw [hE, hB] at *
          push_cast
          nlinarith
  have total : ∑ X ∈ tables r c, N ^ (a * least X) ≤ ∑ u ∈ range (m + 1), (#{X ∈ tables r c | u < least X} : ℝ) * N ^ (|a| * (u + 1 : ℕ)) := by
    have : ∀ X ∈ tables r c, N ^ (a * least X) ≤ ∑ u ∈ range (m + 1), if u < least X then N ^ (|a| * (u + 1 : ℕ)) else 0 := by
      intro X _
      have h1 := (least_spec X).1
      have h2 := least_le X
      have h3 : N ^ (a * least X) ≤ (if least X - 1 < least X then N ^ (|a| * ((least X - 1) + 1 : ℕ)) else 0) := by
        rw [ite_eq_left (by omega), Nat.sub_add_cancel h1]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right (le_abs_self a) (Nat.cast_nonneg _))
      refine h3.trans (single_le_sum (f := fun u => if u < least X then N ^ (|a| * (u + 1 : ℕ)) else 0) ?_ (mem_range.2 (by omega)))
      intro u _
      split_ifs
      · exact (Real.rpow_pos_of_pos hN0 _).le
      · exact le_rfl
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine total.trans ((sum_le_sum term).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hT'.le
  have hmN : ((m + 1 : ℕ) : ℝ) ≤ Real.exp L := by
    rw [hL, Real.exp_log hN0, hN]; push_cast; linarith
  refine (mul_le_mul_of_nonneg_right hmN (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [hE]
  have h1 : (2 + |a|) * L ≤ (2 + |a|) / Real.log 2 * L ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]
    have : 0 ≤ (2 + |a|) * L := by positivity
    nlinarith
  nlinarith

lemma sum_transpose (r : Fin m → ℕ) (c : Fin n → ℕ) (F : ℕ → ℝ) :
    ∑ X ∈ tables r c, F (least X) = ∑ X ∈ tables c r, F (least X) := by
  refine sum_bij' (fun X _ => fun j i => X i j) (fun X _ => fun j i => X i j) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro X hX; have h := (mem_filter.1 hX).2; exact mem_filter.2 ⟨mem_univ _, h.2, h.1⟩
  · intro X hX; have h := (mem_filter.1 hX).2; exact mem_filter.2 ⟨mem_univ _, h.2, h.1⟩
  · intro X _
    have : ∀ k, Constant k X ↔ Constant k fun j i => X i j := by
      intro k
      constructor
      · rintro ⟨I, J, b, hI, hJ, h⟩; exact ⟨J, I, b, hJ, hI, fun i hi j hj => h j hj i hi⟩
      · rintro ⟨I, J, b, hI, hJ, h⟩; exact ⟨J, I, b, hJ, hI, fun i hi j hj => h j hj i hi⟩
    unfold least; simp only [this]

lemma tables_nonempty_transpose {r : Fin m → ℕ} {c : Fin n → ℕ} (h : (tables r c).Nonempty) : (tables c r).Nonempty := by
  obtain ⟨X, hX⟩ := h
  have h := (mem_filter.1 hX).2
  exact ⟨fun j i => X i j, mem_filter.2 ⟨mem_univ _, h.2, h.1⟩⟩

theorem moment_columns {η : ℝ} (hη : 0 < η) (C a : ℝ) : ∃ K : ℝ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ (r : Fin m → ℕ) (c : Fin n → ℕ),
    (tables r c).Nonempty → (∀ i j, (c i : ℝ) ≤ c j + C * Real.log (m + n)) →
      (∀ i, η * n ≤ r i ∧ (r i : ℝ) ≤ (1 - η) * n) →
        mean r c (fun X => ((m : ℝ) + n) ^ (a * least X)) ≤ Real.exp (K * Real.log (m + n) ^ 2) := by
  obtain ⟨K, hK⟩ := moment hη C a
  refine ⟨K, fun m n hm hn r c hT hc hr => ?_⟩
  have h := hK n m hn hm c r (tables_nonempty_transpose hT) (by intro i j; rw [add_comm (n : ℝ)]; exact hc i j) hr
  have hc' : #(tables c r) = #(tables r c) := by
    have := sum_transpose r c fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.symm
  unfold mean at h ⊢
  rw [hc', ← sum_transpose r c fun k => ((n : ℝ) + m) ^ (a * k), add_comm (n : ℝ)] at h
  exact h

end BallsSq
