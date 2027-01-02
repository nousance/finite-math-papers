module

public import Review.DiagonalWideRareProof.Interval

@[expose] public section

/-! # The size of the limiting probability -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRare
open Finset MeasureTheory Filter Topology
open DiagonalWide (chi)
open scoped Classical

/-- u = m √l + l. -/
def uu (m l : ℕ) : ℝ := m * √l + l

/-- D₀ = m (m - 3) / 2 as a real number. -/
def D0 (m : ℕ) : ℝ := m * (m - 3) / 2

theorem D0_cast {m : ℕ} (h4 : 4 ≤ m) : ((m * (m - 3) / 2 : ℕ) : ℝ) = D0 m := by
  have ev : 2 ∣ m * (m - 3) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    rw [Nat.add_sub_cancel_left]
    rcases Nat.even_or_odd q with h | h
    · exact (h.mul_left _).two_dvd
    · exact ((Odd.add_odd (by decide) h).mul_right _).two_dvd
  rw [Nat.cast_div ev (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]; rfl

theorem uu_pos {m l : ℕ} (hl : 1 ≤ l) : 0 < uu m l := by
  have : (1 : ℝ) ≤ l := by exact_mod_cast hl
  unfold uu; positivity

theorem uu_sq (m l : ℕ) : uu m l ^ 2 = l * (m + √l) ^ 2 := by
  have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) l)
  calc uu m l ^ 2 = (m * √l + √l ^ 2) ^ 2 := by rw [this]; rfl
    _ = √l ^ 2 * (m + √l) ^ 2 := by ring
    _ = _ := by rw [this]

theorem D0_bounds {m : ℕ} (h4 : 4 ≤ m) : (m : ℝ) ^ 2 / 8 ≤ D0 m ∧ D0 m ≤ (m : ℝ) ^ 2 / 2 := by
  have : (4 : ℝ) ≤ m := by exact_mod_cast h4
  unfold D0; constructor <;> nlinarith

/-- u^2 / (D₀ + u) is of order l. -/
theorem order {m l : ℕ} (h4 : 4 ≤ m) (hl : 1 ≤ l) :
    (l : ℝ) ≤ uu m l ^ 2 / (2 * D0 m + uu m l) ∧ (l : ℝ) ≤ uu m l ^ 2 / (D0 m + uu m l) ∧ uu m l ^ 2 / (D0 m + uu m l) ≤ 16 * l := by
  obtain ⟨a1, a2⟩ := D0_bounds h4
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h4
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have u0 := uu_pos (m := m) hl
  have s2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) l)
  have s0 := Real.sqrt_nonneg (l : ℝ)
  have d0 : 0 < D0 m := lt_of_lt_of_le (by positivity) a1
  have ue : uu m l = m * √l + l := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), uu_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [ue]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) s0]
  · rw [le_div_iff₀ (by positivity), uu_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [ue]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) s0]
  · rw [div_le_iff₀ (by positivity), uu_sq, mul_comm (16 : ℝ) l, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [ue]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) s0, sq_nonneg ((m : ℝ) - √l)]

/-- The Chernoff exponent at D₀ + u. -/
theorem exponent {m l : ℕ} (h4 : 4 ≤ m) (hl : 1 ≤ l) :
    1 / 8 * (uu m l ^ 2 / (D0 m + uu m l)) ≤ Ch (D0 m) (D0 m + uu m l) ∧
    Ch (D0 m) (D0 m + uu m l) ≤ 1 / 2 * (uu m l ^ 2 / (D0 m + uu m l)) ∧ (l : ℝ) / 4 ≤ Ch (D0 m) (D0 m + uu m l) := by
  have u0 := uu_pos (m := m) hl
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h4
  have d0 : 0 < D0 m := lt_of_lt_of_le (by positivity) (D0_bounds h4).1
  have lo := Ch_lower d0 (add_pos d0 u0)
  have up := Ch_upper d0 (add_pos d0 u0)
  rw [add_sub_cancel_left] at lo up
  refine ⟨le_trans ?_ lo, up.trans (le_of_eq (by field_simp)), le_trans ?_ lo⟩
  · rw [div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  · have := (order h4 hl).1
    calc (l : ℝ) / 4 ≤ uu m l ^ 2 / (2 * D0 m + uu m l) / 4 := by linarith
      _ = _ := by rw [div_div]; congr 1; ring

theorem tail {m l : ℕ} (h4 : 4 ≤ m) (hl : 1 ≤ l) :
    chi (m * (m - 3) / 2) (ind (Set.Ici (D0 m + uu m l))) ≤ Real.exp (-Ch (D0 m) (D0 m + uu m l)) := by
  have u0 := uu_pos (m := m) hl
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h4
  have d0 : 0 < D0 m := lt_of_lt_of_le (by positivity) (D0_bounds h4).1
  have c := D0_cast h4
  have hk : 0 < m * (m - 3) / 2 := by rw [← c] at d0; exact_mod_cast d0
  have h := chernoff hk (x := D0 m + uu m l) (by positivity) (S := Set.Ici (D0 m + uu m l)) measurableSet_Ici fun s hs => by
    have : D0 m + uu m l ≤ s := hs
    rw [c]; exact mul_nonneg (by linarith) (by linarith)
  rwa [c] at h

/-- The limiting probability of the event. -/
def lp (m l : ℕ) : ℝ := chi (m * (m - 3) / 2) fun t => ind (Set.Icc (uu m l) (2 * uu m l)) (t - m * (m - 3) / 2)

theorem ind_congr {S S' : Set ℝ} {t t' : ℝ} (h : t ∈ S ↔ t' ∈ S') : ind S t = ind S' t' := by
  unfold ind
  by_cases c : t ∈ S
  · rw [if_pos c, if_pos (h.1 c)]
  · rw [if_neg c, if_neg fun q => c (h.2 q)]

theorem lp_eq (m l : ℕ) : lp m l = chi (m * (m - 3) / 2) (ind (Set.Icc (D0 m + uu m l) (D0 m + 2 * uu m l))) := by
  unfold lp; congr 1; funext t
  refine ind_congr ?_
  unfold D0
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem lp_upper {m l : ℕ} (h4 : 4 ≤ m) (hl : 1 ≤ l) : lp m l ≤ Real.exp (-(l / 4)) := by
  rw [lp_eq]
  refine (chi_mono (ind_meas measurableSet_Icc) (ind_meas measurableSet_Ici) (ind_abs _) (ind_abs _) fun t _ => ?_).trans
    ((tail h4 hl).trans (Real.exp_le_exp.2 (neg_le_neg (exponent h4 hl).2.2)))
  by_cases c : t ∈ Set.Icc (D0 m + uu m l) (D0 m + 2 * uu m l)
  · have : ind (Set.Ici (D0 m + uu m l)) t = 1 := if_pos c.1
    rw [this]; exact (abs_le.1 (ind_abs _ _)).2
  · have : ind (Set.Icc (D0 m + uu m l) (D0 m + 2 * uu m l)) t = 0 := if_neg c
    rw [this]; exact ind_nonneg _ _

theorem lp_lower {m l : ℕ} (hm : 200 ≤ m) (hl : m ≤ l) : Real.exp (-(25 * l)) ≤ lp m l := by
  have h4 : 4 ≤ m := by omega
  have hl1 : 1 ≤ l := by omega
  have u0 := uu_pos (m := m) hl1
  have m2 : (200 : ℝ) ≤ m := by exact_mod_cast hm
  have ml : (m : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨b1, b2⟩ := D0_bounds h4
  have d0 : 0 < D0 m := lt_of_lt_of_le (by positivity) b1
  have c := D0_cast h4
  have hk : 0 < m * (m - 3) / 2 := by rw [← c] at d0; exact_mod_cast d0
  have h := lower hk u0 (by rw [c]; nlinarith) (by
    rw [c, uu_sq]
    have s0 := Real.sqrt_nonneg (l : ℝ)
    have : (m : ℝ) ^ 2 ≤ (m + √l) ^ 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) s0]
    calc 384 * D0 m ≤ 200 * m ^ 2 := by nlinarith
      _ ≤ l * (m + √l) ^ 2 := mul_le_mul (by linarith) this (by positivity) (by linarith))
  rw [c] at h
  rw [lp_eq]
  refine le_trans ?_ h
  have o := (order h4 hl1).2.2
  have e : 3 / 2 * uu m l ^ 2 / (D0 m + 3 / 2 * uu m l) ≤ 24 * l := by
    calc _ ≤ 3 / 2 * uu m l ^ 2 / (D0 m + uu m l) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 3 / 2 * (uu m l ^ 2 / (D0 m + uu m l)) := by ring
      _ ≤ _ := by linarith
  have q : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc Real.exp (-(25 * l)) ≤ Real.exp (-1 + -(24 * l)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-1) * Real.exp (-(24 * l)) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul q (Real.exp_le_exp.2 (neg_le_neg e)) (Real.exp_pos _).le (by norm_num)

end DiagonalRare
