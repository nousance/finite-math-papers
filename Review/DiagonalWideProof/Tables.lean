module

public import Review.DiagonalWideProof.ChiLaw
public import Review.DiagonalLogProof.Average

@[expose] public section

/-! # Regular tables of density one half as sequences of balanced columns, and the identity for Y - Y₀ -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset
open FiniteMath.Verification.DiagonalIdentities
open scoped Classical

variable {m : ℕ}

/-- The table with the columns c. -/
def tb {n : ℕ} (c : Fin n → Bal m) (i : Fin m) (j : Fin n) : Bool := (c j).1 i

theorem row_iff (hm : Even m) {k : ℕ} (c : Fin (Fintype.card (Bal m) * k) → Bal m) (i : Fin m) :
    ∑ x, si x i * dev k c x = 0 ↔ 2 * #{j | tb c i j = true} = Fintype.card (Bal m) * k := by
  have z : ∑ x : Bal m, si x i = 0 := odd_sum hm _ fun x => si_flip hm x i
  have e1 : ∑ x, si x i * dev k c x = ∑ x, si x i * (cnt c x : ℤ) := by
    have : ∀ x, si x i * dev k c x = si x i * (cnt c x : ℤ) - si x i * k := fun x => by rw [dev]; ring
    simp only [this]; rw [sum_sub_distrib, ← sum_mul, z, zero_mul, sub_zero]
  have e2 : ∑ x, si x i * (cnt c x : ℤ) = ∑ j, si (c j) i := by
    rw [← sum_fiberwise univ c]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2], sum_const, nsmul_eq_mul, mul_comm]
    unfold cnt; congr
  have e3 : ∑ j, si (c j) i = 2 * (#{j | tb c i j = true} : ℤ) - (Fintype.card (Bal m) * k : ℕ) := by
    have : ∀ j, si (c j) i = 2 * (if tb c i j = true then (1 : ℤ) else 0) - 1 := fun j => by unfold si tb; split_ifs <;> norm_num
    simp only [this]; rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp
  rw [e1, e2, e3]; omega

/-- The sequences in the lattice are the regular tables. -/
theorem seqs_iff (hm : Even m) {k d : ℕ} (hd : 2 * d = Fintype.card (Bal m) * k) (c : Fin (Fintype.card (Bal m) * k) → Bal m) :
    c ∈ seqs (Lam m) k ↔ Regular d (m / 2) (tb c) := by
  have t : ∑ x, dev k c x = 0 := by
    have := cnt_sum c
    have h : ((∑ x, cnt c x : ℕ) : ℤ) = (Fintype.card (Bal m) * k : ℕ) := by exact_mod_cast this
    simp only [dev]; rw [sum_sub_distrib, ← Nat.cast_sum, h]; simp
  simp only [seqs, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun i => by have := (row_iff hm c i).mp (h.2 i); omega, fun j => (c j).2⟩
  · intro h
    exact ⟨t, fun i => (row_iff hm c i).mpr (by rw [h.1 i, hd])⟩

/-- Means over regular tables as means over sequences. -/
theorem mean_seqs (hm : Even m) {k d : ℕ} (hd : 2 * d = Fintype.card (Bal m) * k) (X : (Fin m → Fin (Fintype.card (Bal m) * k) → Bool) → ℝ) :
    mean m (Fintype.card (Bal m) * k) d (m / 2) (fun _ => True) X = (∑ c ∈ seqs (Lam m) k, X (tb c)) / #(seqs (Lam m) k) := by
  have inj : Function.Injective (tb (m := m) (n := Fintype.card (Bal m) * k)) := fun c c' h => by
    funext j; apply Subtype.ext; funext i; exact congrFun (congrFun h i) j
  have e : DiagonalLog.fam m (Fintype.card (Bal m) * k) d (m / 2) (fun _ => True) = (seqs (Lam m) k).image tb := by
    ext H; simp only [DiagonalLog.mem_fam, and_true, mem_image]
    constructor
    · intro h; exact ⟨fun j => ⟨fun i => H i j, h.2 j⟩, (seqs_iff hm hd _).mpr h, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact (seqs_iff hm hd c).mp hc
  rw [DiagonalLog.mean_eq, e, sum_image fun c _ c' _ h => inj h, card_image_of_injective _ inj]

/-- 8 (Y - Y₀) / (γ n) = |U|^2 / γ - m (m - 3) / 2 at density one half. -/
theorem identity (hm : Even m) (h2 : 4 ≤ m) {n d : ℕ} (hn : 1 ≤ n) (hd : 2 * d = n) (c : Fin n → Bal m) :
    8 * (Y d (tb c) - Y₀ m n d) / (gam m * n) = normU c / gam m - m * (m - 3) / 2 := by
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h2
  have m1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have m2 : (m : ℝ) - 2 ≠ 0 := by linarith
  have m3 : (m : ℝ) - 3 ≠ 0 := by linarith
  have m0 : (m : ℝ) ≠ 0 := by linarith
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have de : density n d = 1 / 2 := by
    rw [density, div_eq_div_iff n0 two_ne_zero]; have : (2 : ℝ) * d = n := by exact_mod_cast hd
    linarith
  have we : ∀ i j, W d (tb c) i j = sg (c j) i / 2 := by
    intro i j
    change (if (c j).1 i = true then (1 : ℝ) else 0) - density n d = _
    rw [de, sg]; split_ifs <;> norm_num
  set S : Fin m → Fin m → ℝ := fun i j => ∑ l, Xe i j (c l) with hS
  have A : ∀ i j, (W d (tb c) * (W d (tb c)).transpose) i j = (S i j - n / (m - 1) + (if i = j then (n : ℝ) + n / (m - 1) else 0)) / 4 := by
    intro i j
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, we]
    by_cases h : i = j
    · subst h
      have : ∀ l, sg (c l) i / 2 * (sg (c l) i / 2) = 1 / 4 := fun l => by linear_combination sg_sq (c l) i / 4
      simp only [this, hS, Xe, if_true]; simp; ring
    · simp only [hS, Xe, if_neg h]; rw [sum_add_distrib]
      have : ∀ l, sg (c l) i / 2 * (sg (c l) j / 2) = sg (c l) i * sg (c l) j / 4 := fun l => by ring
      simp only [this]; rw [← sum_div]; simp; ring
  have Sd : ∀ i, S i i = 0 := fun i => by simp [hS, Xe]
  have St : ∑ i, ∑ j, S i j = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simp only [hS]; rw [sum_comm]; exact sum_eq_zero fun l _ => Xe_row hm h2 i _
  have sy : ∀ i j, S i j = S j i := fun i j => sum_congr rfl fun l _ => Xe_comm _ _ _
  have Ye : Y d (tb c) = ∑ i, ∑ j, ((S i j - n / (m - 1) + (if i = j then (n : ℝ) + n / (m - 1) else 0)) / 4) ^ 2 := by
    rw [Y, pow_two, Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [A, A, sy j i]; simp only [eq_comm (a := j)]; ring
  have ex : ∀ i j, ((S i j - (n : ℝ) / (m - 1) + (if i = j then (n : ℝ) + n / (m - 1) else 0)) / 4) ^ 2 =
      S i j ^ 2 / 16 - n / (8 * (m - 1)) * S i j + n ^ 2 / (16 * (m - 1) ^ 2) + (if i = j then (n : ℝ) ^ 2 / 16 - n ^ 2 / (16 * (m - 1) ^ 2) else 0) := by
    intro i j
    by_cases h : i = j
    · subst h; rw [Sd, if_pos rfl, if_pos rfl]; ring
    · rw [if_neg h, if_neg h]; field_simp; ring
  have Y1 : Y d (tb c) = (∑ i, ∑ j, S i j ^ 2) / 16 + m ^ 2 * (n ^ 2 / (16 * (m - 1) ^ 2)) + m * ((n : ℝ) ^ 2 / 16 - n ^ 2 / (16 * (m - 1) ^ 2)) := by
    rw [Ye]; simp only [ex, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, St]
    simp; ring
  have nU : normU c = (∑ i, ∑ j, S i j ^ 2) / (2 * n) := rfl
  rw [nU, Y1, Y₀, de, gam]
  field_simp; ring

end DiagonalWide
