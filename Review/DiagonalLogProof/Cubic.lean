module

public import Review.DiagonalLogProof.Resolve

@[expose] public section

/-! # What cancels for binary tables

The first correction R_1 of the permanent for a matrix whose active rows take two values, with a total error O(τ_4 / n). -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset DiagonalExpansion
open scoped Classical

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {A r : ℝ}

/-- The indicator of the first m rows. -/
def act (m : ℕ) {n : ℕ} (i : Fin n) : ℝ := if (i : ℕ) < m then 1 else 0

/-- Two values in the active rows, zero in the others. -/
structure Bin (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (α : ℝ) : Prop where
  sq : ∀ i j, T i j ^ 2 = (α - 1) / n * T i j + α / n ^ 2 * act m i
  off : ∀ i j, act m i * T i j = T i j

theorem sum_act (hmn : m ≤ n) : ∑ i : Fin n, act m i = m := by
  simp only [act, sum_boole]
  have : #{i : Fin n | (i : ℕ) < m} = m := by
    have h : (univ.filter fun i : Fin n => (i : ℕ) < m) = univ.map (Fin.castLEEmb hmn) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; exact k.2⟩
    rw [h, card_map, card_univ, Fintype.card_fin]
  exact_mod_cast this

/-- The diagonal of -S^2. -/
def b0 (m : ℕ) (α : ℝ) {n : ℕ} : Fin n ⊕ Fin n → ℝ
  | Sum.inl i => -(α / n * act m i)
  | Sum.inr _ => -(α * m / n ^ 2)

variable {α : ℝ} (H : Good T m A r) (Hb : Bin T m α)
include H Hb

theorem row_sq (i : Fin n) : ∑ j, T i j ^ 2 = α / n * act m i := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  simp only [Hb.sq, sum_add_distrib, ← mul_sum, H.rowsum]
  simp; field_simp

theorem col_sq' (j : Fin n) : ∑ i, T i j ^ 2 = α * m / n ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  simp only [Hb.sq, sum_add_distrib, ← mul_sum, H.colsum, sum_act H.mn]
  field_simp; ring

theorem diag_sq (a : Fin n ⊕ Fin n) : (blk T ^ 2) a a = -b0 m α a := by
  rw [sq, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases a with i | j
  · simp only [blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul,
      sum_const_zero, zero_add, Matrix.transpose_apply, b0, neg_neg]
    rw [← row_sq H Hb i]; exact sum_congr rfl fun j _ => by ring
  · simp only [blk, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul,
      sum_const_zero, add_zero, Matrix.transpose_apply, b0, neg_neg]
    rw [← col_sq' H Hb j]; exact sum_congr rfl fun j _ => by ring

theorem b0_kernel (a : Fin n ⊕ Fin n) : ∑ b, blk T a b * b0 m α b = 0 := by
  rw [Fintype.sum_sum_type]
  rcases a with i | j
  · simp only [blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, sum_const_zero, zero_add, b0]
    rw [← sum_mul, H.rowsum, zero_mul]
  · simp only [blk, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, sum_const_zero, add_zero, b0,
      Matrix.transpose_apply]
    have : ∀ i, T i j * -(α / n * act m i) = -(α / n) * T i j := fun i => by nth_rw 2 [← Hb.off i j]; ring
    simp only [this]; rw [← mul_sum, H.colsum, mul_zero]

theorem b0_sq : ∑ a : Fin n ⊕ Fin n, b0 m α a ^ 2 = (α * (α * m / n) + (α * m / n) ^ 2) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  rw [Fintype.sum_sum_type]
  have h : ∀ i : Fin n, act m i ^ 2 = act m i := fun i => by unfold act; split_ifs <;> norm_num
  simp only [b0, neg_sq, mul_pow, h, ← mul_sum, sum_act H.mn]
  simp; field_simp

theorem b0_abs (hα : 0 ≤ α) (a : Fin n ⊕ Fin n) : |b0 m α a| ≤ α / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hm : (m : ℝ) ≤ n := by exact_mod_cast H.mn
  rcases a with i | j <;> simp only [b0, abs_neg]
  · unfold act; split_ifs
    · rw [mul_one, abs_of_nonneg (by positivity)]
    · simp; positivity
  · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_nonneg hα (sub_nonneg.mpr hm), mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hm)) hn.le]

theorem T_sum_sq : ∑ i, ∑ j, T i j ^ 2 = α * m / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  simp only [row_sq H Hb, ← mul_sum, sum_act H.mn]; ring

theorem T_cube : ∑ i, ∑ j, T i j ^ 3 = (α - 1) * (α * m / n) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have h : ∀ i j, T i j ^ 3 = (α - 1) / n * T i j ^ 2 + α / n ^ 2 * T i j := fun i j => by
    have h1 := Hb.sq i j; have h2 := Hb.off i j
    calc _ = T i j ^ 2 * T i j := by ring
      _ = ((α - 1) / n * T i j + α / n ^ 2 * act m i) * T i j := by rw [h1]
      _ = (α - 1) / n * T i j ^ 2 + α / n ^ 2 * (act m i * T i j) := by ring
      _ = _ := by rw [h2]
  simp only [h, sum_add_distrib, ← mul_sum, H.rowsum]
  simp only [← mul_sum, row_sq H Hb, sum_act H.mn]
  simp; field_simp

/-- Sums of B - S over the columns, or over the rows. -/
theorem F_rows (a : Fin n ⊕ Fin n) : ∑ j, (Bf T - blk T) a (Sum.inr j) = 0 ∧ ∑ i, (Bf T - blk T) a (Sum.inl i) = 0 := by
  have key : ∀ x : Fin n ⊕ Fin n → ℝ, (∀ a, ∑ b, blk T a b * x b = 0) → ∑ b, (Bf T - blk T) a b * x b = 0 := by
    intro x hx
    have h1 := B_kernel H x hx a
    simp only [Matrix.sub_apply, sub_mul, sum_sub_distrib]; rw [h1, hx a, sub_zero]
  constructor
  · have := key (fun b => Sum.elim (fun _ => 0) (fun _ => 1) b) (fun a => by
      rw [Fintype.sum_sum_type]; rcases a with i | j <;> simp [blk, H.rowsum])
    rw [Fintype.sum_sum_type] at this; simpa using this
  · have := key (fun b => Sum.elim (fun _ => 1) (fun _ => 0) b) (fun a => by
      rw [Fintype.sum_sum_type]; rcases a with i | j <;> simp [blk, H.colsum])
    rw [Fintype.sum_sum_type] at this; simpa using this

theorem S_sq_F : ∑ a, ∑ b, blk T a b ^ 2 * (Bf T - blk T) a b = -((α - 1) / n) * ∑ a, er T a := by
  have h1 : ∀ a b, blk T a b ^ 2 * (Bf T - blk T) a b = (α - 1) / n * (blk T a b * (Bf T - blk T) a b) +
      α / n ^ 2 * (Sum.elim (fun i => Sum.elim (fun _ => 0) (fun _ => act m i) b) (fun _ => Sum.elim (fun i => act m i) (fun _ => 0) b) a *
        (Bf T - blk T) a b) := by
    intro a b
    have h : blk T a b ^ 2 = (α - 1) / n * blk T a b + α / n ^ 2 *
        Sum.elim (fun i => Sum.elim (fun _ => 0) (fun _ => act m i) b) (fun _ => Sum.elim (fun i => act m i) (fun _ => 0) b) a := by
      rcases a with i | i <;> rcases b with j | j <;> simp [blk, Hb.sq]
    rw [h]; ring
  simp only [h1, sum_add_distrib, ← mul_sum]
  rw [SF H]
  have F0 := F_rows H Hb
  have FS : ∀ a b, (Bf T - blk T) a b = (Bf T - blk T) b a := fun a b => by
    rw [Matrix.sub_apply, Matrix.sub_apply, B_symm H, blk_symm]
  have h2 : ∑ a, ∑ b, (Sum.elim (fun i => Sum.elim (fun _ => 0) (fun _ => act m i) b) (fun _ => Sum.elim (fun i => act m i) (fun _ => 0) b) a *
        (Bf T - blk T) a b) = 0 := by
    rw [Fintype.sum_sum_type]
    have z1 : ∑ i : Fin n, ∑ b, (Sum.elim (fun i => Sum.elim (fun _ => 0) (fun _ => act m i) b)
        (fun _ => Sum.elim (fun i => act m i) (fun _ => 0) b) (Sum.inl i : Fin n ⊕ Fin n) * (Bf T - blk T) (Sum.inl i) b) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add, ← mul_sum]
      rw [(F0 _).1, mul_zero]
    have z2 : ∑ i : Fin n, ∑ b, (Sum.elim (fun i => Sum.elim (fun _ => 0) (fun _ => act m i) b)
        (fun _ => Sum.elim (fun i => act m i) (fun _ => 0) b) (Sum.inr i : Fin n ⊕ Fin n) * (Bf T - blk T) (Sum.inr i) b) = 0 := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      rw [← mul_sum, sum_congr rfl fun j _ => FS _ _, (F0 _).1, mul_zero]
    rw [z1, z2, add_zero]
  rw [h2]; ring

omit Hb in
theorem B_abs : ∀ a b, |Bf T a b| ≤ cst A r ((1 + r) / (2 * r)) / n := by
  have r0 := H.r0; have r1 := H.r1
  have l1 : 1 ≤ (1 + r) / (2 * r) := by rw [le_div_iff₀ (by linarith)]; linarith
  have lr : (1 + r) / (2 * r) * r < 1 := by
    have : (1 + r) / (2 * r) * r = (1 + r) / 2 := by field_simp
    rw [this]; linarith
  have bB : ∀ a b, Bd ((1 + r) / (2 * r)) (B (blk T) a b) (cst A r ((1 + r) / (2 * r)) / n) := fun a b K => (pre H l1 lr K).ent a b
  intro a b
  rw [← ev_B l1 bB]; exact ev_le l1 (bB a b)

/-- The first correction for a binary table. -/
theorem correction (hα : 0 ≤ α) (hA : α ≤ A) (hA1 : |α - 1| ≤ A) :
    |Rf (Bf T) - (-(3 / 4) * (α * (α * m / n) + (α * m / n) ^ 2) / n + 2 / 3 * (α - 1) * (α * m / n) / n)| ≤
      20 * (cst A r ((1 + r) / (2 * r)) + A) * (1 + (1 / (1 - r)) ^ 2) * (1 + t4 T) * t4 T / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have r1 := H.r1; have r0 := H.r0; have A0 := H.A0
  have bB := B_abs H
  set c := cst A r ((1 + r) / (2 * r)) with hc
  have c0 : 0 ≤ c := by
    have := (abs_nonneg _).trans (bB (Sum.inl ⟨0, H.n1⟩) (Sum.inl ⟨0, H.n1⟩))
    rwa [le_div_iff₀ hn, zero_mul] at this
  have k0 : 0 < 1 / (1 - r) := by have : 0 < 1 - r := by linarith
                                  positivity
  have eX := er_sum H
  have eF := F_frob H
  set k := 1 / (1 - r) with hk
  have t0 : 0 ≤ t4 T := t4_nonneg
  set t := t4 T with ht
  set X := ∑ a, |er T a| with hX
  have X0 : 0 ≤ X := by positivity
  have bS : ∀ a b, |blk T a b| ≤ A / n := by
    have h0 : 0 ≤ A / n := by positivity
    intro a b
    rcases a with i | i <;> rcases b with j | j <;> simp [blk, H.ent, h0]
  set F := Bf T - blk T with hF
  have bF : ∀ a b, |F a b| ≤ (c + A) / n := fun a b => by
    rw [hF, Matrix.sub_apply, add_div]; exact (abs_sub _ _).trans (add_le_add (bB a b) (bS a b))
  have eB : ∀ a b, Bf T a b = blk T a b + F a b := fun a b => by rw [hF, Matrix.sub_apply]; ring
  have dB : ∀ a, Bf T a a = b0 m α a + er T a := fun a => by rw [er, diag_sq H Hb]; ring
  have bb := b0_abs H Hb hα
  -- squares of the diagonal
  have p1 : |∑ a, Bf T a a ^ 2 - (α * (α * m / n) + (α * m / n) ^ 2) / n| ≤ (c + A) / n * X := by
    rw [← b0_sq H Hb, ← sum_sub_distrib, hX, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    have : Bf T a a ^ 2 - b0 m α a ^ 2 = (Bf T a a + b0 m α a) * er T a := by rw [dB]; ring
    rw [this, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add (bB a a) ((bb a).trans (by gcongr)))
  -- cubes
  have S3 : ∑ a, ∑ b, blk T a b ^ 3 = 2 * ((α - 1) * (α * m / n) / n) := by
    rw [← T_cube H Hb, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, blk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply]
    simp
    rw [sum_comm (f := fun x y => T y x ^ 3)]; ring
  have p2 : |∑ a, ∑ b, Bf T a b ^ 3 - 2 * ((α - 1) * (α * m / n) / n)| ≤ 3 * (A / n * X) + 4 * (c + A) / n * (k ^ 2 * t) := by
    have e : ∑ a, ∑ b, Bf T a b ^ 3 - 2 * ((α - 1) * (α * m / n) / n) =
        3 * (∑ a, ∑ b, blk T a b ^ 2 * F a b) + ∑ a, ∑ b, (3 * blk T a b + F a b) * F a b ^ 2 := by
      rw [← S3, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by rw [eB]; ring
    rw [e, S_sq_F H Hb]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_neg, abs_div, abs_of_pos hn]
      have := abs_sum_le_sum_abs (fun a => er T a) univ
      gcongr
    · have h1 : |∑ a, ∑ b, (3 * blk T a b + F a b) * F a b ^ 2| ≤ ∑ a, ∑ b, 4 * (c + A) / n * F a b ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
        rw [abs_mul, abs_of_nonneg (sq_nonneg (F a b))]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 := bS a b; have h2 := bF a b
        have h3 : A / n ≤ (c + A) / n := by gcongr; linarith
        have h4 : 4 * (c + A) / n = 3 * ((c + A) / n) + (c + A) / n := by ring
        rw [h4]; linarith
      refine h1.trans ?_
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left eF (by positivity)
  -- the quadratic form
  have p3 : |∑ a, ∑ b, Bf T a a * Bf T a b * Bf T b b| ≤ c / n * X ^ 2 := by
    have e : ∑ a, ∑ b, Bf T a a * Bf T a b * Bf T b b = ∑ a, ∑ b, er T a * Bf T a b * er T b := by
      have k1 := B_kernel H _ (b0_kernel H Hb)
      have s1 : ∑ a, ∑ b, Bf T a a * Bf T a b * Bf T b b = ∑ a, ∑ b, Bf T a a * Bf T a b * er T b := by
        refine sum_congr rfl fun a _ => ?_
        have : ∀ b, Bf T a a * Bf T a b * Bf T b b = Bf T a a * (Bf T a b * b0 m α b) + Bf T a a * Bf T a b * er T b := fun b => by
          rw [dB b]; ring
        simp only [this, sum_add_distrib, ← mul_sum]; rw [k1 a, mul_zero, zero_add]
      rw [s1, sum_comm, sum_comm (f := fun a b => er T a * Bf T a b * er T b)]
      refine sum_congr rfl fun b _ => ?_
      have : ∀ a, Bf T a a * Bf T a b * er T b = (Bf T b a * b0 m α a) * er T b + er T a * Bf T a b * er T b := fun a => by
        rw [dB a, B_symm H b a]; ring
      simp only [this, sum_add_distrib, ← sum_mul]; rw [k1 b, zero_mul, zero_add]
    rw [e, sq, hX, sum_mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans ?_)
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ |er T a| * (c / n) * |er T b| := by have := bB a b; gcongr
      _ = _ := by ring
  have kk : k ≤ 1 + k ^ 2 := by nlinarith [sq_nonneg (k - 1)]
  have X1 : X ≤ (1 + k ^ 2) * t := eX.trans (by gcongr)
  have X2 : X ^ 2 ≤ (1 + k ^ 2) * t ^ 2 := by
    calc X ^ 2 ≤ (k * t) ^ 2 := by gcongr
      _ = k ^ 2 * t ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have p1' : (c + A) / n * X ≤ (c + A) / n * ((1 + k ^ 2) * t) := by gcongr
  have p2' : 3 * (A / n * X) + 4 * (c + A) / n * (k ^ 2 * t) ≤ 7 * ((c + A) / n * ((1 + k ^ 2) * t)) := by
    have h1 : A / n * X ≤ (c + A) / n * ((1 + k ^ 2) * t) := by gcongr; linarith
    have h2 : (c + A) / n * (k ^ 2 * t) ≤ (c + A) / n * ((1 + k ^ 2) * t) := by gcongr; linarith
    have h3 : 4 * (c + A) / n * (k ^ 2 * t) = 4 * ((c + A) / n * (k ^ 2 * t)) := by ring
    rw [h3]; linarith
  have p3' : c / n * X ^ 2 ≤ (c + A) / n * ((1 + k ^ 2) * t ^ 2) := by gcongr; linarith
  have e : Rf (Bf T) - (-(3 / 4) * (α * (α * m / n) + (α * m / n) ^ 2) / n + 2 / 3 * (α - 1) * (α * m / n) / n) =
      -(3 / 4) * (∑ a, Bf T a a ^ 2 - (α * (α * m / n) + (α * m / n) ^ 2) / n) +
      1 / 3 * (∑ a, ∑ b, Bf T a b ^ 3 - 2 * ((α - 1) * (α * m / n) / n)) + 1 / 2 * ∑ a, ∑ b, Bf T a a * Bf T a b * Bf T b b := by
    rw [Rf]; ring
  have Z0 : 0 ≤ (c + A) / n * ((1 + k ^ 2) * t) := by positivity
  have Z1 : 0 ≤ (c + A) / n * ((1 + k ^ 2) * t ^ 2) := by positivity
  have e2 : 20 * (c + A) * (1 + k ^ 2) * (1 + t) * t / n = 20 * ((c + A) / n * ((1 + k ^ 2) * t)) + 20 * ((c + A) / n * ((1 + k ^ 2) * t ^ 2)) := by ring
  rw [e, e2, abs_le]
  obtain ⟨a1, a2⟩ := abs_le.mp (p1.trans p1'); obtain ⟨b1, b2⟩ := abs_le.mp (p2.trans p2'); obtain ⟨c1, c2⟩ := abs_le.mp (p3.trans p3')
  constructor <;> linarith

end DiagonalLog
