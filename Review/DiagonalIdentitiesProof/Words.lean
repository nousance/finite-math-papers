module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! # Definitions, as in the statement file -/

set_option autoImplicit false

noncomputable section
namespace DiagonalIdentities
open Finset Matrix
open scoped Nat Classical

variable {m n : ℕ}

def Regular (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-! ## Sums -/

/-- An entry of W. -/
def w (δ : ℝ) (H : Fin m → Fin n → Bool) (i : Fin m) (l : Fin n) : ℝ := (if H i l = true then 1 else 0) - δ

/-- An entry of W W^T. -/
def g (δ : ℝ) (H : Fin m → Fin n → Bool) (i j : Fin m) : ℝ := ∑ l, w δ H i l * w δ H j l

lemma g_comm (δ : ℝ) (H : Fin m → Fin n → Bool) (i j : Fin m) : g δ H i j = g δ H j i := by
  unfold g; exact sum_congr rfl fun l _ => mul_comm _ _

variable {d e : ℕ} {H : Fin m → Fin n → Bool}

lemma ones {ι : Type} [Fintype ι] (x : ι → Bool) : ∑ j, (if x j = true then (1 : ℝ) else 0) = #{j | x j = true} := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma count (h : Regular d e H) : (m : ℝ) * d = n * e := by
  have a : ∑ i, ∑ j, (if H i j = true then (1 : ℝ) else 0) = m * d := by
    rw [sum_congr rfl fun i _ => by rw [ones (H i), h.1 i]]; simp
  have b : ∑ j, ∑ i, (if H i j = true then (1 : ℝ) else 0) = n * e := by
    rw [sum_congr rfl fun j _ => by rw [ones (fun i => H i j), h.2 j]]; simp
  rw [← a, ← b, sum_comm]

lemma col_zero (h : Regular d e H) (hn : 0 < n) (l : Fin n) : ∑ i, w (d / n) H i l = 0 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  unfold w
  rw [sum_sub_distrib, ones (fun i => H i l), h.2 l, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := count h
  field_simp; linarith

lemma g_col (h : Regular d e H) (hn : 0 < n) (j : Fin m) : ∑ i, g (d / n) H i j = 0 := by
  unfold g
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  rw [← sum_mul, col_zero h hn, zero_mul]

lemma g_eq (h : Regular d e H) (hn : 0 < n) (i j : Fin m) :
    g (d / n) H i j = #{l | H i l = true ∧ H j l = true} - (d : ℝ) ^ 2 / n := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have p : ∀ l, w (d / n) H i l * w (d / n) H j l = (if H i l = true ∧ H j l = true then (1 : ℝ) else 0) -
      d / n * (if H i l = true then 1 else 0) - d / n * (if H j l = true then 1 else 0) + (d / n) ^ 2 := by
    intro l; unfold w
    cases H i l <;> cases H j l <;> simp <;> ring
  unfold g
  rw [sum_congr rfl fun l _ => p l, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ones (H i), ones (H j), h.1 i, h.1 j, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  field_simp; ring

lemma g_self (h : Regular d e H) (hn : 0 < n) (i : Fin m) : g (d / n) H i i = d - (d : ℝ) ^ 2 / n := by
  rw [g_eq h hn]
  simp only [and_self]
  rw [h.1 i]

lemma trace_sq (A : Matrix (Fin m) (Fin m) ℝ) : (A ^ 2).trace = ∑ i, ∑ j, A i j * A j i := by
  simp [pow_two, Matrix.trace, Matrix.mul_apply]

/-- The matrix W. -/
def W (δ : ℝ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i l => (if H i l = true then 1 else 0) - δ

lemma W_mul (δ : ℝ) (H : Fin m → Fin n → Bool) (i j : Fin m) : (W δ H * (W δ H)ᵀ) i j = g δ H i j := by
  rw [Matrix.mul_apply]; rfl

lemma trace_eq (δ : ℝ) (H : Fin m → Fin n → Bool) : ((W δ H * (W δ H)ᵀ) ^ 2).trace = ∑ i, ∑ j, g δ H i j ^ 2 := by
  rw [trace_sq]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [W_mul, W_mul, g_comm δ H j i, pow_two]

lemma off_sum {f : Fin m → Fin m → ℝ} : ∑ i, ∑ j with i ≠ j, f i j = ∑ i, ∑ j, f i j - ∑ i, f i i := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  have : (univ.filter fun j => i ≠ j) = univ.erase i := by ext j; simp [eq_comm]
  rw [this, ← sum_erase_add _ _ (mem_univ i)]; ring

theorem intersections (h : Regular d e H) (hn : 0 < n) (hm : 2 ≤ m) :
    ∑ i, ∑ j, g (d / n) H i j ^ 2 - (m * (d - (d : ℝ) ^ 2 / n)) ^ 2 / (m - 1) =
      ∑ i, ∑ j with i ≠ j, ((#{l | H i l = true ∧ H j l = true} : ℝ) - d * (e - 1) / (m - 1)) ^ 2 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have m1 : (m : ℝ) - 1 ≠ 0 := by linarith
  set s : ℝ := d - (d : ℝ) ^ 2 / n with hs
  have c := count h
  have key : ((d : ℝ) ^ 2 / n - d * (e - 1) / (m - 1)) = s / (m - 1) := by
    rw [hs]; field_simp; linear_combination (d : ℝ) * c
  have e1 : ∀ i j : Fin m, ((#{l | H i l = true ∧ H j l = true} : ℝ) - d * (e - 1) / (m - 1)) = g (d / n) H i j + s / (m - 1) := by
    intro i j; rw [g_eq h hn, ← key]; ring
  simp only [e1]
  rw [off_sum]
  have z : ∑ i, ∑ j, g (d / n) H i j = 0 := by rw [sum_comm]; exact sum_eq_zero fun j _ => g_col h hn j
  have sq : ∀ i j : Fin m, (g (d / n) H i j + s / (m - 1)) ^ 2 = g (d / n) H i j ^ 2 + 2 * (s / (m - 1)) * g (d / n) H i j + (s / (m - 1)) ^ 2 := by
    intro i j; ring
  simp only [g_self h hn, ← hs]
  simp only [sq, sum_add_distrib, ← mul_sum, z]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

/-! ## Three rows -/

/-- The summand T - D for three rows. -/
def F (δ : ℝ) (H : Fin m → Fin n → Bool) (i j k : Fin m) : ℝ :=
  (g δ H i k - g δ H j k) ^ 2 - ∑ l with H i l ≠ H j l, w δ H k l ^ 2

lemma F_comm (δ : ℝ) (H : Fin m → Fin n → Bool) (i j k : Fin m) : F δ H i j k = F δ H j i k := by
  unfold F
  have : (univ.filter fun l => H i l ≠ H j l) = univ.filter fun l => H j l ≠ H i l := by
    ext l; simp only [mem_filter, mem_univ, true_and, ne_eq, eq_comm]
  rw [this]; ring

lemma F_self (δ : ℝ) (H : Fin m → Fin n → Bool) (i k : Fin m) : F δ H i i k = 0 := by simp [F]

/-- Ordered pairs count everything twice. -/
lemma half {f : Fin m → Fin m → ℝ} (c : ∀ i j, f i j = f j i) (z : ∀ i, f i i = 0) :
    2 * ∑ i, ∑ j with i < j, f i j = ∑ i, ∑ j, f i j := by
  have e : ∀ i, ∑ j, f i j = ∑ j with i < j, f i j + ∑ j with j < i, f i j := by
    intro i
    rw [← sum_filter_add_sum_filter_not univ (fun j => i < j)]
    congr 1
    have : (univ.filter fun j => ¬ i < j) = insert i (univ.filter fun j => j < i) := by
      ext j; simp only [mem_filter, mem_univ, true_and, not_lt, mem_insert]; exact le_iff_eq_or_lt
    rw [this, sum_insert (by simp), z, zero_add]
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, two_mul]
  congr 1
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [c]

lemma w_sq (h : Regular d e H) (hn : 0 < n) (l : Fin n) : ∑ k, w (d / n) H k l ^ 2 = e - 2 * (d / n) * e + m * (d / n) ^ 2 := by
  have p : ∀ k, w (d / n) H k l ^ 2 = (1 - 2 * (d / n)) * (if H k l = true then 1 else 0) + (d / n : ℝ) ^ 2 := by
    intro k; unfold w; cases H k l <;> simp <;> ring
  rw [sum_congr rfl fun k _ => p k, sum_add_distrib, ← mul_sum, ones (fun k => H k l), h.2 l]
  simp; ring

/-- The number of discordant ordered pairs in a column. -/
lemma discord (h : Regular d e H) (l : Fin n) : ∑ i, ∑ j, (if H i l ≠ H j l then (1 : ℝ) else 0) = 2 * e * (m - e) := by
  have p : ∀ i j, (if H i l ≠ H j l then (1 : ℝ) else 0) = (if H i l = true then 1 else 0) + (if H j l = true then 1 else 0) -
      2 * ((if H i l = true then 1 else 0) * (if H j l = true then 1 else 0)) := by
    intro i j; cases H i l <;> cases H j l <;> norm_num
  have o := ones (fun i => H i l)
  rw [h.2 l] at o
  simp only [p, sum_sub_distrib, sum_add_distrib, ← mul_sum, o, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_mul, o]; ring

theorem triples (h : Regular d e H) (hn : 0 < n) {s : ℝ} (hs : s = d / n * (1 - d / n)) :
    ∑ i, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, F (d / n) H i j k =
      (m - 1) * ∑ i, ∑ j, g (d / n) H i j ^ 2 - (m ^ 2 * n ^ 2 * s ^ 2 + m ^ 2 * n * s * (m * s - (1 - 2 * s))) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  set δ : ℝ := d / n with hδ
  have eδ : (e : ℝ) = m * δ := by rw [hδ]; field_simp; linarith [count h]
  have gs : ∀ i, g δ H i i = n * s := by intro i; rw [g_self h hn, hs, hδ]; field_simp
  -- the two excluded rows
  have ex : ∀ i j, i ≠ j → ∑ k with k ≠ i ∧ k ≠ j, F δ H i j k = ∑ k, F δ H i j k - (F δ H i j i + F δ H i j j) := by
    intro i j ij
    have : (univ.filter fun k => k ≠ i ∧ k ≠ j) = (univ.erase i).erase j := by ext k; simp [and_comm]
    rw [this, sum_erase_eq_sub (mem_erase.2 ⟨ij.symm, mem_univ j⟩), sum_erase_eq_sub (mem_univ i)]; ring
  have dis : ∀ i j, F δ H i j i + F δ H i j j = 2 * (n * s - g δ H i j) ^ 2 - ∑ l, (1 - 2 * s) * (if H i l ≠ H j l then 1 else 0) := by
    intro i j
    unfold F
    have : ∑ l with H i l ≠ H j l, w δ H i l ^ 2 + ∑ l with H i l ≠ H j l, w δ H j l ^ 2 =
        ∑ l, (1 - 2 * s) * (if H i l ≠ H j l then 1 else 0) := by
      rw [← sum_add_distrib, sum_filter]
      apply sum_congr rfl; intro l _
      unfold w; rw [hs]
      cases H i l <;> cases H j l <;> simp <;> ring
    rw [gs, gs, g_comm δ H j i]
    linarith
  have two : 2 * ∑ i, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, F δ H i j k =
      ∑ i, ∑ j, (∑ k, F δ H i j k - (F δ H i j i + F δ H i j j)) := by
    rw [← half (f := fun i j => ∑ k, F δ H i j k - (F δ H i j i + F δ H i j j))]
    · congr 1
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j hj
      exact ex i j (mem_filter.1 hj).2.ne
    · intro i j
      simp only [F_comm δ H i j]; ring
    · intro i; simp [F_self]
  -- the sums over all rows
  set Y := ∑ i, ∑ j, g δ H i j ^ 2 with hY
  have col : ∀ k, ∑ i, g δ H i k = 0 := g_col h hn
  have Ysw : ∑ i, ∑ j, g δ H j i ^ 2 = Y := by rw [hY, sum_comm]
  have S1 : ∑ i, ∑ j, ∑ k, (g δ H i k - g δ H j k) ^ 2 = 2 * m * Y := by
    have p : ∀ k, ∑ i, ∑ j, (g δ H i k - g δ H j k) ^ 2 = 2 * m * ∑ i, g δ H i k ^ 2 := by
      intro k
      have q : ∀ i j, (g δ H i k - g δ H j k) ^ 2 = g δ H i k ^ 2 + g δ H j k ^ 2 - 2 * (g δ H i k * g δ H j k) := by intro i j; ring
      simp only [q, sum_sub_distrib, sum_add_distrib, ← mul_sum, col, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero]
      ring
    calc _ = ∑ k, ∑ i, ∑ j, (g δ H i k - g δ H j k) ^ 2 := by
          rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      _ = _ := by rw [sum_congr rfl fun k _ => p k, ← mul_sum, Ysw]
  have dl : ∀ l, ∑ i, ∑ j, (if H i l ≠ H j l then (1 : ℝ) else 0) = 2 * m ^ 2 * s := by
    intro l; rw [discord h, eδ, hs]; ring
  have S2 : ∑ i, ∑ j, ∑ k, ∑ l with H i l ≠ H j l, w δ H k l ^ 2 = n * (2 * m ^ 2 * s * (m * s)) := by
    have ws : ∀ l, ∑ k, w δ H k l ^ 2 = m * s := by
      intro l; rw [w_sq h hn, ← hδ, eδ, hs]; ring
    have p : ∀ i j, ∑ k, ∑ l with H i l ≠ H j l, w δ H k l ^ 2 = ∑ l, (m * s) * (if H i l ≠ H j l then (1 : ℝ) else 0) := by
      intro i j
      rw [sum_comm, sum_filter]
      apply sum_congr rfl; intro l _
      rw [ws]; split_ifs <;> simp
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => p i j, sum_congr rfl fun i _ => sum_comm, sum_comm]
    rw [sum_congr rfl (g := fun _ => m * s * (2 * m ^ 2 * s))]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · intro l _
      simp only [← mul_sum]; rw [dl]
  have S3 : ∑ i, ∑ j, 2 * (n * s - g δ H i j) ^ 2 = 2 * (m ^ 2 * n ^ 2 * s ^ 2 + Y) := by
    have q : ∀ i j, 2 * (n * s - g δ H i j) ^ 2 = 2 * (n * s) ^ 2 + 2 * g δ H i j ^ 2 - 4 * n * s * g δ H i j := by intro i j; ring
    have z : ∑ i, ∑ j, g δ H i j = 0 := by rw [sum_comm]; exact sum_eq_zero fun j _ => col j
    simp only [q, sum_sub_distrib, sum_add_distrib, ← mul_sum, z, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hY]; ring
  have S4 : ∑ i, ∑ j, ∑ l, (1 - 2 * s) * (if H i l ≠ H j l then (1 : ℝ) else 0) = n * ((1 - 2 * s) * (2 * m ^ 2 * s)) := by
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm, sum_congr rfl (g := fun _ => (1 - 2 * s) * (2 * m ^ 2 * s))]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    · intro l _
      simp only [← mul_sum]; rw [dl]
  have all : ∑ i, ∑ j, (∑ k, F δ H i j k - (F δ H i j i + F δ H i j j)) =
      2 * m * Y - n * (2 * m ^ 2 * s * (m * s)) - (2 * (m ^ 2 * n ^ 2 * s ^ 2 + Y) - n * ((1 - 2 * s) * (2 * m ^ 2 * s))) := by
    simp only [dis]
    unfold F
    simp only [sum_sub_distrib]
    rw [S1, S2, S3, S4]
  rw [all] at two
  linarith

end DiagonalIdentities
