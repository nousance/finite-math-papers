module

public import Review.DiagonalExpansionProof.Expand

@[expose] public section

/-! # The first correction, term by term -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open Finsupp (single single_add)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Σ_k B_jk B_kk. -/
def b1 (Q : Matrix V V ℝ) (j : V) : PowerSeries ℝ := ∑ k, B Q j k * B Q k k

/-- The leading part of M_{i+2j} / F. -/
def t4 (Q : Matrix V V ℝ) (i j : V) : PowerSeries ℝ :=
  2 * (B Q i j * b1 Q j) + ∑ k, B Q i k * (B Q j j * B Q k k + 2 * (B Q j k * B Q j k))

section
variable {Q : Matrix V V ℝ} {K : ℕ} {l C N : ℝ} {κ : V → ℝ} (H : Small Q K l C N κ)
include H

/-- The constant of `low`. -/
theorem A_ge : C ≤ 10000 * C ^ 4 ∧ 1 ≤ 10000 * C ^ 4 := by
  have hC1 := H.C1
  have : C ≤ C ^ 4 := le_self_pow₀ hC1 (by norm_num)
  constructor <;> linarith

variable {A : ℝ} (hA : A = 10000 * C ^ 4)
include hA

theorem sumB (i : V) (p : V → PowerSeries ℝ) {e : ℝ} (he : 0 ≤ e) (hp : ∀ j, nrm K l (p j) ≤ e) :
    nrm K l (∑ j, B Q i j * p j) ≤ A * κ i * e := by
  refine (nrm_sum H.l0 _ _).trans ?_
  have h1 : ∀ j ∈ univ, nrm K l (B Q i j * p j) ≤ nrm K l (B Q i j) * e := fun j _ =>
    (nrm_mul H.l0 _ _).trans (mul_le_mul_of_nonneg_left (hp j) (nrm_nonneg H.l0 _))
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ((H.sum i).trans (mul_le_mul_of_nonneg_right ?_ (H.κ0 i))) he
  rw [hA]; exact (A_ge H).1

theorem sumB' (i : V) (p : V → PowerSeries ℝ) {e : ℝ} (he : 0 ≤ e) (hp : ∀ j, nrm K l (p j) ≤ e) :
    nrm K l (∑ j, B Q i j * p j) ≤ A * e := by
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  refine (sumB H hA i p he hp).trans (mul_le_mul_of_nonneg_right ?_ he)
  nlinarith [H.κ1 i]

theorem mulB (i j : V) (p : PowerSeries ℝ) {e : ℝ} (hp : nrm K l p ≤ e) : nrm K l (B Q i j * p) ≤ A / N * e := by
  have := H.N0
  refine (nrm_mul H.l0 _ _).trans (mul_le_mul ((H.ent i j).trans ?_) hp (nrm_nonneg H.l0 _) ?_)
  · rw [hA]; gcongr; exact (A_ge H).1
  · have : 1 ≤ A := by rw [hA]; exact (A_ge H).2
    positivity

theorem mulD (i : V) (p : PowerSeries ℝ) {e : ℝ} (hp : nrm K l p ≤ e) : nrm K l (B Q i i * p) ≤ A * κ i / N * e := by
  have := H.N0; have := H.κ0 i
  refine (nrm_mul H.l0 _ _).trans (mul_le_mul ((H.dia i).trans ?_) hp (nrm_nonneg H.l0 _) ?_)
  · rw [hA]; gcongr; exact (A_ge H).1
  · have : 1 ≤ A := by rw [hA]; exact (A_ge H).2
    positivity

omit hA in
theorem add3 {p q r : PowerSeries ℝ} {a b c : ℝ} (hp : nrm K l p ≤ a) (hq : nrm K l q ≤ b) (hr : nrm K l r ≤ c) :
    nrm K l (p + q + r) ≤ a + b + c :=
  (nrm_add H.l0 _ _).trans (add_le_add ((nrm_add H.l0 _ _).trans (add_le_add hp hq)) hr)

omit hA in
theorem add2 {p q : PowerSeries ℝ} {a b : ℝ} (hp : nrm K l p ≤ a) (hq : nrm K l q ≤ b) : nrm K l (p + q) ≤ a + b :=
  (nrm_add H.l0 _ _).trans (add_le_add hp hq)

omit hA in
theorem sub2 {p q : PowerSeries ℝ} {a b : ℝ} (hp : nrm K l p ≤ a) (hq : nrm K l q ≤ b) : nrm K l (p - q) ≤ a + b :=
  (nrm_sub H.l0 _ _).trans (add_le_add hp hq)

omit H hA in
theorem pull (b u c : V → PowerSeries ℝ) (F : PowerSeries ℝ) :
    ∑ k, b k * (u k - c k * F) = ∑ k, b k * u k - (∑ k, b k * c k) * F := by
  rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring

omit H hA in
theorem natMul (m : ℕ) {p : PowerSeries ℝ} {a : ℝ} (hp : nrm K l p ≤ a) : nrm K l ((m : PowerSeries ℝ) * p) ≤ m * a := by
  rw [nrm_nat]; exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Bounds in fixed degree with the constant A. -/
theorem lowU (a : V →₀ ℕ) (j : V) : ((a.degree = 1 ∨ a.degree = 2) → nrm K l (U Q a j) ≤ A / N * nrm K l (M Q 0)) ∧
    ((a.degree = 3 ∨ a.degree = 4) → nrm K l (U Q a j) ≤ A / N ^ 2 * nrm K l (M Q 0)) ∧
    ((a.degree = 5 ∨ a.degree = 6) → nrm K l (U Q a j) ≤ A / N ^ 3 * nrm K l (M Q 0)) := by
  rw [hA]; exact ⟨fun h => ((low H a j).1 h).2, fun h => ((low H a j).2.1 h).2, fun h => ((low H a j).2.2 h).2⟩

theorem e_two (k : V) : nrm K l (M Q (single k 2) - B Q k k * M Q 0) ≤ A ^ 2 / N ^ 2 * nrm K l (M Q 0) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec1 Q H.sym H.row k k 1
  rw [← single_add] at h
  have e : M Q (single k 2) - B Q k k * M Q 0 = ∑ j, B Q k j * U Q (single k 1 + single j 2) j := by
    rw [show 2 = 1 + 1 from rfl, h]; simp
  rw [e]
  refine (sumB' H hA k _ (e := A / N ^ 2 * nrm K l (M Q 0)) (by positivity) fun j =>
    (lowU H hA _ j).2.1 (Or.inl (by rw [map_add]; simp))).trans (le_of_eq (by ring))

theorem u_two (k : V) : nrm K l (U Q (single k 2) k - B Q k k * M Q 0) ≤ 2 * A ^ 2 / N ^ 2 * nrm K l (M Q 0) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h1 := (lowU H hA (single k 2 + single k 1) k).2.1 (Or.inl (by rw [map_add]; simp))
  rw [U_eq, show M Q (single k 2) - U Q (single k 2 + single k 1) k - B Q k k * M Q 0 =
    (M Q (single k 2) - B Q k k * M Q 0) - U Q (single k 2 + single k 1) k by ring]
  refine (sub2 H (e_two H hA k) h1).trans ?_
  have : A / N ^ 2 * nrm K l (M Q 0) ≤ A ^ 2 / N ^ 2 * nrm K l (M Q 0) := by gcongr; nlinarith
  calc _ ≤ A ^ 2 / N ^ 2 * nrm K l (M Q 0) + A ^ 2 / N ^ 2 * nrm K l (M Q 0) := by linarith
    _ = _ := by ring

theorem e_one (j : V) : nrm K l (M Q (single j 1) - b1 Q j * M Q 0) ≤ 2 * A ^ 3 / N ^ 2 * nrm K l (M Q 0) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec_M Q H.sym H.row 0 j
  have e : M Q (single j 1) - b1 Q j * M Q 0 = ∑ k, B Q j k * (U Q (single k 2) k - B Q k k * M Q 0) := by
    rw [zero_add] at h
    rw [h, b1, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by simp; ring
  rw [e]
  exact (sumB' H hA j _ (by positivity) (u_two H hA)).trans (le_of_eq (by ring))

theorem e_pair (j k : V) : nrm K l (M Q (single k 1 + single j 1) - B Q j k * M Q 0) ≤ A ^ 2 / N ^ 2 * nrm K l (M Q 0) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec1 Q H.sym H.row j k 1
  have e : M Q (single k 1 + single j 1) - B Q j k * M Q 0 = ∑ t, B Q j t * U Q (single k 1 + single t 2) t := by
    rw [h]; simp
  rw [e]
  refine (sumB' H hA j _ (e := A / N ^ 2 * nrm K l (M Q 0)) (by positivity) fun t =>
    (lowU H hA _ t).2.1 (Or.inl (by rw [map_add]; simp))).trans (le_of_eq (by ring))

theorem e_four (j k : V) : nrm K l (U Q (single j 2 + single k 2) k - (B Q j j * B Q k k + 2 * (B Q j k * B Q j k)) * M Q 0) ≤
    5 * A ^ 3 / N ^ 3 * nrm K l (M Q 0) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec2 Q H.sym H.row j j k
  have hs : (single j 1 + single k 2 + single j 1 : V →₀ ℕ) = single j 2 + single k 2 := by
    rw [show 2 = 1 + 1 from rfl, single_add j]; abel
  rw [hs] at h
  have h1 := (lowU H hA (single j 2 + single k 2 + single k 1) k).2.2 (Or.inl (by simp only [map_add]; simp))
  have h2 := mulB H hA j j _ (e_two H hA k)
  have h3 := natMul 2 (mulB H hA j k _ (e_pair H hA k j))
  have h4 := sumB' H hA j (fun t => U Q (single j 1 + single k 2 + single t 2) t) (e := A / N ^ 3 * nrm K l (M Q 0)) (by positivity)
    fun t => (lowU H hA _ t).2.2 (Or.inl (by simp only [map_add]; simp))
  have e : U Q (single j 2 + single k 2) k - (B Q j j * B Q k k + 2 * (B Q j k * B Q j k)) * M Q 0 =
      (B Q j j * (M Q (single k 2) - B Q k k * M Q 0) +
        ((2 : ℕ) : PowerSeries ℝ) * (B Q j k * (M Q (single j 1 + single k 1) - B Q k j * M Q 0)) +
        ∑ t, B Q j t * U Q (single j 1 + single k 2 + single t 2) t) - U Q (single j 2 + single k 2 + single k 1) k := by
    rw [U_eq, h, B_symm Q H.sym k j]; push_cast; ring
  rw [e]
  refine (sub2 H (add3 H h2 h3 h4) h1).trans ?_
  have e1 : A ^ 2 / N ^ 3 * nrm K l (M Q 0) ≤ A ^ 3 / N ^ 3 * nrm K l (M Q 0) := by gcongr; norm_num
  have e2 : A / N ^ 3 * nrm K l (M Q 0) ≤ A ^ 3 / N ^ 3 * nrm K l (M Q 0) := by gcongr; exact le_self_pow₀ hA1 (by norm_num)
  calc _ = 3 * (A ^ 3 / N ^ 3 * nrm K l (M Q 0)) + A ^ 2 / N ^ 3 * nrm K l (M Q 0) + A / N ^ 3 * nrm K l (M Q 0) := by
        push_cast; field_simp; ring
    _ ≤ 5 * (A ^ 3 / N ^ 3 * nrm K l (M Q 0)) := by linarith
    _ = _ := by ring

theorem e_mixed (i j : V) : nrm K l (M Q (single j 2 + single i 1) - t4 Q i j * M Q 0) ≤ 9 * A ^ 4 / N ^ 3 * nrm K l (M Q 0) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec1 Q H.sym H.row i j 2
  have h2 := natMul 2 (mulB H hA i j _ (e_one H hA j))
  have h3 := sumB' H hA i _ (by positivity) (fun k => e_four H hA j k)
  have e : M Q (single j 2 + single i 1) - t4 Q i j * M Q 0 =
      ((2 : ℕ) : PowerSeries ℝ) * (B Q i j * (M Q (single j 1) - b1 Q j * M Q 0)) +
      ∑ k, B Q i k * (U Q (single j 2 + single k 2) k - (B Q j j * B Q k k + 2 * (B Q j k * B Q j k)) * M Q 0) := by
    rw [h, t4, pull (fun k => B Q i k) (fun k => U Q (single j 2 + single k 2) k)
      (fun k => B Q j j * B Q k k + 2 * (B Q j k * B Q j k))]
    push_cast
    ring
  rw [e]
  refine (add2 H h2 h3).trans (le_of_eq ?_)
  push_cast; field_simp; ring

theorem e_mixed' (i j : V) : nrm K l (M Q (single j 3 + single i 1) - 3 * (B Q i j * B Q j j) * M Q 0) ≤
    4 * A ^ 3 / N ^ 3 * nrm K l (M Q 0) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec1 Q H.sym H.row i j 3
  have h2 := natMul 3 (mulB H hA i j _ (e_two H hA j))
  have h3 := sumB' H hA i (fun t => U Q (single j 3 + single t 2) t) (e := A / N ^ 3 * nrm K l (M Q 0)) (by positivity)
    fun t => (lowU H hA _ t).2.2 (Or.inl (by simp only [map_add]; simp))
  have e : M Q (single j 3 + single i 1) - 3 * (B Q i j * B Q j j) * M Q 0 =
      ((3 : ℕ) : PowerSeries ℝ) * (B Q i j * (M Q (single j 2) - B Q j j * M Q 0)) +
      ∑ t, B Q i t * U Q (single j 3 + single t 2) t := by
    rw [h]; push_cast; ring
  rw [e]
  refine (add2 H h2 h3).trans ?_
  have e1 : A ^ 2 / N ^ 3 * nrm K l (M Q 0) ≤ A ^ 3 / N ^ 3 * nrm K l (M Q 0) := by gcongr; norm_num
  calc _ = 3 * (A ^ 3 / N ^ 3 * nrm K l (M Q 0)) + A ^ 2 / N ^ 3 * nrm K l (M Q 0) := by push_cast; field_simp
    _ ≤ 4 * (A ^ 3 / N ^ 3 * nrm K l (M Q 0)) := by linarith
    _ = _ := by ring

/-! ## The four terms of U_{i,i} -/

theorem s_two (i : V) : nrm K l (M Q (single i 2) - (B Q i i + ∑ j, B Q i j * (t4 Q i j - 3 * (B Q i j * B Q j j))) * M Q 0) ≤
    κ i * (14 * A ^ 5 / N ^ 3 * nrm K l (M Q 0)) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec1 Q H.sym H.row i i 1
  rw [← single_add, show (single i (1 + 1) : V →₀ ℕ) = single i 2 from rfl] at h
  have hu : ∀ j, nrm K l (U Q (single i 1 + single j 2) j - (t4 Q i j - 3 * (B Q i j * B Q j j)) * M Q 0) ≤
      14 * A ^ 4 / N ^ 3 * nrm K l (M Q 0) := by
    intro j
    have h1 := (lowU H hA (single i 1 + single j 2 + single j 2) j).2.2 (Or.inl (by simp only [map_add]; simp))
    have a1 : (single i 1 + single j 2 : V →₀ ℕ) = single j 2 + single i 1 := add_comm _ _
    have a2 : (single i 1 + single j 2 + single j 1 : V →₀ ℕ) = single j 3 + single i 1 := by
      rw [add_assoc, ← single_add, add_comm]
    rw [U_eq2, a2, a1, show M Q (single j 2 + single i 1) - M Q (single j 3 + single i 1) +
        U Q (single j 2 + single i 1 + single j 2) j - (t4 Q i j - 3 * (B Q i j * B Q j j)) * M Q 0 =
      (M Q (single j 2 + single i 1) - t4 Q i j * M Q 0) - (M Q (single j 3 + single i 1) - 3 * (B Q i j * B Q j j) * M Q 0) +
        U Q (single j 2 + single i 1 + single j 2) j by ring]
    rw [a1] at h1
    refine (add2 H (sub2 H (e_mixed H hA i j) (e_mixed' H hA i j)) h1).trans ?_
    have e1 : A ^ 3 / N ^ 3 * nrm K l (M Q 0) ≤ A ^ 4 / N ^ 3 * nrm K l (M Q 0) := by gcongr; norm_num
    have e2 : A / N ^ 3 * nrm K l (M Q 0) ≤ A ^ 4 / N ^ 3 * nrm K l (M Q 0) := by gcongr; exact le_self_pow₀ hA1 (by norm_num)
    calc _ = 9 * (A ^ 4 / N ^ 3 * nrm K l (M Q 0)) + 4 * (A ^ 3 / N ^ 3 * nrm K l (M Q 0)) + A / N ^ 3 * nrm K l (M Q 0) := by ring
      _ ≤ 14 * (A ^ 4 / N ^ 3 * nrm K l (M Q 0)) := by linarith
      _ = _ := by ring
  have e : M Q (single i 2) - (B Q i i + ∑ j, B Q i j * (t4 Q i j - 3 * (B Q i j * B Q j j))) * M Q 0 =
      ∑ j, B Q i j * (U Q (single i 1 + single j 2) j - (t4 Q i j - 3 * (B Q i j * B Q j j)) * M Q 0) := by
    rw [h, pull (fun j => B Q i j) (fun j => U Q (single i 1 + single j 2) j) (fun j => t4 Q i j - 3 * (B Q i j * B Q j j))]
    simp only [Nat.sub_self, Finsupp.single_zero]
    push_cast
    ring
  rw [e]
  exact (sumB H hA i _ (by positivity) hu).trans (le_of_eq (by ring))

theorem s_three (i : V) : nrm K l (M Q (single i 3) - (2 * (B Q i i * b1 Q i) +
      ∑ j, B Q i j * (B Q i i * B Q j j + 2 * (B Q i j * B Q i j))) * M Q 0) ≤ κ i * (9 * A ^ 4 / N ^ 3 * nrm K l (M Q 0)) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec1 Q H.sym H.row i i 2
  rw [← single_add, show (single i (2 + 1) : V →₀ ℕ) = single i 3 from rfl] at h
  have h2 := natMul 2 (mulD H hA i _ (e_one H hA i))
  have h3 := sumB H hA i _ (by positivity) (fun k => e_four H hA i k)
  have e : M Q (single i 3) - (2 * (B Q i i * b1 Q i) + ∑ j, B Q i j * (B Q i i * B Q j j + 2 * (B Q i j * B Q i j))) * M Q 0 =
      ((2 : ℕ) : PowerSeries ℝ) * (B Q i i * (M Q (single i 1) - b1 Q i * M Q 0)) +
      ∑ k, B Q i k * (U Q (single i 2 + single k 2) k - (B Q i i * B Q k k + 2 * (B Q i k * B Q i k)) * M Q 0) := by
    rw [h, pull (fun k => B Q i k) (fun k => U Q (single i 2 + single k 2) k)
      (fun k => B Q i i * B Q k k + 2 * (B Q i k * B Q i k))]
    push_cast
    ring
  rw [e]
  refine (add2 H h2 h3).trans (le_of_eq ?_)
  push_cast; field_simp; ring

theorem s_four (i : V) : nrm K l (M Q (single i 4) - 3 * (B Q i i * B Q i i) * M Q 0) ≤
    κ i * (4 * A ^ 3 / N ^ 3 * nrm K l (M Q 0)) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hκ := H.κ0 i
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec1 Q H.sym H.row i i 3
  rw [← single_add, show (single i (3 + 1) : V →₀ ℕ) = single i 4 from rfl] at h
  have h2 := natMul 3 (mulD H hA i _ (e_two H hA i))
  have h3 := sumB H hA i (fun t => U Q (single i 3 + single t 2) t) (e := A / N ^ 3 * nrm K l (M Q 0)) (by positivity)
    fun t => (lowU H hA _ t).2.2 (Or.inl (by simp only [map_add]; simp))
  have e : M Q (single i 4) - 3 * (B Q i i * B Q i i) * M Q 0 =
      ((3 : ℕ) : PowerSeries ℝ) * (B Q i i * (M Q (single i 2) - B Q i i * M Q 0)) +
      ∑ t, B Q i t * U Q (single i 3 + single t 2) t := by
    rw [h]; push_cast; ring
  rw [e]
  refine (add2 H h2 h3).trans ?_
  have e1 : κ i * (A ^ 2 / N ^ 3 * nrm K l (M Q 0)) ≤ κ i * (A ^ 3 / N ^ 3 * nrm K l (M Q 0)) := by gcongr; norm_num
  calc _ = 3 * (κ i * (A ^ 3 / N ^ 3 * nrm K l (M Q 0))) + κ i * (A ^ 2 / N ^ 3 * nrm K l (M Q 0)) := by push_cast; field_simp
    _ ≤ 4 * (κ i * (A ^ 3 / N ^ 3 * nrm K l (M Q 0))) := by linarith
    _ = _ := by ring

theorem s_five (i : V) : nrm K l (U Q (single i 5) i) ≤ κ i * (6 * A ^ 2 / N ^ 3 * nrm K l (M Q 0)) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hκ := H.κ0 i; have hC := H.C0
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h := rec1 Q H.sym H.row i i 4
  rw [← single_add, show (single i (4 + 1) : V →₀ ℕ) = single i 5 from rfl] at h
  have h0 : nrm K l (M Q (single i 3)) ≤ A / N ^ 2 * nrm K l (M Q 0) := by
    rw [hA]; exact ((low H (single i 3) i).2.1 (Or.inl (by simp))).1
  have h2 := natMul 4 (mulD H hA i _ h0)
  have h3 := sumB H hA i (fun t => U Q (single i 4 + single t 2) t) (e := A / N ^ 3 * nrm K l (M Q 0)) (by positivity)
    fun t => (lowU H hA _ t).2.2 (Or.inr (by simp only [map_add]; simp))
  have h4 := κ_U H i 5
  have h5 : 2 * g C N 6 * (κ i * nrm K l (M Q 0)) ≤ A / N ^ 3 * (κ i * nrm K l (M Q 0)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := g_six H
    calc _ ≤ 2 * (1848 * C ^ 3 / N ^ 3) := by linarith
      _ = 3696 * C ^ 3 / N ^ 3 := by ring
      _ ≤ _ := by
        rw [hA]; gcongr
        all_goals first | exact H.C1 | norm_num
  rw [U_eq, ← single_add, h]
  refine (sub2 H (add2 H h2 h3) (h4.trans h5)).trans ?_
  have e1 : A / N ^ 3 * (κ i * nrm K l (M Q 0)) ≤ A ^ 2 / N ^ 3 * (κ i * nrm K l (M Q 0)) := by
    gcongr; exact le_self_pow₀ hA1 (by norm_num)
  calc _ = 5 * (A ^ 2 / N ^ 3 * (κ i * nrm K l (M Q 0))) + A / N ^ 3 * (κ i * nrm K l (M Q 0)) := by push_cast; field_simp; ring
    _ ≤ 6 * (A ^ 2 / N ^ 3 * (κ i * nrm K l (M Q 0))) := by linarith
    _ = _ := by ring

omit H hA in
/-- The leading part of 2 z F' / F at the index i. -/
def lead (Q : Matrix V V ℝ) (i : V) : PowerSeries ℝ :=
  -(B Q i i + ∑ j, B Q i j * (t4 Q i j - 3 * (B Q i j * B Q j j))) +
    (2 * (B Q i i * b1 Q i) + ∑ j, B Q i j * (B Q i i * B Q j j + 2 * (B Q i j * B Q i j))) - 3 * (B Q i i * B Q i i)

theorem DF : nrm K l (D (M Q 0) - ((1 / 2 : ℝ) • ∑ i, lead Q i) * M Q 0) ≤ 17 * A ^ 5 * (∑ i, κ i) / N ^ 3 * nrm K l (M Q 0) := by
  have hN := H.N0; have hY := nrm_nonneg (K := K) H.l0 (M Q 0)
  have hA1 : 1 ≤ A := by rw [hA]; exact (A_ge H).2
  have h0 : ∑ i, M Q (single i 1) = 0 := by simpa using sum_M Q H.sym H.row 0
  have hU : ∀ i, U Q (single i 1) i = M Q (single i 1) - M Q (single i 2) + M Q (single i 3) - M Q (single i 4) + U Q (single i 5) i := by
    intro i
    rw [U_eq2, ← single_add, ← single_add, U_eq2 Q (single i (1 + 2)), ← single_add, ← single_add]; ring
  have hi : ∀ i, nrm K l (U Q (single i 1) i - M Q (single i 1) - lead Q i * M Q 0) ≤ κ i * (33 * A ^ 5 / N ^ 3 * nrm K l (M Q 0)) := by
    intro i
    have hκ := H.κ0 i
    rw [hU, lead, show ∀ m1 m2 m3 m4 u5 b2 b3 b4 F : PowerSeries ℝ, m1 - m2 + m3 - m4 + u5 - m1 - (-b2 + b3 - b4) * F =
      ((m3 - b3 * F) - (m2 - b2 * F)) - (m4 - b4 * F) + u5 by intros; ring]
    refine (add2 H (sub2 H (sub2 H (s_three H hA i) (s_two H hA i)) (s_four H hA i)) (s_five H hA i)).trans ?_
    have e1 : ∀ m ≤ 5, A ^ m / N ^ 3 * nrm K l (M Q 0) ≤ A ^ 5 / N ^ 3 * nrm K l (M Q 0) := by
      intro m hm; gcongr
    have e2 : 9 * A ^ 4 / N ^ 3 * nrm K l (M Q 0) + 14 * A ^ 5 / N ^ 3 * nrm K l (M Q 0) + 4 * A ^ 3 / N ^ 3 * nrm K l (M Q 0) +
        6 * A ^ 2 / N ^ 3 * nrm K l (M Q 0) ≤ 33 * A ^ 5 / N ^ 3 * nrm K l (M Q 0) := by
      calc _ = 9 * (A ^ 4 / N ^ 3 * nrm K l (M Q 0)) + 14 * (A ^ 5 / N ^ 3 * nrm K l (M Q 0)) +
            4 * (A ^ 3 / N ^ 3 * nrm K l (M Q 0)) + 6 * (A ^ 2 / N ^ 3 * nrm K l (M Q 0)) := by ring
        _ ≤ 33 * (A ^ 5 / N ^ 3 * nrm K l (M Q 0)) := by linarith [e1 4 (by norm_num), e1 3 (by norm_num), e1 2 (by norm_num)]
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left e2 hκ
    linarith
  have e : D (M Q 0) - ((1 / 2 : ℝ) • ∑ i, lead Q i) * M Q 0 =
      (1 / 2 : ℝ) • ∑ i, (U Q (single i 1) i - M Q (single i 1) - lead Q i * M Q 0) := by
    rw [euler_F Q H.sym]
    simp only [sum_sub_distrib]
    rw [h0, sub_zero, smul_sub, smul_mul_assoc, sum_mul]
  rw [e, nrm_smul]
  have h1 := (nrm_sum H.l0 univ _).trans (sum_le_sum fun i _ => hi i)
  rw [← sum_mul] at h1
  have hκ : 0 ≤ ∑ i, κ i := sum_nonneg fun i _ => H.κ0 i
  calc _ ≤ |(1 / 2 : ℝ)| * ((∑ i, κ i) * (33 * A ^ 5 / N ^ 3 * nrm K l (M Q 0))) := by gcongr
    _ = 33 / 2 * (A ^ 5 * (∑ i, κ i) / N ^ 3 * nrm K l (M Q 0)) := by
      rw [abs_of_pos (by norm_num)]; ring
    _ ≤ 17 * (A ^ 5 * (∑ i, κ i) / N ^ 3 * nrm K l (M Q 0)) := by
      have : 0 ≤ A ^ 5 * (∑ i, κ i) / N ^ 3 * nrm K l (M Q 0) := by positivity
      linarith
    _ = _ := by ring

end
end DiagonalExpansion
