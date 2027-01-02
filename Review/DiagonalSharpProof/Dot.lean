module

public import Review.DiagonalLogProof.Deficiency
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

/-! # The table of dot products modulo two -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSharp
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog
open scoped Classical Matrix Matrix.Norms.L2Operator

abbrev Vec (l : ℕ) := Fin l → ZMod 2

/-- The sign of a dot product. -/
def sg {l : ℕ} (x y : Vec l) : ℝ := if x ⬝ᵥ y = 1 then -1 else 1

theorem z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem two_zero : (1 : ZMod 2) + 1 = 0 := by decide

theorem sg_flip {l : ℕ} {x : Vec l} {k : Fin l} (h : x k = 1) (y : Vec l) : sg x (y + Pi.single k 1) = -sg x y := by
  unfold sg
  rw [dotProduct_add, dotProduct_single, h, mul_one]
  rcases z2 (x ⬝ᵥ y) with e | e <;> rw [e] <;> simp [two_zero]

theorem sg_sum {l : ℕ} {x : Vec l} (h : x ≠ 0) : ∑ y, sg x y = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra hc; push Not at hc; exact h (funext hc)
  have hk : x k = 1 := (z2 _).resolve_left hk
  have e := Fintype.sum_equiv (Equiv.addRight (Pi.single k (1 : ZMod 2) : Vec l)) (fun y => -sg x y) (sg x)
    (fun y => by rw [Equiv.coe_addRight, sg_flip hk])
  rw [sum_neg_distrib] at e
  linarith

theorem sg_mul {l : ℕ} (x x' y : Vec l) : sg x y * sg x' y = sg (x + x') y := by
  unfold sg
  rw [add_dotProduct]
  rcases z2 (x ⬝ᵥ y) with e | e <;> rcases z2 (x' ⬝ᵥ y) with e' | e' <;> rw [e, e'] <;> simp [two_zero]

theorem ind_sg {l : ℕ} (x y : Vec l) : (if x ⬝ᵥ y = 1 then (1 : ℝ) else 0) = (1 - sg x y) / 2 := by
  unfold sg; split_ifs <;> norm_num

theorem card_vec (l : ℕ) : (Fintype.card (Vec l) : ℝ) = 2 ^ l := by simp [ZMod.card]

/-- A nonzero vector has dot product one with half of all vectors. -/
theorem half_sum {l : ℕ} {x : Vec l} (h : x ≠ 0) : ∑ y, (if x ⬝ᵥ y = 1 then (1 : ℝ) else 0) = 2 ^ l / 2 := by
  simp only [ind_sg]
  rw [← sum_div, sum_sub_distrib, sg_sum h, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_zero, card_vec]

/-- Two different nonzero vectors have dot product one with a quarter of all vectors. -/
theorem quarter_sum {l : ℕ} {x x' : Vec l} (h : x ≠ 0) (h' : x' ≠ 0) (ne : x ≠ x') :
    ∑ y, (if x ⬝ᵥ y = 1 then (1 : ℝ) else 0) * (if x' ⬝ᵥ y = 1 then (1 : ℝ) else 0) = 2 ^ l / 4 := by
  have h2 : x + x' ≠ 0 := by
    intro e; apply ne; funext k
    have := congrFun e k
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rcases z2 (x k) with a | a <;> rcases z2 (x' k) with b | b <;> rw [a, b] at this ⊢ <;> revert this <;> decide
  have e : ∀ y, (if x ⬝ᵥ y = 1 then (1 : ℝ) else 0) * (if x' ⬝ᵥ y = 1 then (1 : ℝ) else 0) = (1 - sg x y - sg x' y + sg (x + x') y) / 4 := by
    intro y; rw [ind_sg, ind_sg, ← sg_mul]; ring
  simp only [e]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sg_sum h, sg_sum h', sg_sum h2, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sub_zero, sub_zero, add_zero, card_vec]

abbrev NZ (l : ℕ) := {x : Vec l // x ≠ 0}

theorem card_nz (l : ℕ) : Fintype.card (NZ l) = 2 ^ l - 1 := by
  rw [Fintype.card_subtype_compl]; simp [ZMod.card]

/-- A sum over all vectors of a function that vanishes at zero. -/
theorem sum_nz {l : ℕ} (f : Vec l → ℝ) (h : f 0 = 0) : ∑ y : NZ l, f y.1 = ∑ y, f y := by
  have : ∑ y : NZ l, f y.1 = ∑ y ∈ univ.filter (fun y : Vec l => y ≠ 0), f y := by
    symm; apply sum_subtype; intro x; simp
  rw [this, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rfl
  · push Not at hy; rw [hy, h]

section table
variable {l m n q : ℕ}

/-- The table: a one where the dot product is one. -/
def dots (e : Fin m → NZ l) (c : Fin n → NZ l) : Fin m → Fin n → Bool := fun i j => decide ((e i).1 ⬝ᵥ (c j).1 = 1)

theorem fiber_sum {c : Fin n → NZ l} (hc : ∀ y, #{j | c j = y} = q) (f : NZ l → ℝ) : ∑ j, f (c j) = q * ∑ y, f y := by
  rw [← sum_fiberwise (s := univ) (g := c) (f := fun j => f (c j)), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, hc, nsmul_eq_mul]

theorem dot_entry (e : Fin m → NZ l) (c : Fin n → NZ l) (i : Fin m) (j : Fin n) :
    (if dots e c i j then (1 : ℝ) else 0) = if (e i).1 ⬝ᵥ (c j).1 = 1 then 1 else 0 := by unfold dots; simp

theorem row_sum (e : Fin m → NZ l) {c : Fin n → NZ l} (hc : ∀ y, #{j | c j = y} = q) (i : Fin m) :
    ∑ j, (if dots e c i j then (1 : ℝ) else 0) = q * (2 ^ l / 2) := by
  simp only [dot_entry]
  rw [fiber_sum hc fun y => if (e i).1 ⬝ᵥ y.1 = 1 then (1 : ℝ) else 0, sum_nz (fun y => if (e i).1 ⬝ᵥ y = 1 then (1 : ℝ) else 0) (by simp),
    half_sum (e i).2]

theorem pair_sum {e : Fin m → NZ l} (he : Function.Injective e) {c : Fin n → NZ l} (hc : ∀ y, #{j | c j = y} = q) {i i' : Fin m} (ne : i ≠ i') :
    ∑ j, (if dots e c i j then (1 : ℝ) else 0) * (if dots e c i' j then (1 : ℝ) else 0) = q * (2 ^ l / 4) := by
  simp only [dot_entry]
  rw [fiber_sum hc fun y => (if (e i).1 ⬝ᵥ y.1 = 1 then (1 : ℝ) else 0) * (if (e i').1 ⬝ᵥ y.1 = 1 then (1 : ℝ) else 0),
    sum_nz (fun y => (if (e i).1 ⬝ᵥ y = 1 then (1 : ℝ) else 0) * (if (e i').1 ⬝ᵥ y = 1 then (1 : ℝ) else 0)) (by simp),
    quarter_sum (e i).2 (e i').2 (fun h => ne (he (Subtype.ext h)))]

theorem col_sum {e : Fin m → NZ l} (he : Function.Bijective e) (c : Fin n → NZ l) (j : Fin n) :
    ∑ i, (if dots e c i j then (1 : ℝ) else 0) = 2 ^ l / 2 := by
  simp only [dot_entry]
  rw [he.sum_comp fun x : NZ l => if x.1 ⬝ᵥ (c j).1 = 1 then (1 : ℝ) else 0,
    sum_nz (fun x => if x ⬝ᵥ (c j).1 = 1 then (1 : ℝ) else 0) (by simp), ← half_sum (c j).2]
  exact sum_congr rfl fun x _ => by rw [dotProduct_comm]

theorem sizes (hl : 2 ≤ l) {e : Fin m → NZ l} (he : Function.Bijective e) {c : Fin n → NZ l} (hc : ∀ y, #{j | c j = y} = q) :
    m + 1 = 2 ^ l ∧ 3 ≤ m ∧ n = q * m := by
  have h1 : m = 2 ^ l - 1 := by rw [← card_nz l, ← Fintype.card_of_bijective he, Fintype.card_fin]
  have h2 : 2 ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
  have h3 : (n : ℝ) = q * m := by
    have := fiber_sum hc fun _ => (1 : ℝ)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [this, h1, card_nz]
  exact ⟨by omega, by omega, by exact_mod_cast h3⟩

theorem dots_regular (hl : 2 ≤ l) {e : Fin m → NZ l} (he : Function.Bijective e) {c : Fin n → NZ l} (hc : ∀ y, #{j | c j = y} = q) :
    Regular (q * 2 ^ (l - 1)) (2 ^ (l - 1)) (dots e c) := by
  have p : (2 : ℝ) ^ l / 2 = ((2 ^ (l - 1) : ℕ) : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  constructor
  · intro i
    have := row_sum e hc i
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, p] at this
    exact_mod_cast this
  · intro j
    have := col_sum he c j
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, p] at this
    exact_mod_cast this

end table

/-- The density is (m + 1) / (2 m). -/
theorem dots_density {l m n q : ℕ} (hq : 1 ≤ q) (hl : 2 ≤ l) (h1 : m + 1 = 2 ^ l) (h2 : 3 ≤ m) (h3 : n = q * m) :
    density n (q * 2 ^ (l - 1)) = (m + 1) / (2 * m) := by
  have p : ((2 ^ (l - 1) : ℕ) : ℝ) = (m + 1) / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have : (m : ℝ) + 1 = 2 ^ (k + 1) := by exact_mod_cast h1
    rw [Nat.add_sub_cancel, this, pow_succ]; push_cast; ring
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [density, h3]; push_cast [-Nat.cast_pow]; rw [p]; field_simp

/-- T T^t is a multiple of the projection onto the zero-sum space. -/
theorem dots_gram {l m n q : ℕ} (hq : 1 ≤ q) (hl : 2 ≤ l) {e : Fin m → NZ l} (he : Function.Bijective e) {c : Fin n → NZ l}
    (hc : ∀ y, #{j | c j = y} = q) (i i' : Fin m) :
    (T (q * 2 ^ (l - 1)) (dots e c) * (T (q * 2 ^ (l - 1)) (dots e c))ᵀ) i i' = m / (n * (m + 1)) * ((if i = i' then 1 else 0) - 1 / m) := by
  obtain ⟨h1, h2, h3⟩ := sizes hl he hc
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have n0 : (0 : ℝ) < n := by rw [h3]; push_cast; positivity
  have L : (2 : ℝ) ^ l = m + 1 := by exact_mod_cast h1.symm
  have dd := dots_density hq hl h1 h2 h3
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, T_apply]
  rw [dd]
  set δ : ℝ := (m + 1) / (2 * m) with hδ
  have ex : ∀ j, ((if dots e c i j then (1 : ℝ) else 0) - δ) / (δ * n) * (((if dots e c i' j then (1 : ℝ) else 0) - δ) / (δ * n)) =
      ((if dots e c i j then (1 : ℝ) else 0) * (if dots e c i' j then (1 : ℝ) else 0) - δ * (if dots e c i j then (1 : ℝ) else 0) -
        δ * (if dots e c i' j then (1 : ℝ) else 0) + δ ^ 2) / (δ * n) ^ 2 := by intro j; ring
  simp only [ex]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, row_sum e hc, row_sum e hc, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, L]
  have nq : (n : ℝ) = q * m := by rw [h3]; push_cast; ring
  by_cases h : i = i'
  · have : ∑ j, (if dots e c i j then (1 : ℝ) else 0) * (if dots e c i' j then (1 : ℝ) else 0) = q * ((m + 1) / 2) := by
      rw [← L, ← row_sum e hc i, ← h]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> norm_num
    rw [this, ite_eq_left h, hδ, nq]; field_simp; ring_nf
  · rw [pair_sum he.1 hc h, ite_eq_right h, L, hδ, nq]; field_simp; ring

end DiagonalSharp
