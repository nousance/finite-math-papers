module

public import FiniteMath.LostPrinciple.Enough
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Points in line

If K contains 2h points on which every member of `A n` is a polynomial of degree at most
n/β in one member of `A β`, then size β(2h−1) is needed, and with 2h+1 such points size
2βh is needed. The first statement has a converse.
-/

noncomputable section
open MeasureTheory Finset Polynomial
open scoped Classical
namespace LostPrinciple

/-! ### Weights that cancel polynomials -/

section weights
variable {K : Type*}

/-- Lagrange weights are not zero and cancel every polynomial of degree below |C|−1. -/
theorem lagrange_weights {C : Finset K} {t : K → ℝ} (ht : Set.InjOn t C) :
    ∃ w : K → ℝ, (∀ x ∈ C, w x ≠ 0) ∧
      ∀ q : ℝ[X], q.natDegree < C.card - 1 → ∑ x ∈ C, w x * q.eval (t x) = 0 := by
  refine ⟨fun x => (∏ y ∈ C.erase x, (t x - t y))⁻¹, fun x hx => ?_, fun q hq => ?_⟩
  · refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr fun e => ?_)
    obtain ⟨ne, hy⟩ := Finset.mem_erase.mp hy
    exact ne (ht hy hx e.symm)
  · have d : q.degree < C.card :=
      degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : q.natDegree < C.card))
    have k := Lagrange.coeff_eq_sum ht d
    rw [coeff_eq_zero_of_natDegree_lt hq] at k
    rw [k]
    exact Finset.sum_congr rfl fun x _ => by rw [div_eq_mul_inv, mul_comm]

/-- Such weights are positive at (|C|−1)/2 points or more: otherwise the square of a
polynomial that vanishes at these points would have a negative sum. -/
theorem many_positive {C : Finset K} {t w : K → ℝ} (ht : Set.InjOn t C) (hw : ∀ x ∈ C, w x ≠ 0)
    (hC : 2 ≤ C.card)
    (cancel : ∀ q : ℝ[X], q.natDegree < C.card - 1 → ∑ x ∈ C, w x * q.eval (t x) = 0) :
    C.card - 1 ≤ 2 * (C.filter fun x => 0 < w x).card := by
  by_contra! small
  set P := C.filter fun x => 0 < w x with hP
  let q : ℝ[X] := ∏ y ∈ P, (X - Polynomial.C (t y))^2
  have deg : q.natDegree = 2 * P.card := by
    rw [natDegree_prod_of_monic _ _ fun y _ => (monic_X_sub_C _).pow 2]
    simp [mul_comm]
  have v (s : ℝ) : q.eval s = ∏ y ∈ P, (s - t y)^2 := by simp [q, eval_prod]
  have pos (x : K) : 0 ≤ q.eval (t x) := by
    rw [v]
    exact Finset.prod_nonneg fun _ _ => sq_nonneg _
  have neg (x : K) (hx : x ∈ C) : w x * q.eval (t x) ≤ 0 := by
    by_cases k : x ∈ P
    · rw [v, Finset.prod_eq_zero k (by simp), mul_zero]
    · refine mul_nonpos_of_nonpos_of_nonneg (not_lt.mp fun h => k ?_) (pos x)
      exact Finset.mem_filter.mpr ⟨hx, h⟩
  have zero := (Finset.sum_eq_zero_iff_of_nonpos neg).mp (cancel q (by rwa [deg]))
  have all (x : K) (hx : x ∈ C) : 0 < w x := by
    have z := (mul_eq_zero.mp (zero x hx)).resolve_left (hw x hx)
    rw [v, Finset.prod_eq_zero_iff] at z
    obtain ⟨y, hy, e⟩ := z
    have hy' := Finset.mem_filter.mp hy
    have : x = y := ht hx hy'.1 (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e))
    exact this ▸ hy'.2
  have one := cancel 1 (by rw [natDegree_one]; omega)
  simp only [eval_one, mul_one] at one
  exact (Finset.sum_pos all (Finset.card_pos.mp (by omega))).ne' one

/-- A weight on C that cancels the first |C| powers of an injective function is zero. -/
theorem zero_of_powers {C : Finset K} {t w : K → ℝ} (ht : Set.InjOn t C)
    (h : ∀ i < C.card, ∑ x ∈ C, w x * t x ^ i = 0) : ∀ x ∈ C, w x = 0 := by
  intro a ha
  have e : ∑ x ∈ C, w x * (Lagrange.basis C t a).eval (t x) = 0 := by
    simp only [eval_eq_sum_range, Lagrange.natDegree_basis ht ha, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have t' (x : K) : w x * ((Lagrange.basis C t a).coeff i * t x ^ i) =
        (Lagrange.basis C t a).coeff i * (w x * t x ^ i) := by ring
    have := Finset.card_pos.mpr ⟨a, ha⟩
    simp only [t', ← Finset.mul_sum, h i (by rw [Finset.mem_range] at hi; omega), mul_zero]
  rw [Finset.sum_eq_single_of_mem a ha, Lagrange.eval_basis_self ht ha, mul_one] at e
  · exact e
  · intro x hx ne
    rw [Lagrange.eval_basis_of_ne ne.symm hx, mul_zero]

end weights

variable {K : Type*} [TopologicalSpace K] {A : ℕ → Submodule ℝ C(K, ℝ)}

/-- Some member of `A β` takes different values at any two points of Z. -/
theorem exists_injective {β : ℕ} (sep : separates A β) (Z : Finset K) :
    ∃ f ∈ A β, Set.InjOn f Z := by
  let D (x y : K) : Module.Dual ℝ C(K, ℝ) :=
    { toFun := fun f => f x - f y
      map_add' := fun f g => by simp only [add_apply]; ring
      map_smul' := fun c f => by simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  obtain ⟨f, hf, d⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (A β)
    (fun p : {p : Z × Z // p.1 ≠ p.2} => D p.1.1 p.1.2) fun p => by
      obtain ⟨f, hf, k⟩ := sep p.1.1 p.1.2 fun e => p.2 (Subtype.ext e)
      exact ⟨f, hf, sub_ne_zero.mpr k⟩
  refine ⟨f, hf, fun x hx y hy e => ?_⟩
  by_contra ne
  exact d ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun k => ne (congrArg Subtype.val k)⟩ (sub_eq_zero.mpr e)

/-- If a weight on at most 2h points is not zero and cancels `A n` with n = β(2h−1)−1,
then these are exactly 2h points and they are in line. -/
theorem line_of_weight (hA : Report A) {β : ℕ} (hβ : 0 < β) (sep : separates A β) {h n : ℕ}
    (hh : 0 < h) (hn : n + 1 = β * (2*h-1)) {Z : Finset K} (hZ : Z.card ≤ 2*h) {w : K → ℝ}
    (nz : ∃ x ∈ Z, w x ≠ 0) (cancel : ∀ f ∈ A n, ∑ x ∈ Z, w x * f x = 0) :
    Z.card = 2*h ∧ inLine A β Z := by
  obtain ⟨f, hf, inj⟩ := exists_injective sep Z
  have low (i : ℕ) (hi : i < 2*h-1) : ∑ x ∈ Z, w x * f x ^ i = 0 := by
    have b : β * (i+1) ≤ β * (2*h-1) := Nat.mul_le_mul_left β hi
    rw [Nat.mul_add, Nat.mul_one] at b
    simpa using cancel (f^i) (hA.mono (by omega) (hA.pow hf i))
  have top : ¬ ∑ x ∈ Z, w x * f x ^ (2*h-1) = 0 := by
    intro k
    obtain ⟨x, hx, hw⟩ := nz
    refine hw (zero_of_powers inj (fun i hi => ?_) x hx)
    rcases (by omega : i < 2*h-1 ∨ i = 2*h-1) with hi | rfl
    · exact low i hi
    · exact k
  have card : Z.card = 2*h := by
    by_contra ne
    obtain ⟨x, hx, hw⟩ := nz
    exact hw (zero_of_powers inj (fun i hi => low i (by omega)) x hx)
  refine ⟨card, f, hf, fun j g hg => ?_⟩
  set q := Lagrange.interpolate Z f g with hq
  have val (x : K) (hx : x ∈ Z) : q.eval (f x) = g x := Lagrange.eval_interpolate_at_node _ inj hx
  refine ⟨q, ?_, fun x hx => (val x hx).symm⟩
  by_contra! large
  have q0 : q ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at large
    exact Nat.not_lt_zero _ large
  have deg : q.natDegree ≤ 2*h-1 := by
    have d : q.degree < Z.card := Lagrange.degree_interpolate_lt _ inj
    have := (natDegree_lt_iff_degree_lt q0).mpr d
    omega
  -- multiply g by the power of f that raises the degree to 2h−1
  set k := 2*h-1-q.natDegree with hk
  have mem : f^k * g ∈ A n := by
    refine hA.mono ?_ (hA.mul _ _ _ _ (hA.pow hf k) hg)
    have b1 : j < β * q.natDegree := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hβ).mp large
    have b2 : β * k + β * q.natDegree = β * (2*h-1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  have p0 : (X^k * q).natDegree = 2*h-1 := by
    rw [natDegree_X_pow_mul _ q0]
    omega
  have lead : (X^k * q).coeff (2*h-1) ≠ 0 := by
    rw [← p0]
    refine leadingCoeff_ne_zero.mpr fun e => ?_
    rw [e, natDegree_zero] at p0
    omega
  have z := cancel _ mem
  have e : ∑ x ∈ Z, w x * (f^k * g) x = ∑ x ∈ Z, w x * (X^k * q).eval (f x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [val x hx]
  rw [e] at z
  simp only [eval_eq_sum_range, p0, Finset.mul_sum] at z
  rw [Finset.sum_comm] at z
  have t (i : ℕ) (x : K) : w x * ((X^k * q).coeff i * f x ^ i) =
      (X^k * q).coeff i * (w x * f x ^ i) := by ring
  simp only [t, ← Finset.mul_sum] at z
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
    rw [low i (Finset.mem_range.mp hi), mul_zero], zero_add] at z
  exact top ((mul_eq_zero.mp z).resolve_left lead)

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableSingletonClass K]

/-- On N points in line there are two different laws that no report of size below β(N−1)
tells apart. They are carried by disjoint sets of at least (N−1)/2 points each. -/
theorem collision {β : ℕ} (hβ : 0 < β) (sep : separates A β) {C : Finset K} (hC : 2 ≤ C.card)
    (line : inLine A β C) {n : ℕ} (hn : n < β * (C.card - 1)) :
    ∃ (μ ν : Measure K) (P N : Finset K), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≠ ν ∧ agree A n μ ν ∧ (∀ᵐ x ∂μ, x ∈ P) ∧ (∀ᵐ x ∂ν, x ∈ N) ∧
      P.card + N.card = C.card ∧ C.card - 1 ≤ 2 * P.card ∧ C.card - 1 ≤ 2 * N.card := by
  obtain ⟨f, _, poly⟩ := line
  have inj : Set.InjOn f C := by
    intro x hx y hy e
    by_contra ne
    obtain ⟨g, hg, d⟩ := sep x y ne
    obtain ⟨q, _, hq⟩ := poly β g hg
    exact d (by rw [hq x hx, hq y hy, e])
  obtain ⟨w, hw, cancel⟩ := lagrange_weights inj
  have total : ∑ x ∈ C, w x = 0 := by simpa using cancel 1 (by rw [natDegree_one]; omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  obtain ⟨μ, ν, hμ, hν, ne, cμ, cν, e⟩ := laws_of_weight total ⟨x, hx, hw x hx⟩
  refine ⟨μ, ν, _, _, hμ, hν, ne, fun g hg => e g ?_, cμ, cν, ?_, many_positive inj hw hC cancel, ?_⟩
  · obtain ⟨q, dq, hq⟩ := poly n g hg
    rw [← cancel q (dq.trans_lt ((Nat.div_lt_iff_lt_mul hβ).mpr (by rwa [mul_comm])))]
    exact Finset.sum_congr rfl fun x hx => by rw [hq x hx]
  · rw [← Finset.card_filter_add_card_filter_not (s := C) (fun x => 0 < w x)]
    congr 2
    exact Finset.filter_congr fun x hx => ⟨fun k => k.not_gt, fun k => lt_of_le_of_ne (not_lt.mp k) (hw x hx)⟩
  · have := many_positive (w := fun x => - w x) inj (fun x hx => neg_ne_zero.mpr (hw x hx)) hC
      fun q hq => by simp only [neg_mul, Finset.sum_neg_distrib, cancel q hq, neg_zero]
    simpa only [neg_pos] using this

/-- The first size is β(2h−1) exactly when there are 2h points in line. -/
theorem bounded_sharp (hA : Report A) {β : ℕ} (hβ : 0 < β) (sep : separates A β) {h : ℕ}
    (hh : 0 < h) : (∀ n, tellsBounded A h n ↔ β * (2*h-1) ≤ n) ↔
      ∃ C : Finset K, C.card = 2*h ∧ inLine A β C := by
  constructor
  · intro H
    obtain ⟨n, hn⟩ : ∃ n, n + 1 = β * (2*h-1) :=
      ⟨β * (2*h-1) - 1, Nat.sub_add_cancel (Nat.mul_pos hβ (by omega))⟩
    have k := mt (H n).mp (by omega)
    unfold tellsBounded at k
    push Not at k
    obtain ⟨μ, ν, hμ, hν, ⟨s, hs, cs⟩, ⟨t, ht, ct⟩, e, ne⟩ := k
    have cμ : ∀ᵐ x ∂μ, x ∈ s ∪ t := cs.mono fun x hx => Finset.mem_union_left _ hx
    have cν : ∀ᵐ x ∂ν, x ∈ s ∪ t := ct.mono fun x hx => Finset.mem_union_right _ hx
    refine ⟨s ∪ t, line_of_weight hA hβ sep hh hn (w := fun x => μ.real {x} - ν.real {x})
      ((Finset.card_union_le s t).trans (by omega)) ?_ fun f hf => ?_⟩
    · by_contra! z
      exact ne (eq_of_atoms cμ cν fun x hx => sub_eq_zero.mp (z x hx))
    · have := e f hf
      rw [integral_atoms cμ, integral_atoms cν] at this
      simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self]
  · rintro ⟨C, hC, line⟩ n
    refine ⟨fun H => ?_, bounded_enough hA sep⟩
    by_contra! hn
    obtain ⟨μ, ν, P, N, hμ, hν, ne, e, cμ, cν, c, cP, cN⟩ :=
      collision hβ sep (by omega) line (by rwa [hC])
    exact ne (H μ ν hμ hν ⟨P, by omega, cμ⟩ ⟨N, by omega, cν⟩ e)

/-- With 2h+1 points in line the second size is 2βh. -/
theorem any_sharp (hA : Report A) {β : ℕ} (hβ : 0 < β) (sep : separates A β) {h : ℕ}
    (hh : 0 < h) (line : ∃ C : Finset K, C.card = 2*h+1 ∧ inLine A β C) (n : ℕ) :
    tellsAny A h n ↔ 2*β*h ≤ n := by
  refine ⟨fun H => ?_, any_enough hA sep⟩
  by_contra! hn
  obtain ⟨C, hC, line⟩ := line
  obtain ⟨μ, ν, P, N, hμ, hν, ne, e, cμ, cν, c, cP, cN⟩ :=
    collision hβ sep (by omega) line (n := n) (by
      rwa [hC, Nat.add_sub_cancel, ← mul_assoc, mul_comm β 2])
  rcases (by omega : P.card ≤ h ∨ N.card ≤ h) with k | k
  · exact ne (H μ ν hμ hν ⟨P, k, cμ⟩ e)
  · exact ne (H ν μ hν hμ ⟨N, k, cν⟩ fun f hf => (e f hf).symm).symm

end LostPrinciple
