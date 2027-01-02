module

public import Review.BinaryProductProof.SpanningGaps
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-! # Sums of exponential terms

A sequence with a Stirling expansion is a finite sum of terms `c x^n`. The terms with large bases
depend only on the large indices of the expansion. -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

def Expansion (w : ℕ → ℚ) (c : ℕ →₀ ℚ) : Prop :=
  c 0 = 0 ∧ ∀ n, w n = c.sum fun x k => k * (x : ℚ)^n

namespace Expansion

variable {w w' : ℕ → ℚ} {c c' : ℕ →₀ ℚ}

theorem add (h : Expansion w c) (h' : Expansion w' c') : Expansion (fun n => w n + w' n) (c + c') := by
  refine ⟨by rw [add_apply, h.1, h'.1, add_zero], fun n => ?_⟩
  change w n + w' n = _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _, h.2, h'.2]

theorem smul (k : ℚ) (h : Expansion w c) : Expansion (fun n => k * w n) (k • c) := by
  refine ⟨by rw [smul_apply, h.1, smul_zero], fun n => ?_⟩
  change k * w n = _
  rw [Finsupp.sum_smul_index' fun _ => zero_mul _, h.2, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun x _ => by rw [smul_eq_mul, mul_assoc]

theorem zero : Expansion (fun _ => 0) 0 := ⟨rfl, fun _ => Finsupp.sum_zero_index.symm⟩

theorem sum {ι : Type*} (s : Finset ι) {w : ι → ℕ → ℚ} {c : ι → ℕ →₀ ℚ}
    (h : ∀ i ∈ s, Expansion (w i) (c i)) : Expansion (fun n => ∑ i ∈ s, w i n) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem single {x : ℕ} (hx : x ≠ 0) (k : ℚ) : Expansion (fun n => k * (x : ℚ)^n) (Finsupp.single x k) :=
  ⟨Finsupp.single_eq_of_ne hx.symm, fun n => by rw [Finsupp.sum_single_index (zero_mul _)]⟩

theorem point (x : ℕ) (k : ℚ) : Expansion (fun n => k * (x : ℚ)^(n+1)) (Finsupp.single x (x * k)) := by
  by_cases hx : x = 0
  · subst hx
    simpa using zero
  · have := single hx (x * k)
    refine ⟨this.1, fun n => ?_⟩
    rw [← this.2]
    change k * (x : ℚ)^(n+1) = x * k * (x : ℚ)^n
    rw [pow_succ]; ring

/-- Different exponential terms are independent. -/
theorem unique (h : Expansion w c) (h' : Expansion w c') : c = c' := by
  let S := c.support ∪ c'.support
  have on : ∀ (d : ℕ →₀ ℚ), d.support ⊆ S → ∀ f : ℕ → ℚ, (d.sum fun x k => k * f x) = ∑ x ∈ S, d x * f x :=
    fun d sub f => Finsupp.sum_of_support_subset d sub _ fun _ _ => zero_mul _
  have powers : ∀ n : ℕ, ∑ x ∈ S, (c x - c' x) * (x : ℚ)^n = 0 := by
    intro n
    have a := h.2 n
    have b := h'.2 n
    rw [on c subset_union_left fun x => (x : ℚ)^n] at a
    rw [on c' subset_union_right fun x => (x : ℚ)^n] at b
    simp only [sub_mul, sum_sub_distrib]
    rw [← a, ← b, sub_self]
  have poly : ∀ p : Polynomial ℚ, ∑ x ∈ S, (c x - c' x) * p.eval (x : ℚ) = 0 := by
    intro p
    simp only [Polynomial.eval_eq_sum_range, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun n _ => ?_
    calc ∑ x ∈ S, (c x - c' x) * (p.coeff n * (x : ℚ)^n) = p.coeff n * ∑ x ∈ S, (c x - c' x) * (x : ℚ)^n := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [powers, mul_zero]
  ext x
  by_cases hx : x ∈ S
  · have e := poly (∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (y : ℚ)))
    rw [sum_eq_single_of_mem x hx] at e
    · have ne : (∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (y : ℚ))).eval (x : ℚ) ≠ 0 := by
        rw [Polynomial.eval_prod]
        refine prod_ne_zero_iff.mpr fun y hy => ?_
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact Nat.cast_injective.ne (mem_erase.mp hy).1.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ne)
    · intro y hy ne
      rw [Polynomial.eval_prod, prod_eq_zero (mem_erase.mpr ⟨ne, hy⟩), mul_zero]
      simp
  · have : c x = 0 ∧ c' x = 0 := by
      rw [← Finsupp.notMem_support_iff, ← Finsupp.notMem_support_iff]
      exact ⟨fun g => hx (mem_union_left _ g), fun g => hx (mem_union_right _ g)⟩
    rw [this.1, this.2]

end Expansion

/-- The terms of one Stirling number. -/
theorem stirling_expansion (a : ℕ) :
    ∃ c, Expansion (fun n => (Nat.stirlingSecond (n+1) a : ℚ)) c ∧ ∀ x, a < x → c x = 0 := by
  rcases a with _ | i
  · refine ⟨0, ?_, fun _ _ => rfl⟩
    simpa using Expansion.zero
  · refine ⟨∑ u ∈ range (i+1), Finsupp.single (u+1) ((Tables.flip i u : ℚ) / i !), ?_, fun x hx => ?_⟩
    · have := Expansion.sum (range (i+1)) fun u _ =>
        Expansion.single (Nat.succ_ne_zero u) ((Tables.flip i u : ℚ) / i !)
      refine ⟨this.1, fun n => ?_⟩
      rw [← this.2]
      exact Tables.stirling_flip n (Nat.lt_succ_self i)
    · rw [sum_apply]
      refine sum_eq_zero fun u hu => ?_
      have := mem_range.mp hu
      exact Finsupp.single_eq_of_ne (by omega)

theorem power_sum (x n : ℕ) :
    ∑ a ∈ range (n+2), (Nat.stirlingSecond (n+1) a : ℚ) * (a ! * x.choose a) = (x : ℚ)^(n+1) := by
  have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial x (n+1)
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h.symm

/-- The large bases come from the large indices. -/
theorem large_bases {K X : ℕ} {V ℓ : ℕ → ℚ} (h : ∀ a, K ≤ a → V a = a ! * ∑ x ∈ Ico K X, (x.choose a : ℚ) * ℓ x)
    (small : ∀ x, X ≤ x → ℓ x = 0) :
    ∃ c, Expansion (fun n => ∑ a ∈ Icc 1 (n+1), (Nat.stirlingSecond (n+1) a : ℚ) * V a) c ∧
      ∀ x, K ≤ x → c x = x * ℓ x := by
  choose st hst zero using stirling_expansion
  let G : ℕ → ℚ := fun a => a ! * ∑ x ∈ Ico K X, (x.choose a : ℚ) * ℓ x
  have ex := (Expansion.sum (range K) fun a _ => (hst a).smul (V a - G a)).add
    (Expansion.sum (Ico K X) fun x _ => Expansion.point x (ℓ x))
  refine ⟨_, ⟨ex.1, fun n => ?_⟩, fun x hx => ?_⟩
  · rw [← ex.2 n]
    change ∑ a ∈ Icc 1 (n+1), (Nat.stirlingSecond (n+1) a : ℚ) * V a =
      ∑ a ∈ range K, (V a - G a) * (Nat.stirlingSecond (n+1) a : ℚ) + ∑ x ∈ Ico K X, ℓ x * (x : ℚ)^(n+1)
    have start : ∑ a ∈ Icc 1 (n+1), (Nat.stirlingSecond (n+1) a : ℚ) * V a =
        ∑ a ∈ range (n+2), (Nat.stirlingSecond (n+1) a : ℚ) * V a := by
      refine sum_subset (fun a ha => mem_range.mpr (by have := mem_Icc.mp ha; omega)) fun a ha ha' => ?_
      have : a = 0 := by rw [mem_range] at ha; rw [mem_Icc] at ha'; omega
      rw [this, Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul]
    have main : ∑ a ∈ range (n+2), (Nat.stirlingSecond (n+1) a : ℚ) * G a = ∑ x ∈ Ico K X, ℓ x * (x : ℚ)^(n+1) := by
      simp only [G, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← power_sum, mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have rest : ∑ a ∈ range (n+2), (Nat.stirlingSecond (n+1) a : ℚ) * (V a - G a) =
        ∑ a ∈ range K, (V a - G a) * (Nat.stirlingSecond (n+1) a : ℚ) := by
      have l : ∑ a ∈ range (n+2), (Nat.stirlingSecond (n+1) a : ℚ) * (V a - G a) =
          ∑ a ∈ range (max (n+2) K), (Nat.stirlingSecond (n+1) a : ℚ) * (V a - G a) := by
        refine sum_subset (range_subset_range.mpr (le_max_left _ _)) fun a _ ha => ?_
        rw [Nat.stirlingSecond_eq_zero_of_lt (by rw [mem_range] at ha; omega), Nat.cast_zero, zero_mul]
      have m : ∑ a ∈ range K, (V a - G a) * (Nat.stirlingSecond (n+1) a : ℚ) =
          ∑ a ∈ range (max (n+2) K), (V a - G a) * (Nat.stirlingSecond (n+1) a : ℚ) := by
        refine sum_subset (range_subset_range.mpr (le_max_right _ _)) fun a _ ha => ?_
        rw [h a (by rw [mem_range] at ha; omega), sub_self, zero_mul]
      rw [l, m]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [start, ← main, ← rest, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  · rw [add_apply, sum_apply, sum_apply,
      sum_eq_zero fun a ha => by
        rw [smul_apply, zero a x (lt_of_lt_of_le (mem_range.mp ha) hx), smul_zero], zero_add]
    by_cases hX : x < X
    · rw [sum_eq_single_of_mem x (mem_Ico.mpr ⟨hx, hX⟩) fun y _ ne => Finsupp.single_eq_of_ne ne.symm,
        Finsupp.single_eq_same]
    · rw [small x (not_lt.mp hX), mul_zero]
      refine sum_eq_zero fun y hy => Finsupp.single_eq_of_ne ?_
      have := mem_Ico.mp hy
      omega

end SignProjection.Spanning
