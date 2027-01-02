module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! Concentration of a function of independent draws from its possible decreases. -/

noncomputable section
namespace BallsTilt
open Finset
open scoped Classical

variable {Z : Type} [Fintype Z]

/-- The mean of F for independent draws with the weights u. -/
def ex {n : ℕ} (u : Fin n → Z → ℝ) (F : (Fin n → Z) → ℝ) : ℝ := ∑ x, (∏ j, u j (x j)) * F x

structure Law {n : ℕ} (u : Fin n → Z → ℝ) : Prop where
  nonneg : ∀ j z, 0 ≤ u j z
  one : ∀ j, ∑ z, u j z = 1

lemma ex_succ {n : ℕ} (u : Fin (n + 1) → Z → ℝ) (F : (Fin (n + 1) → Z) → ℝ) :
    ex u F = ∑ z, u 0 z * ex (fun j => u j.succ) (fun x => F (Fin.cons z x)) := by
  unfold ex
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Z).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]; ring

variable {n : ℕ} {u : Fin n → Z → ℝ}

lemma ex_add (F H : (Fin n → Z) → ℝ) : ex u (fun x => F x + H x) = ex u F + ex u H := by
  unfold ex; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
lemma ex_mul (c : ℝ) (F : (Fin n → Z) → ℝ) : ex u (fun x => c * F x) = c * ex u F := by
  unfold ex; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
lemma ex_mono (h : Law u) {F H : (Fin n → Z) → ℝ} (hFH : ∀ x, (∀ j, 0 < u j (x j)) → F x ≤ H x) : ex u F ≤ ex u H := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : ∀ j, 0 < u j (x j)
  · exact mul_le_mul_of_nonneg_left (hFH x hx) (prod_nonneg fun j _ => h.nonneg _ _)
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    rw [prod_eq_zero (mem_univ j) (le_antisymm hj (h.nonneg _ _))]; simp
lemma ex_sum {ι : Type} (s : Finset ι) (F : ι → (Fin n → Z) → ℝ) : ex u (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, ex u (F i) := by
  unfold ex; rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [mul_sum]
lemma ex_one (h : Law u) : ex u (fun _ => 1) = 1 := by
  unfold ex; simp only [mul_one]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  exact prod_eq_one fun j _ => h.one j
lemma ex_const (h : Law u) (c : ℝ) : ex u (fun _ => c) = c := by
  have := ex_mul (u := u) c fun _ => 1
  rw [ex_one h, mul_one] at this; simpa using this
lemma ex_nonneg (h : Law u) {F : (Fin n → Z) → ℝ} (hF : ∀ x, 0 ≤ F x) : 0 ≤ ex u F :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun j _ => h.nonneg _ _) (hF x)

lemma ex_sq (h : Law u) (F : (Fin n → Z) → ℝ) : ex u F ^ 2 ≤ ex u (fun x => F x ^ 2) := by
  have h1 := ex_nonneg h (F := fun x => (F x - ex u F) ^ 2) fun x => sq_nonneg _
  have e : ∀ m : ℝ, ex u (fun x => (F x - m) ^ 2) = ex u (fun x => F x ^ 2) + (-(2 * m) * ex u F + m ^ 2) := by
    intro m
    rw [show (fun x => (F x - m) ^ 2) = fun x => F x ^ 2 + (-(2 * m) * F x + m ^ 2) from funext fun x => by ring, ex_add, ex_add,
      ex_mul, ex_const h]
  rw [e] at h1
  linarith

/-- The variance is at most the sum of the mean squared distances to functions F j that do not
depend on the draw j. -/
theorem variance : ∀ {n : ℕ} {u : Fin n → Z → ℝ}, Law u → ∀ (F : (Fin n → Z) → ℝ) (E : Fin n → (Fin n → Z) → ℝ),
    (∀ j x z, E j (Function.update x j z) = E j x) →
      ex u (fun x => F x ^ 2) - ex u F ^ 2 ≤ ∑ j, ex u (fun x => (F x - E j x) ^ 2)
  | 0, u, _, F, E, _ => by
    unfold ex; simp
  | n + 1, u, h, F, E, hE => by
    have h' : Law fun j : Fin n => u j.succ := ⟨fun j => h.nonneg _, fun j => h.one _⟩
    have a1 : ∀ z, ex (fun j => u j.succ) (fun x => F (Fin.cons z x) ^ 2) - ex (fun j => u j.succ) (fun x => F (Fin.cons z x)) ^ 2 ≤
        ∑ j : Fin n, ex (fun j => u j.succ) (fun x => (F (Fin.cons z x) - E j.succ (Fin.cons z x)) ^ 2) := fun z =>
      variance h' (fun x => F (Fin.cons z x)) (fun j x => E j.succ (Fin.cons z x)) fun j x y => by
        rw [← hE j.succ (Fin.cons z x) y, Fin.cons_update]
    obtain ⟨g, hg⟩ : ∃ g : Z → ℝ, g = fun z => ex (fun j => u j.succ) (fun x => F (Fin.cons z x)) := ⟨_, rfl⟩
    have a2 := sum_le_sum fun z (_ : z ∈ univ) => mul_le_mul_of_nonneg_left (a1 z) (h.nonneg 0 z)
    simp only [mul_sub, sum_sub_distrib, mul_sum] at a2
    rw [← ex_succ u (fun x => F x ^ 2), sum_comm] at a2
    have a3 : ∀ j : Fin n, ∑ z, u 0 z * ex (fun j => u j.succ) (fun x => (F (Fin.cons z x) - E j.succ (Fin.cons z x)) ^ 2) =
        ex u (fun x => (F x - E j.succ x) ^ 2) := fun j => (ex_succ u fun x => (F x - E j.succ x) ^ 2).symm
    simp only [a3] at a2
    -- the first draw
    have a4 : ∑ z, u 0 z * g z ^ 2 - ex u F ^ 2 ≤ ex u (fun x => (F x - E 0 x) ^ 2) := by
      have e0 : ∀ z z' x, E 0 (Fin.cons z x) = E 0 (Fin.cons z' x) := by
        intro z z' x
        have := hE 0 (Fin.cons z' x) z
        rwa [Fin.update_cons_zero] at this
      rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z0⟩⟩
      · have := h.one 0; simp at this
      obtain ⟨c, hc⟩ : ∃ c, c = ex (fun j => u j.succ) (fun x => E 0 (Fin.cons z0 x)) := ⟨_, rfl⟩
      have b1 : ∀ z, (g z - c) ^ 2 ≤ ex (fun j => u j.succ) (fun x => (F (Fin.cons z x) - E 0 (Fin.cons z x)) ^ 2) := by
        intro z
        have : g z - c = ex (fun j => u j.succ) (fun x => F (Fin.cons z x) - E 0 (Fin.cons z x)) := by
          have e1 := ex_add (u := fun j : Fin n => u j.succ) (fun x => F (Fin.cons z x)) (fun x => (-1) * E 0 (Fin.cons z0 x))
          rw [ex_mul, ← hc] at e1
          rw [hg, show ex (fun j => u j.succ) (fun x => F (Fin.cons z x)) - c = ex (fun j => u j.succ) (fun x => F (Fin.cons z x)) + -1 * c by ring, ← e1]
          congr 1; funext x; rw [e0 z z0]; ring
        rw [this]; exact ex_sq h' _
      rw [ex_succ u fun x => (F x - E 0 x) ^ 2]
      refine le_trans ?_ (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (b1 z) (h.nonneg 0 z))
      have e2 : ex u F = ∑ z, u 0 z * g z := by rw [ex_succ, hg]
      have e3 : ∑ z, u 0 z * (g z - c) ^ 2 = ∑ z, u 0 z * g z ^ 2 - 2 * c * ex u F + c ^ 2 := by
        have : ∀ z, u 0 z * (g z - c) ^ 2 = u 0 z * g z ^ 2 - 2 * c * (u 0 z * g z) + c ^ 2 * u 0 z := fun z => by ring
        simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.one 0, ← e2]; ring
      rw [e3]; nlinarith [sq_nonneg (ex u F - c)]
    rw [Fin.sum_univ_succ]
    have a5 : ∑ z, u 0 z * ex (fun j => u j.succ) (fun x => F (Fin.cons z x)) ^ 2 = ∑ z, u 0 z * g z ^ 2 := by rw [hg]
    rw [a5] at a2
    linarith

/-- One halving step for the exponential moments. -/
lemma halve (h : Law u) {D : (Fin n → Z) → ℝ} {M : Fin n → (Fin n → Z) → ℝ}
    (hM : ∀ j x z, M j (Function.update x j z) = M j x) (hD : ∀ x, (∀ j, 0 < u j (x j)) → ∀ j, M j x ≤ D x) {V : ℝ}
    (hV : ∀ x, (∀ j, 0 < u j (x j)) → ∑ j, (D x - M j x) ^ 2 ≤ V) {t : ℝ} (ht : t ^ 2 * V ≤ 1 / 2) :
    ex u (fun x => Real.exp (t * D x)) ≤ Real.exp (2 * (t ^ 2 * V)) * ex u (fun x => Real.exp (t / 2 * D x)) ^ 2 := by
  have v := variance h (fun x => Real.exp (t / 2 * D x)) (fun j x => Real.exp (t / 2 * M j x)) fun j x z => by rw [hM]
  have e1 : ∀ x, Real.exp (t / 2 * D x) ^ 2 = Real.exp (t * D x) := fun x => by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  simp only [e1] at v
  have key : ∑ j, ex u (fun x => (Real.exp (t / 2 * D x) - Real.exp (t / 2 * M j x)) ^ 2) ≤ t ^ 2 * V * ex u (fun x => Real.exp (t * D x)) := by
    rw [← ex_sum, ← ex_mul]
    refine ex_mono h fun x hx => ?_
    have hVx := hV x hx
    have one : ∀ j, (Real.exp (t / 2 * D x) - Real.exp (t / 2 * M j x)) ^ 2 ≤ t ^ 2 * (D x - M j x) ^ 2 * Real.exp (t * D x) := by
      intro j
      obtain ⟨y, hy⟩ : ∃ y, y = t / 2 * (M j x - D x) := ⟨_, rfl⟩
      have hy1 : |y| ≤ 1 := by
        have : (D x - M j x) ^ 2 ≤ V := (single_le_sum (f := fun j => (D x - M j x) ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)).trans hVx
        have : y ^ 2 ≤ 1 := by
          rw [hy]
          have := mul_le_mul_of_nonneg_left this (sq_nonneg t)
          nlinarith
        exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      have e2 : Real.exp (t / 2 * M j x) = Real.exp (t / 2 * D x) * Real.exp y := by rw [← Real.exp_add]; congr 1; rw [hy]; ring
      have e3 : (Real.exp (t / 2 * D x) - Real.exp (t / 2 * M j x)) ^ 2 = Real.exp (t * D x) * (Real.exp y - 1) ^ 2 := by
        rw [e2, ← e1]; ring
      have h3 : |Real.exp y - 1| ≤ 2 * |y| := Real.abs_exp_sub_one_le hy1
      have h4 : (Real.exp y - 1) ^ 2 ≤ (2 * |y|) ^ 2 := by rw [← sq_abs (Real.exp y - 1)]; gcongr
      have h5 : (2 * |y|) ^ 2 = t ^ 2 * (D x - M j x) ^ 2 := by rw [mul_pow, sq_abs, hy]; ring
      rw [e3, mul_comm]
      rw [h5] at h4
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    refine (sum_le_sum fun j _ => one j).trans ?_
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVx (sq_nonneg t)) (Real.exp_pos _).le
  obtain ⟨a, ha⟩ : ∃ a, a = ex u (fun x => Real.exp (t * D x)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ex u (fun x => Real.exp (t / 2 * D x)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = t ^ 2 * V := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ ex_nonneg h fun x => (Real.exp_pos _).le
  have b0 : 0 ≤ b := hb ▸ sq_nonneg _
  rw [← ha, ← hb] at v; rw [← ha, ← hy] at key
  rw [← ha, ← hb, ← hy]
  rw [← hy] at ht
  have h6 : a * (1 - y) ≤ b := by linarith
  by_cases y0 : 0 ≤ y
  · have h7 := Real.add_one_le_exp (2 * y)
    have h8 : 1 ≤ (1 - y) * Real.exp (2 * y) := by nlinarith
    have h9 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (2 * y)).le
    nlinarith
  · -- V is negative: there are no draws at all
    push Not at y0
    exfalso
    have hV0 : V < 0 := by by_contra h1; push Not at h1; nlinarith [mul_nonneg (sq_nonneg t) h1]
    have : ex u (fun _ => (1 : ℝ)) ≤ ex u (fun _ => 0) := ex_mono h fun x hx => absurd (sum_nonneg fun j _ => sq_nonneg (D x - M j x)) (not_le.2 ((hV x hx).trans_lt hV0))
    rw [ex_const h, ex_const h] at this
    linarith

end BallsTilt
