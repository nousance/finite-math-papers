module

public import Review.SymmBlockProof.Arrays

@[expose] public section

/-! # The two-array bound, conclusion -/

noncomputable section
namespace FiniteMath.SymmBlock
open Finset Module Matrix
open scoped Classical

variable {v h w : ℕ}

abbrev Bits (v h : ℕ) := (Fin v × Fin h) ⊕ (Fin h × Fin v)

def left (x : Bits v h → Bool) : Fin v → Fin h → Bool := fun i j => x (Sum.inl (i, j))
def right (x : Bits v h → Bool) : Fin h → Fin v → Bool := fun i j => x (Sum.inr (i, j))

private def allowed (a b c : ℚ) : Finset (Bool × Bool) :=
  univ.filter fun x =>
    let t := a * (if x.1 then 1 else 0) + b * (if x.2 then 1 else 0) + c
    t = 0 ∨ t = 1

/-- Two signed bits have three possible sums. A translate of {0, 1}
can therefore accept at most three of the four input pairs. -/
private theorem allowed_le {a b : ℚ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (c : ℚ) :
    (allowed a b c).card ≤ 3 := by
  have sub : allowed a b c ⊂ univ := by
    refine ⟨subset_univ _, fun h => ?_⟩
    have h₀ := h (mem_univ (false, false))
    have h₁ := h (mem_univ (false, true))
    have h₂ := h (mem_univ (true, false))
    have h₃ := h (mem_univ (true, true))
    simp [allowed] at h₀ h₁ h₂ h₃
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases h₀ with rfl | rfl <;> norm_num at *
  have h := card_lt_card sub
  simpa [Fintype.card_bool, Nat.lt_succ_iff] using h

/-- One candidate for the residual: the inputs for which the square is binary. -/
theorem one_square (P : Matrix (Fin h) (Fin v) ℚ) (Q : Matrix (Fin v) (Fin h) ℚ)
    (H : Matrix (Fin v) (Fin v) ℚ) (p : Fin w → Fin h) (j : Fin w → Fin v)
    (q : Fin w → Fin h) (i : Fin w → Fin v)
    (pj : Function.Injective p) (jj : Function.Injective j) (qj : Function.Injective q)
    (ij : Function.Injective i)
    (hP : ∀ k, P (p k) (j k) = 1 ∨ P (p k) (j k) = -1) (hP0 : ∀ k a, a ≠ p k → P a (j k) = 0)
    (hQ : ∀ k, Q (i k) (q k) = 1 ∨ Q (i k) (q k) = -1) (hQ0 : ∀ k a, a ≠ q k → Q (i k) a = 0) :
    ((univ : Finset (Bits v h → Bool)).filter fun x => ∀ a b : Fin w,
      (arr (left x) * P + Q * arr (right x) + H) (i a) (j b) = 0 ∨
      (arr (left x) * P + Q * arr (right x) + H) (i a) (j b) = 1).card ≤
      2^(2*(v*h) - 2*w^2) * 3^(w^2) := by
  let u : (Fin w × Fin w) ⊕ (Fin w × Fin w) → Bits v h :=
    Sum.elim (fun k => Sum.inl (i k.1, p k.2)) (fun k => Sum.inr (q k.1, j k.2))
  have uinj : Function.Injective u := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) e
    · simp only [u, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at e
      rw [ij e.1, pj e.2]
    · simp [u] at e
    · simp [u] at e
    · simp only [u, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq] at e
      rw [qj e.1, jj e.2]
  let R : Finset (Bits v h) := univ.image u
  have hR : R.card = 2*w^2 := by
    rw [card_image_of_injective _ uinj, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  -- Each square position consumes a different pair of bits, by uinj.
  let T (k : Fin w × Fin w) :=
    allowed (P (p k.2) (j k.2)) (Q (i k.1) (q k.1)) (H (i k.1) (j k.2))
  have count : (Fintype.piFinset T).card ≤ 3^(w^2) := by
    rw [Fintype.card_piFinset]
    calc ∏ k, (T k).card ≤ ∏ _k : Fin w × Fin w, 3 :=
           prod_le_prod fun k _ => allowed_le (hP k.2) (hQ k.1) _
      _ = _ := by rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have eP : ∀ (x : Bits v h → Bool) (a b : Fin w), (arr (left x) * P) (i a) (j b) =
      P (p b) (j b) * (if x (u (Sum.inl (a, b))) then 1 else 0) := by
    intro x a b
    rw [Matrix.mul_apply, sum_eq_single (p b)]
    · rw [mul_comm]; rfl
    · intro k _ hk; rw [hP0 b k hk, mul_zero]
    · intro hk; exact absurd (mem_univ _) hk
  have eQ : ∀ (x : Bits v h → Bool) (a b : Fin w), (Q * arr (right x)) (i a) (j b) =
      Q (i a) (q a) * (if x (u (Sum.inr (a, b))) then 1 else 0) := by
    intro x a b
    rw [Matrix.mul_apply, sum_eq_single (q a)]
    · rfl
    · intro k _ hk; rw [hQ0 a k hk, zero_mul]
    · intro hk; exact absurd (mem_univ _) hk
  have main := freeze R ((univ : Finset (Bits v h → Bool)).filter fun x => ∀ a b : Fin w,
      (arr (left x) * P + Q * arr (right x) + H) (i a) (j b) = 0 ∨
      (arr (left x) * P + Q * arr (right x) + H) (i a) (j b) = 1) (3^(w^2)) (by
    intro a
    refine le_trans ?_ count
    refine card_le_card_of_injOn (fun x k => (x (u (Sum.inl k)), x (u (Sum.inr k)))) ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      refine Fintype.mem_piFinset.2 fun k => ?_
      have := hx.1 k.1 k.2
      rw [Matrix.add_apply, Matrix.add_apply, eP, eQ] at this
      simpa [T, allowed] using this
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter] at hx hy
      funext i
      by_cases hi : i ∈ R
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hi
        rcases j with j | j
        · exact congrArg Prod.fst (congrFun hxy j)
        · exact congrArg Prod.snd (congrFun hxy j)
      · exact congrFun (hx.2.trans hy.2.symm) ⟨i, hi⟩)
  have cB : Fintype.card (Bits v h) = 2*(v*h) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  rw [cB, hR] at main
  exact main

theorem rank_add_ge {l k : Type*} [Finite l] [Fintype k] (X Y : Matrix l k ℚ) :
    (X.rank:ℝ) ≤ Y.rank + (X-Y).rank := by
  have := rank_add_le Y (X-Y)
  rw [add_sub_cancel] at this
  exact_mod_cast this

/-- The last arithmetic. -/
theorem array_arith {v b z w r : ℝ} (hv : 1 ≤ v) (hz : 0 ≤ z)
    (hr : r = 3*b + 92*z/v) (hw : v - 2*b - 46*z/v ≤ w)
    (hs : w^2 ≤ 5/2*z + 20*(v*r)) : v^2 ≤ 64*v*b + 2048*z := by
  have v0 : 0 < v := by linarith
  have e1 : v*(z/v) = z := by field_simp
  have e2 : v*r = 3*v*b + 92*z := by rw [hr, mul_div_assoc]; linear_combination 92*e1
  rw [e2] at hs
  rw [show 46*z/v = 46*(z/v) by ring] at hw
  have lower := mul_le_mul_of_nonneg_left hw v0.le
  linarith [sq_nonneg (w - v)]

end FiniteMath.SymmBlock
