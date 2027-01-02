module

public import Review.SquaresRouteProof.Class
public import Review.SquaresSharpProof.Joint

@[expose] public section

/-! # Weighted guesses read off some columns -/

noncomputable section
namespace SquaresSh
open Finset SquaresAt SquaresRt
open scoped Classical

/-- Guesses read off the columns C, each with a weight ω, tested on the other columns together with the margins. -/
theorem weigh {n d : ℕ} {D : Type} (C : Finset (Fin n)) (S : (Fin n → Fin n → Bool) → Finset D) (g : D → (Fin n → Fin n → Bool) → (Fin n → Bool) → Prop) (ω : D → ℝ)
    (ω0 : ∀ z, 0 ≤ ω z) {p β : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (β0 : 0 ≤ β) {N : ℕ} (cS : ∀ c, #(S c) ≤ N)
    (hg : ∀ c, ∀ z ∈ S c, ∀ e : Fin n → ℕ, (∑ y : {k // k ∉ C} → Fin n → Bool, (if (∀ k, #{i | y k i = true} = d ∧ g z c (y k)) ∧ ∀ i, #{k | y k i = true} = e i then ∏ k, wt p (y k) else 0)) * ω z ≤ β) :
    ∑ c : Fin n → Fin n → Bool, (if (∀ k, #{i | c k i = true} = d) ∧ ∀ i, #{k | c k i = true} = d then ∏ k, wt p (c k) else 0) *
      ∑ z ∈ S (fun k => if k ∈ C then c k else fun _ => false), (if ∀ k ∉ C, g z (fun k => if k ∈ C then c k else fun _ => false) (c k) then ω z else 0) ≤ N * β := by
  let e := Equiv.piEquivPiSubtypeProd (fun k : Fin n => k ∈ C) (fun _ => Fin n → Bool)
  let cut : (Fin n → Fin n → Bool) → (Fin n → Fin n → Bool) := fun c k => if k ∈ C then c k else fun _ => false
  let ext : ({k // k ∈ C} → Fin n → Bool) → (Fin n → Fin n → Bool) := fun x k => if h : k ∈ C then x ⟨k, h⟩ else fun _ => false
  have ce : ∀ x y, cut (e.symm (x, y)) = ext x := by
    intro x y; funext k
    simp only [cut, ext, e, Equiv.piEquivPiSubtypeProd]
    by_cases h : k ∈ C <;> simp [h]
  have e1 : ∀ x y (k : {k // k ∈ C}), e.symm (x, y) k = x k := fun x y k => by simp [e, Equiv.piEquivPiSubtypeProd, k.2]
  have e2 : ∀ x y (k : {k // k ∉ C}), e.symm (x, y) k = y k := fun x y k => by simp [e, Equiv.piEquivPiSubtypeProd, k.2]
  let ex : ({k // k ∈ C} → Fin n → Bool) → Fin n → ℕ := fun x i => d - #{k | x k i = true}
  let Y : D → ({k // k ∈ C} → Fin n → Bool) → ({k // k ∉ C} → Fin n → Bool) → ℝ := fun z x y =>
    if (∀ k, #{i | y k i = true} = d ∧ g z (ext x) (y k)) ∧ ∀ i, #{k | y k i = true} = ex x i then ∏ k, wt p (y k) else 0
  have y0 : ∀ y : {k // k ∉ C} → Fin n → Bool, 0 ≤ ∏ k, wt p (y k) := fun y => prod_nonneg fun k _ => wt_nonneg p0 p1 _
  have x0 : ∀ x : {k // k ∈ C} → Fin n → Bool, 0 ≤ ∏ k, wt p (x k) := fun y => prod_nonneg fun k _ => wt_nonneg p0 p1 _
  have Y0 : ∀ z x y, 0 ≤ Y z x y := fun z x y => by simp only [Y]; split_ifs; exacts [y0 y, le_rfl]
  have pt : ∀ (x : {k // k ∈ C} → Fin n → Bool) (y : {k // k ∉ C} → Fin n → Bool),
      (if (∀ k, #{i | e.symm (x, y) k i = true} = d) ∧ ∀ i, #{k | e.symm (x, y) k i = true} = d then ∏ k, wt p (e.symm (x, y) k) else 0) *
        ∑ z ∈ S (cut (e.symm (x, y))), (if ∀ k ∉ C, g z (cut (e.symm (x, y))) (e.symm (x, y) k) then ω z else 0) ≤
      (∏ k, wt p (x k)) * ∑ z ∈ S (ext x), Y z x y * ω z := by
    intro x y
    have pr : ∏ k, wt p (e.symm (x, y) k) = (∏ k, wt p (x k)) * ∏ k, wt p (y k) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => k ∈ C)]
      congr 1
      · exact prod_congr (by ext; simp) fun k _ => by rw [e1]
      · exact prod_congr (by ext; simp) fun k _ => by rw [e2]
    rw [ce]
    split_ifs with h
    · rw [pr, mul_assoc, mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (x0 x)
      split_ifs with h2
      · refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (ω0 z)
        refine (ite_eq_left ⟨fun k => ⟨by have := h.1 k; rwa [e2] at this, by have := h2 k k.2; rwa [e2] at this⟩, fun i => ?_⟩).symm
        have h3 := h.2 i
        have h4 : #{k | e.symm (x, y) k i = true} = #{k | x k i = true} + #{k | y k i = true} := by
          rw [card_filter, ← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ C), card_filter, card_filter]
          congr 1
          · exact sum_congr (by ext; simp) fun k _ => by rw [e1]
          · exact sum_congr (by ext; simp) fun k _ => by rw [e2]
        show _ = d - #{k | x k i = true}
        omega
      · rw [mul_zero]; exact mul_nonneg (Y0 _ _ _) (ω0 z)
    · rw [zero_mul]; exact mul_nonneg (x0 x) (sum_nonneg fun z _ => mul_nonneg (Y0 _ _ _) (ω0 z))
  have one : ∑ x : {k // k ∈ C} → Fin n → Bool, ∏ k, wt p (x k) = 1 := by
    have h := (Finset.prod_univ_sum (fun _ : {k // k ∈ C} => (univ : Finset (Fin n → Bool))) (fun _ y => wt p y)).symm
    rw [Fintype.piFinset_univ] at h
    rw [h]; simp only [wt_sum, prod_const_one]
  calc _ = ∑ r : ({k // k ∈ C} → Fin n → Bool) × ({k // k ∉ C} → Fin n → Bool),
        (if (∀ k, #{i | e.symm r k i = true} = d) ∧ ∀ i, #{k | e.symm r k i = true} = d then ∏ k, wt p (e.symm r k) else 0) *
          ∑ z ∈ S (cut (e.symm r)), (if ∀ k ∉ C, g z (cut (e.symm r)) (e.symm r k) then ω z else 0) :=
        (e.symm.sum_comp fun c => (if (∀ k, #{i | c k i = true} = d) ∧ ∀ i, #{k | c k i = true} = d then ∏ k, wt p (c k) else 0) *
          ∑ z ∈ S (cut c), (if ∀ k ∉ C, g z (cut c) (c k) then ω z else 0)).symm
    _ ≤ ∑ x : {k // k ∈ C} → Fin n → Bool, ∑ y : {k // k ∉ C} → Fin n → Bool, (∏ k, wt p (x k)) * ∑ z ∈ S (ext x), Y z x y * ω z := by
        rw [Fintype.sum_prod_type]; exact sum_le_sum fun x _ => sum_le_sum fun y _ => pt x y
    _ ≤ ∑ x : {k // k ∈ C} → Fin n → Bool, (∏ k, wt p (x k)) * (N * β) := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sum, sum_comm]
        refine mul_le_mul_of_nonneg_left ?_ (x0 x)
        calc _ ≤ ∑ _z ∈ S (ext x), β := by
              refine sum_le_sum fun z hz => ?_
              rw [← sum_mul]; exact hg (ext x) z hz (ex x)
          _ = #(S (ext x)) * β := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cS _) β0
    _ = _ := by rw [← sum_mul, one, one_mul]

end SquaresSh
