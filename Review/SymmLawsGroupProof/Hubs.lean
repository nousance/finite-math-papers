module

public import Review.SymmLawsLossProof.Final
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Hubs over a background with few classes, over any field

The inactive vertices carry classes `cl j : Option (Fin h)`; vertices without a class have zero rows in the
background. The background is `B` read through the classes, with `B` nonsingular. The `a` active vertices
have arbitrary entries. The sign `ε` is the transpose sign of the joins. -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {K : Type} [Field K]

theorem card_le_rank' {I J : Type} [Fintype I] [Fintype J] (M : Matrix I I K) (g : J → I)
    (hv : ∀ v : J → K, (∀ k, ∑ l, M (g k) (g l) * v l = 0) → v = 0) : Fintype.card J ≤ M.rank := by
  have e : M.submatrix g g = (Matrix.of fun k i => if g k = i then (1:K) else 0) * M *
      (Matrix.of fun i k => if g k = i then (1:K) else 0) := by
    ext k l
    simp [Matrix.mul_apply]
  have h1 : (M.submatrix g g).rank ≤ M.rank := by
    rw [e]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine le_trans (le_of_eq ?_) h1
  have hinj : Function.Injective (M.submatrix g g).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv'
    refine hv v fun k => ?_
    have := congrFun hv' k
    simpa [Matrix.mulVec, dotProduct] using this
  rw [← finrank_range_mulVecLin, LinearMap.finrank_range_of_inj (by rw [Matrix.coe_mulVecLin]; exact hinj)]
  simp

/-- Entries of the background. -/
def back {h : ℕ} (B : Matrix (Fin h) (Fin h) K) : Option (Fin h) → Option (Fin h) → K
  | some q, some r => B q r
  | _, _ => 0

/-- A matrix whose rows and columns are read through `h` classes and `a` single indices, entry zero for the
others, has rank at most `a + h`. -/
theorem rank_classes {I : Type} [Fintype I] {a : ℕ} (M : Matrix I I K) (cl : I → Option (Fin a))
    (M' : Matrix (Fin a) (Fin a) K) (h : ∀ i j, M i j = back M' (cl i) (cl j)) : M.rank ≤ a := by
  have e : M = (Matrix.of fun i (k : Fin a) => if cl i = some k then (1:K) else 0) *
      (Matrix.of fun (k : Fin a) j => back M' (some k) (cl j)) := by
    ext i j
    rw [Matrix.mul_apply, h]
    cases hi : cl i <;> cases hj : cl j <;> simp [back, hi, hj]
  rw [e]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))

variable {a h : ℕ} {J : Type} [Fintype J]

/-- The active vertices raise the rank by at most `2a`. -/
theorem hub_upper (M : Matrix (Fin a ⊕ J) (Fin a ⊕ J) K) (B : Matrix (Fin h) (Fin h) K) (cl : J → Option (Fin h))
    (hB : ∀ i j, M (.inr i) (.inr j) = back B (cl i) (cl j)) : M.rank ≤ 2*a + h := by
  have e : M = (Matrix.of fun (i : Fin a ⊕ J) (k : (Fin a ⊕ Fin a) ⊕ Fin h) =>
        match i, k with
        | .inl i, .inl (.inl k) => if i = k then (1:K) else 0
        | .inr i, .inl (.inr k) => M (.inr i) (.inl k)
        | .inr i, .inr q => if cl i = some q then 1 else 0
        | _, _ => 0) *
      (Matrix.of fun (k : (Fin a ⊕ Fin a) ⊕ Fin h) (j : Fin a ⊕ J) =>
        match k, j with
        | .inl (.inl k), j => M (.inl k) j
        | .inl (.inr k), .inl j => if k = j then 1 else 0
        | .inr q, .inr j => back B (some q) (cl j)
        | _, _ => 0) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases i with i | i <;> rcases j with j | j
    · simp
    · simp
    · simp
    · rw [hB]
      cases hi : cl i <;> cases hj : cl j <;> simp [back, hi, hj]
  rw [e]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp; omega

/-- The rank `2a + h` is attained when the differences of the join columns are nonsingular. -/
theorem hub_lower (M : Matrix (Fin a ⊕ J) (Fin a ⊕ J) K) (B : Matrix (Fin h) (Fin h) K) (cl : J → Option (Fin h))
    (hB : ∀ i j, M (.inr i) (.inr j) = back B (cl i) (cl j)) (hdet : B.det ≠ 0) (ε : K) (hε : ε ≠ 0)
    (hs : ∀ i j, M (.inr j) (.inl i) = ε * M (.inl i) (.inr j))
    (ρ : Fin h → J) (hρ : ∀ q, cl (ρ q) = some q) (e : Fin a → J)
    (hD : (Matrix.of fun i k => M (.inl i) (.inr (e k)) - (cl (e k)).elim 0 fun q => M (.inl i) (.inr (ρ q))).det ≠ 0) :
    2*a + h ≤ M.rank := by
  have := card_le_rank' (J := Fin a ⊕ (Fin h ⊕ Fin a)) M (Sum.elim .inl (.inr ∘ Sum.elim ρ e)) ?_
  · simp at this; omega
  intro v hv
  set u : Fin a → K := fun j => v (.inl j)
  set p : Fin h → K := fun q => v (.inr (.inl q))
  set w : Fin a → K := fun k => v (.inr (.inr k))
  set P : Fin h → K := fun q => p q + ∑ k, if cl (e k) = some q then w k else 0 with hP
  have cls : ∀ q, ∑ r, B q r * p r + ∑ k, back B (some q) (cl (e k)) * w k = ∑ r, B q r * P r := by
    intro q
    simp only [hP, mul_add, sum_add_distrib]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    cases cl (e k) <;> simp [back]
  have r2 : ∀ q, ε * ∑ j, M (.inl j) (.inr (ρ q)) * u j + ∑ r, B q r * P r = 0 := by
    intro q
    have := hv (.inr (.inl q))
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hB, hρ, hs] at this
    rw [← cls, mul_sum]
    simpa only [mul_assoc, back] using this
  have r3 : ∀ k, ε * ∑ j, M (.inl j) (.inr (e k)) * u j + (cl (e k)).elim 0 (fun q => ∑ r, B q r * P r) = 0 := by
    intro k
    have := hv (.inr (.inr k))
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hB, hρ, hs] at this
    rw [mul_sum]
    cases hk : cl (e k) with
    | none =>
      rw [hk] at this
      simpa [back, mul_assoc] using this
    | some q =>
      rw [hk] at this
      simp only [Option.elim]
      rw [← cls]
      simpa only [mul_assoc, back] using this
  have u0 : u = 0 := by
    refine eq_zero_of_vecMul_eq_zero hD ?_
    funext k
    have h2 := r3 k
    have h4 : ε * ∑ j, u j * (M (.inl j) (.inr (e k)) - (cl (e k)).elim 0 fun q => M (.inl j) (.inr (ρ q))) = 0 := by
      cases hk : cl (e k) with
      | none =>
        rw [hk] at h2
        simp only [Option.elim, sub_zero, add_zero] at h2 ⊢
        rw [← h2]; congr 1; exact sum_congr rfl fun j _ => mul_comm _ _
      | some q =>
        rw [hk] at h2
        have h1 := r2 q
        simp only [Option.elim] at h2 ⊢
        have h5 := sub_eq_zero.2 (h2.trans h1.symm)
        rw [add_sub_add_right_eq_sub, ← mul_sub, ← sum_sub_distrib] at h5
        rw [← h5]; congr 1; exact sum_congr rfl fun j _ => by ring
    exact (mul_eq_zero.1 h4).resolve_left hε
  have P0 : P = 0 := by
    refine eq_zero_of_mulVec_eq_zero hdet ?_
    funext q
    have := r2 q
    rw [u0] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have pw : ∀ q, p q = -∑ k, if cl (e k) = some q then w k else 0 := fun q =>
    eq_neg_of_add_eq_zero_left (congrFun P0 q)
  have w0 : w = 0 := by
    refine eq_zero_of_mulVec_eq_zero hD ?_
    funext i
    have := hv (.inl i)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at this
    have z : ∑ j, M (.inl i) (.inl j) * v (.inl j) = 0 := sum_eq_zero fun j _ => by
      rw [show v (.inl j) = 0 from congrFun u0 j, mul_zero]
    rw [z, zero_add] at this
    have e2 : ∑ q, M (.inl i) (.inr (ρ q)) * v (.inr (.inl q)) =
        -∑ k, ((cl (e k)).elim 0 fun q => M (.inl i) (.inr (ρ q))) * w k := by
      have : ∀ q, v (.inr (.inl q)) = -∑ k, if cl (e k) = some q then w k else 0 := pw
      simp only [this, mul_neg, sum_neg_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      cases cl (e k) <;> simp
    rw [e2] at this
    simp only [Matrix.mulVec, dotProduct, of_apply, Pi.zero_apply, sub_mul, sum_sub_distrib]
    have this' : -∑ k, ((cl (e k)).elim 0 fun q => M (.inl i) (.inr (ρ q))) * w k +
        ∑ k, M (.inl i) (.inr (e k)) * w k = 0 := this
    linear_combination this'
  have p0 : p = 0 := by funext q; rw [pw, w0]; simp
  funext k
  rcases k with j | q | k
  · exact congrFun u0 j
  · exact congrFun p0 q
  · exact congrFun w0 k

end FiniteMath.SymmLaws
