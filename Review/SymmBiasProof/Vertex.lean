module

public import Review.SymmBiasProof.Schur
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Adding one vertex to a symmetric matrix -/

noncomputable section
namespace FiniteMath.SymmBias
open Matrix Module

variable {K : Type*} [Field K] {n : ℕ}

/-- One more column outside the span. -/
theorem rank_snoc {l : Type*} [Finite l] (A : Matrix l (Fin n) K) (B : Matrix l (Fin (n+1)) K)
    (h : ∀ i j, B i j.castSucc = A i j)
    (hc : (fun i => B i (Fin.last n)) ∉ Submodule.span K (Set.range A.col)) :
    B.rank = A.rank + 1 := by
  have hr : Set.range B.col = insert (fun i => B i (Fin.last n)) (Set.range A.col) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, funext fun i => (h i j).symm⟩) j
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last n, rfl⟩
      · exact ⟨j.castSucc, funext fun i => h i j⟩
  have hv : (fun i => B i (Fin.last n)) ≠ 0 := fun h0 => hc (h0 ▸ Submodule.zero_mem _)
  rw [← finrank_span_range_col, hr, Submodule.span_insert, ← finrank_span_range_col, sup_comm]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (Set.range A.col))
    (Submodule.span K {fun i => B i (Fin.last n)})
  have hd : Submodule.span K (Set.range A.col) ⊓ Submodule.span K {fun i => B i (Fin.last n)} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hv).2 hc)
  rw [hd, finrank_bot, finrank_span_singleton hv, add_zero] at e
  exact e

/-- The symmetric matrix with one more row and column. -/
def adj (N : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (δ : K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun i j => (Fin.lastCases (Fin.lastCases δ c j)
    (fun i => Fin.lastCases (c i) (fun j => N i j) j) i : K)

@[simp] theorem adj_cc (N : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (δ : K) (i j : Fin n) :
    adj N c δ i.castSucc j.castSucc = N i j := by simp [adj]
@[simp] theorem adj_cl (N : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (δ : K) (i : Fin n) :
    adj N c δ i.castSucc (Fin.last n) = c i := by simp [adj]
@[simp] theorem adj_lc (N : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (δ : K) (j : Fin n) :
    adj N c δ (Fin.last n) j.castSucc = c j := by simp [adj]
@[simp] theorem adj_ll (N : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (δ : K) :
    adj N c δ (Fin.last n) (Fin.last n) = δ := by simp [adj]

theorem rank_le_adj (N : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (δ : K) :
    N.rank ≤ (adj N c δ).rank := by
  have : N = (adj N c δ).submatrix Fin.castSucc Fin.castSucc := by ext i j; simp
  conv_lhs => rw [this]
  exact rank_submatrix_le _ _ _

theorem rank_adj_out {N : Matrix (Fin n) (Fin n) K} (hN : ∀ i j, N i j = N j i) (c : Fin n → K)
    (δ : K) (hc : c ∉ Submodule.span K (Set.range N.col)) :
    (adj N c δ).rank = N.rank + 2 := by
  let C : Matrix (Fin (n+1)) (Fin n) K := Matrix.of fun i j => adj N c δ i j.castSucc
  have h1 : (adj N c δ).rank = C.rank + 1 := by
    refine rank_snoc C (adj N c δ) (fun _ _ => rfl) fun h => hc ?_
    have h' := Submodule.mem_map_of_mem (f := LinearMap.funLeft K K (Fin.castSucc : Fin n → Fin (n+1))) h
    rw [Submodule.map_span, ← Set.range_comp] at h'
    have e1 : (LinearMap.funLeft K K (Fin.castSucc : Fin n → Fin (n+1))) ∘ C.col = N.col := by
      funext j; funext i; exact adj_cc N c δ i j
    rw [e1] at h'
    convert h' using 1
    funext i; exact (adj_cl N c δ i).symm
  have h2 : C.rank = N.rank + 1 := by
    rw [← rank_transpose]
    refine rank_snoc N Cᵀ (fun i j => ?_) ?_
    · change adj N c δ j.castSucc i.castSucc = _
      rw [adj_cc, hN]
    · convert hc using 2
      funext i; exact adj_lc N c δ i
  omega

theorem rank_adj_unit {N : Matrix (Fin n) (Fin n) K} (hN : IsUnit N) (c : Fin n → K) (δ : K)
    (h : δ - c ⬝ᵥ (N⁻¹ *ᵥ c) ≠ 0) : (adj N c δ).rank = n + 1 := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  have he0 : ∀ i, e (Sum.inl i) = i.castSucc := fun i => Fin.ext rfl
  have he1 : ∀ i, e (Sum.inr i) = Fin.last n := fun i => Fin.ext (by simp [e])
  have hb : (adj N c δ).submatrix e e = fromBlocks N (Matrix.of fun i _ => c i)
      (Matrix.of fun _ j => c j) (Matrix.of fun _ _ => δ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [submatrix_apply, he0, he1, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, adj_cc, adj_cl, adj_lc, adj_ll, of_apply]
  rw [← rank_submatrix (adj N c δ) e e, hb, rank_schur _ _ _ _ hN, Fintype.card_fin]
  congr 1
  have : ((Matrix.of fun _ _ => δ : Matrix (Fin 1) (Fin 1) K) -
      (Matrix.of fun _ j => c j : Matrix (Fin 1) (Fin n) K) * N⁻¹ *
        (Matrix.of fun i _ => c i : Matrix (Fin n) (Fin 1) K)) =
      Matrix.diagonal fun _ => δ - c ⬝ᵥ (N⁻¹ *ᵥ c) := by
    ext i j
    have : i = j := Subsingleton.elim _ _
    subst this
    rw [diagonal_apply_eq, Matrix.sub_apply, Matrix.mul_assoc]
    rfl
  rw [this, rank_of_isUnit, Fintype.card_fin]
  rw [isUnit_iff_isUnit_det, det_diagonal]
  simpa using h

theorem isUnit_iff_rank {N : Matrix (Fin n) (Fin n) K} : IsUnit N ↔ N.rank = n := by
  constructor
  · intro h; rw [rank_of_isUnit _ h, Fintype.card_fin]
  · intro h
    have : LinearIndependent K N.col := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
        finrank_span_range_col, h]
    exact linearIndependent_col_iff_isUnit.1 this

end FiniteMath.SymmBias
