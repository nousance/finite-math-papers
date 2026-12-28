module

public import Review.SymmCountStructureProof.Structure

@[expose] public section

/-! # Binary points in a subspace, and the dimensions in the encoding -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset Module
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ}

/-- Binary points with all differences in `W` number at most `2 ^ dim W`. -/
theorem binary_le {β : Type} (W : Submodule K (Fin s → K)) (S : Finset β) (f : β → Fin s → K)
    (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (h01 : ∀ a ∈ S, ∀ i, f a i = 0 ∨ f a i = 1)
    (hW : ∀ a ∈ S, ∀ b ∈ S, f a - f b ∈ W) : S.card ≤ 2 ^ finrank K W := by
  have r := rankFn W
  obtain ⟨X, -, h1, h2, -, -⟩ := extend (lrank W) r ∅ ∅ (by simp [r.empty]) (by simp [r.empty])
  rw [empty_union] at h2
  have hX : X.card = finrank K W := by rw [← lrank_univ, ← h1]; simp
  calc S.card ≤ (univ : Finset (↥X → Bool)).card := by
        refine card_le_card_of_injOn (fun a i => decide (f a i = 1)) (fun _ _ => mem_univ _) ?_
        intro a ha b hb hab
        refine hf a ha b hb (sub_eq_zero.1 (eq_zero_of_full W X h2 _ (hW a ha b hb) ?_))
        intro i hi
        have := congrFun hab ⟨i, hi⟩
        simp only [decide_eq_decide] at this
        rw [Pi.sub_apply, sub_eq_zero]
        rcases h01 a ha i with h | h <;> rcases h01 b hb i with h' | h' <;>
          simp_all
    _ = 2 ^ finrank K W := by simp [hX]

/-- The rank of the rows of `Λ` in `X`. -/
def rowsRank (Λ : Matrix (Fin s) (Fin d) K) (X : Finset (Fin s)) : ℕ :=
  (Λ.submatrix (fun i : X => i.1) id).rank

theorem rowsRank_eq (Λ : Matrix (Fin s) (Fin d) K) (X : Finset (Fin s)) :
    rowsRank Λ X = lrank (LinearMap.range Λ.mulVecLin) X := by
  have h : LinearMap.range (Λ.submatrix (fun i : X => i.1) id).mulVecLin =
      LinearMap.range (restrict (LinearMap.range Λ.mulVecLin) X) := by
    ext v
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨μ, rfl⟩
      exact ⟨⟨Λ.mulVec μ, μ, rfl⟩, rfl⟩
    · rintro ⟨⟨_, μ, rfl⟩, rfl⟩
      exact ⟨μ, rfl⟩
  rw [lrank_eq, rowsRank, ← Matrix.finrank_range_mulVecLin, h]

theorem rowsRank_union (Λ : Matrix (Fin s) (Fin d) K) (X Y : Finset (Fin s)) :
    rowsRank Λ (X ∪ Y) ≤ rowsRank Λ X + rowsRank Λ Y := by
  simp only [rowsRank_eq]; exact (rankFn _).union_le X Y

theorem rowsRank_le_card (Λ : Matrix (Fin s) (Fin d) K) (X : Finset (Fin s)) :
    rowsRank Λ X ≤ X.card := by
  rw [rowsRank_eq]; exact (rankFn _).le_card X

theorem rowsRank_le (Λ : Matrix (Fin s) (Fin d) K) (X : Finset (Fin s)) :
    rowsRank Λ X ≤ d := by
  have h := Matrix.rank_le_card_width (Λ.submatrix (fun i : X => i.1) id)
  rw [Fintype.card_fin] at h
  exact h

/-- Keep the coordinates in `G`, set the others to zero. -/
def cut (K : Type) [Field K] {s : ℕ} (G : Finset (Fin s)) : (Fin s → K) →ₗ[K] (Fin s → K) where
  toFun v i := if i ∈ G then v i else 0
  map_add' a b := by ext i; by_cases h : i ∈ G <;> simp [h]
  map_smul' c a := by ext i; by_cases h : i ∈ G <;> simp [h]

/-- Extension by zero. -/
def extend0 (K : Type) [Field K] {s : ℕ} (G : Finset (Fin s)) : (G → K) →ₗ[K] (Fin s → K) where
  toFun v i := if h : i ∈ G then v ⟨i, h⟩ else 0
  map_add' a b := by ext i; by_cases h : i ∈ G <;> simp [h]
  map_smul' c a := by ext i; by_cases h : i ∈ G <;> simp [h]

/-- Coefficient vectors on `X` that annihilate the rows of `Λ`. -/
def annih (Λ : Matrix (Fin s) (Fin d) K) (X : Finset (Fin s)) : Submodule K (Fin s → K) where
  carrier := {α | (∀ i ∉ X, α i = 0) ∧ Matrix.vecMul α Λ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun i hi => by simp [ha i hi, hb i hi], by rw [Matrix.add_vecMul, ha', hb', add_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨fun i hi => by simp [ha i hi], by rw [Matrix.smul_vecMul, ha', smul_zero]⟩

theorem annih_finrank (Λ : Matrix (Fin s) (Fin d) K) (X : Finset (Fin s)) :
    finrank K (annih Λ X) + rowsRank Λ X ≤ X.card := by
  let R := (Λ.submatrix (fun i : X => i.1) id).transpose
  have h := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, finrank_pi, Fintype.card_coe] at h
  have hle : finrank K (annih Λ X) ≤ finrank K (LinearMap.ker R.mulVecLin) := by
    let f : annih Λ X →ₗ[K] LinearMap.ker R.mulVecLin :=
      LinearMap.codRestrict _ ((LinearMap.funLeft K K (fun i : X => i.1)).comp (annih Λ X).subtype)
        (by
          rintro ⟨α, h0, hα⟩
          ext j
          have := congrFun hα j
          change ∑ i : X, Λ i.1 j * α i.1 = 0
          rw [Finset.sum_coe_sort X (fun i => Λ i j * α i), Finset.sum_subset (subset_univ X)
            (fun i _ hi => by rw [h0 i hi, mul_zero])]
          simpa [Matrix.vecMul, dotProduct, mul_comm] using this)
    refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
    rintro ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ hab
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ X
    · exact congrFun (congrArg Subtype.val hab) ⟨i, hi⟩
    · exact (ha i hi).trans (hb i hi).symm
  have e : rowsRank Λ X = (Λ.submatrix (fun i : X => i.1) id).rank := rfl
  omega

/-- The space of differences of the rows in step (ii-a), and its dimension. -/
def rowDifferences (M : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (X G : Finset (Fin s)) : Submodule K (Fin s → K) :=
  (annih Λ₂ X).map ((cut K G).comp M.vecMulLinear) ⊔
    (LinearMap.range Λ₁.mulVecLin).map (cut K G)

theorem rowDifferences_finrank (M : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (X G : Finset (Fin s)) :
    finrank K (rowDifferences M Λ₁ Λ₂ X G) + rowsRank Λ₂ X ≤ X.card + rowsRank Λ₁ G := by
  have h1 := Submodule.finrank_add_le_finrank_add_finrank
    ((annih Λ₂ X).map ((cut K G).comp M.vecMulLinear)) ((LinearMap.range Λ₁.mulVecLin).map (cut K G))
  have h2 := Submodule.finrank_map_le ((cut K G).comp M.vecMulLinear) (annih Λ₂ X)
  have h3 : finrank K ↥((LinearMap.range Λ₁.mulVecLin).map (cut K G)) ≤ rowsRank Λ₁ G := by
    rw [rowsRank_eq, lrank_eq]
    have : (LinearMap.range Λ₁.mulVecLin).map (cut K G) =
        (LinearMap.range (restrict (LinearMap.range Λ₁.mulVecLin) G)).map (extend0 K G) := by
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨⟨w, hw⟩, rfl⟩, by ext i; simp [extend0, cut, restrict, LinearMap.funLeft]⟩
      · rintro ⟨_, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
        exact ⟨w, hw, by ext i; simp [extend0, cut, restrict, LinearMap.funLeft]⟩
    rw [this]
    exact Submodule.finrank_map_le _ _
  have h4 := annih_finrank Λ₂ X
  unfold rowDifferences
  omega

theorem mem_rowDifferences (M : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (X G : Finset (Fin s)) (α α' : Fin s → K) (β β' : Fin d → K)
    (h : ∀ i ∉ X, α i = 0) (h' : ∀ i ∉ X, α' i = 0)
    (e : Matrix.vecMul α Λ₂ = Matrix.vecMul α' Λ₂) :
    cut K G (Matrix.vecMul α M + Λ₁.mulVec β) - cut K G (Matrix.vecMul α' M + Λ₁.mulVec β') ∈
      rowDifferences M Λ₁ Λ₂ X G := by
  have : cut K G (Matrix.vecMul α M + Λ₁.mulVec β) - cut K G (Matrix.vecMul α' M + Λ₁.mulVec β') =
      ((cut K G).comp M.vecMulLinear) (α - α') + cut K G (Λ₁.mulVec (β - β')) := by
    rw [← map_sub, LinearMap.comp_apply, ← map_add, Matrix.vecMulLinear_apply, Matrix.sub_vecMul,
      Matrix.mulVec_sub]
    congr 1; abel
  rw [this]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ⟨fun i hi => ?_, ?_⟩)
    (Submodule.mem_map_of_mem ⟨β - β', rfl⟩)
  · simp [h i hi, h' i hi]
  · rw [Matrix.sub_vecMul, e, sub_self]

end FiniteMath.SymmCount
