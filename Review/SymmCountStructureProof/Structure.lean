module

public import Review.SymmCountStructureProof.LinearRank
public import Review.SymmCountPivotProof.Factor

@[expose] public section

/-! # Rows and columns that can be omitted from a bordered pivot -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ}

/-- The pivot bordered by the two bases, with a zero corner. -/
def bordered (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) :
    Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) K :=
  Matrix.fromBlocks U Λ₂ Λ₁.transpose 0

/-- The space `L₂` of row relations of the bordered matrix. -/
def RowKernel (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (v : Fin s → K) : Prop :=
  Matrix.vecMul v Λ₂ = 0 ∧ ∃ μ : Fin d → K, Matrix.vecMul v U = Λ₁.mulVec μ

/-- The space `L₁` of column relations of the bordered matrix. -/
def ColumnKernel (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (w : Fin s → K) : Prop :=
  Matrix.vecMul w Λ₁ = 0 ∧ ∃ μ : Fin d → K, U.mulVec w = Λ₂.mulVec μ

/-- Independence in the matroid of coordinate functionals restricted to `L`:
restriction to the coordinates in `X` is onto. -/
def Independent (L : (Fin s → K) → Prop) (X : Finset (Fin s)) : Prop :=
  ∀ c : Fin s → K, ∃ v, L v ∧ ∀ i ∈ X, v i = c i

/-- For a basis, restriction is bijective. -/
def IsBasis (L : (Fin s → K) → Prop) (X : Finset (Fin s)) : Prop :=
  ∀ c : X → K, ∃! v, L v ∧ ∀ i : X, v i = c i

/-- The indices in `G`, followed by all border indices. -/
def withBorder (d : ℕ) (G : Finset (Fin s)) : ↥G ⊕ Fin d → Fin s ⊕ Fin d :=
  Sum.map Subtype.val id

theorem bordered_transpose (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) :
    (bordered U Λ₁ Λ₂).transpose = bordered U.transpose Λ₂ Λ₁ := by
  simp [bordered, Matrix.fromBlocks_transpose]

theorem column_eq_row (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) :
    ColumnKernel U Λ₁ Λ₂ = RowKernel U.transpose Λ₂ Λ₁ := by
  funext w
  simp only [ColumnKernel, RowKernel, Matrix.vecMul_transpose]

theorem mulVec_inj (Λ : Matrix (Fin s) (Fin d) K) (h : Λ.rank = d) (μ : Fin d → K)
    (hμ : Λ.mulVec μ = 0) : μ = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker Λ.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, h, Module.finrank_fin_fun] at h1
  have h2 := Submodule.finrank_eq_zero.1 (by omega : Module.finrank K (LinearMap.ker Λ.mulVecLin) = 0)
  have : μ ∈ LinearMap.ker Λ.mulVecLin := by simpa using hμ
  rwa [h2] at this

/-- The row kernel as a subspace. -/
def rowSpace (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) :
    Submodule K (Fin s → K) where
  carrier := {v | RowKernel U Λ₁ Λ₂ v}
  zero_mem' := ⟨by simp, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, μ, hμ⟩ ⟨hb, ν, hν⟩
    exact ⟨by rw [Matrix.add_vecMul, ha, hb, add_zero], μ + ν, by
      rw [Matrix.add_vecMul, hμ, hν, Matrix.mulVec_add]⟩
  smul_mem' := by
    rintro c a ⟨ha, μ, hμ⟩
    exact ⟨by rw [Matrix.smul_vecMul, ha, smul_zero], c • μ, by
      rw [Matrix.smul_vecMul, hμ, Matrix.mulVec_smul]⟩

theorem mem_rowSpace {U : Matrix (Fin s) (Fin s) K} {Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K}
    {v : Fin s → K} : v ∈ rowSpace U Λ₁ Λ₂ ↔ RowKernel U Λ₁ Λ₂ v := Iff.rfl

theorem vecMul_bordered (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (v : Fin s → K) (μ : Fin d → K) :
    Matrix.vecMul (Sum.elim v μ) (bordered U Λ₁ Λ₂) =
      Sum.elim (Matrix.vecMul v U + Λ₁.mulVec μ) (Matrix.vecMul v Λ₂) := by
  rw [bordered, Matrix.vecMul_fromBlocks]
  simp [Matrix.vecMul_transpose]

theorem finrank_rowSpace (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (h₁ : Λ₁.rank = d) (κ : ℕ) (hκ : (bordered U Λ₁ Λ₂).rank + κ = s + d) :
    Module.finrank K (rowSpace U Λ₁ Λ₂) = κ := by
  let B := bordered U Λ₁ Λ₂
  let N := LinearMap.ker B.vecMulLinear
  have hN : Module.finrank K N = κ := by
    have h := LinearMap.finrank_range_add_finrank_ker B.transpose.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, Module.finrank_pi,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    have e : N = LinearMap.ker B.transpose.mulVecLin := by
      ext x; simp [N]
    rw [e]
    change (bordered U Λ₁ Λ₂).rank + _ = _ at h
    omega
  let f : (Fin s ⊕ Fin d → K) →ₗ[K] (Fin s → K) := LinearMap.funLeft K K Sum.inl
  have hf : ∀ x ∈ N, f x = 0 → x = 0 := by
    intro x hx h0
    have hx' : Matrix.vecMul x B = 0 := hx
    have ex : x = Sum.elim (f x) (x ∘ Sum.inr) := by
      ext i; cases i <;> rfl
    rw [ex, vecMul_bordered, h0] at hx'
    have h2 : Λ₁.mulVec (x ∘ Sum.inr) = 0 := by
      ext i
      have := congrFun hx' (Sum.inl i)
      simpa using this
    rw [ex, h0, mulVec_inj Λ₁ h₁ _ h2]
    ext i; cases i <;> rfl
  have hmap : N.map f = rowSpace U Λ₁ Λ₂ := by
    ext v
    rw [Submodule.mem_map, mem_rowSpace]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : Matrix.vecMul x B = 0 := hx
      have ex : x = Sum.elim (f x) (x ∘ Sum.inr) := by
        ext i; cases i <;> rfl
      rw [ex, vecMul_bordered] at hx'
      refine ⟨?_, -(x ∘ Sum.inr), ?_⟩
      · ext i; exact congrFun hx' (Sum.inr i)
      · ext i
        have := congrFun hx' (Sum.inl i)
        simp only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply] at this
        rw [Matrix.mulVec_neg, Pi.neg_apply]
        exact eq_neg_of_add_eq_zero_left this
    · rintro ⟨h2, μ, hμ⟩
      refine ⟨Sum.elim v (-μ), ?_, ?_⟩
      · change Matrix.vecMul (Sum.elim v (-μ)) B = 0
        rw [vecMul_bordered, h2, hμ, Matrix.mulVec_neg, add_neg_cancel]
        ext i; cases i <;> rfl
      · ext i; rfl
  rw [← hmap, ← hN]
  let g : N →ₗ[K] (Fin s → K) := f.comp N.subtype
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    exact Subtype.ext (hf x.1 x.2 hx)
  have hr : LinearMap.range g = N.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hr, LinearMap.finrank_range_of_inj hg]

/-- A relation with coefficient one at `c` expresses row `c` by the others. -/
theorem row_combination {U : Matrix (Fin s) (Fin s) K} {Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K}
    {v : Fin s → K} (hv : RowKernel U Λ₁ Λ₂ v) {c : Fin s} (hc : v c = 1) :
    ∃ β : Fin d → K, U.row c = Matrix.vecMul (fun i => if i = c then 0 else -v i) U + Λ₁.mulVec β ∧
      Λ₂.row c = Matrix.vecMul (fun i => if i = c then 0 else -v i) Λ₂ := by
  have ea : (fun i => if i = c then 0 else -v i) = Pi.single c 1 - v := by
    ext i
    by_cases h : i = c
    · subst h; simp [hc]
    · simp [h]
  obtain ⟨h2, μ, hμ⟩ := hv
  refine ⟨μ, ?_, ?_⟩
  · rw [ea, Matrix.sub_vecMul, hμ, Matrix.single_one_vecMul, sub_add_cancel]
  · rw [ea, Matrix.sub_vecMul, h2, Matrix.single_one_vecMul, sub_zero]

theorem basis_iff (L : Submodule K (Fin s → K)) (X : Finset (Fin s)) :
    IsBasis (· ∈ L) X ↔ lrank L X = X.card ∧ lrank L X = lrank L univ := by
  constructor
  · intro h
    have hf : Free L X := by
      intro c
      obtain ⟨v, ⟨hv, e⟩, -⟩ := h fun i => c i
      exact ⟨v, hv, fun i hi => e ⟨i, hi⟩⟩
    refine ⟨(free_iff L X).1 hf, ?_⟩
    by_contra hne
    have hlt := lt_of_le_of_ne ((rankFn L).mono _ _ (subset_univ X)) hne
    obtain ⟨v, hv, h0, hz⟩ := exists_vanish L X hlt
    have := (h 0).unique ⟨hv, fun i => hz i.1 i.2⟩ ⟨L.zero_mem, fun _ => rfl⟩
    exact h0 this
  · rintro ⟨h1, h2⟩ c
    obtain ⟨v, hv, e⟩ := (free_iff L X).2 h1 fun i => if hi : i ∈ X then c ⟨i, hi⟩ else 0
    refine ⟨v, ⟨hv, fun i => by simpa using e i.1 i.2⟩, ?_⟩
    rintro w ⟨hw, e'⟩
    have := eq_zero_of_full L X h2 (w - v) (L.sub_mem hw hv) fun i hi => by
      have a := e i hi
      rw [dite_eq_left hi] at a
      rw [Pi.sub_apply, a, e' ⟨i, hi⟩, sub_self]
    exact sub_eq_zero.1 this

/-- The rows outside a basis of the row kernel, with the border rows, span all rows. -/
theorem rows_span {U : Matrix (Fin s) (Fin s) K} {Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K}
    (X : Finset (Fin s)) (hX : Free (rowSpace U Λ₁ Λ₂) X) :
    Set.range (bordered U Λ₁ Λ₂).row ⊆
      Submodule.span K (Set.range ((bordered U Λ₁ Λ₂).row ∘ withBorder d Xᶜ)) := by
  have hin : ∀ i ∉ X, (bordered U Λ₁ Λ₂).row (Sum.inl i) ∈
      Submodule.span K (Set.range ((bordered U Λ₁ Λ₂).row ∘ withBorder d Xᶜ)) := fun i hi =>
    Submodule.subset_span ⟨Sum.inl ⟨i, by simpa using hi⟩, rfl⟩
  have hbo : ∀ j, (bordered U Λ₁ Λ₂).row (Sum.inr j) ∈
      Submodule.span K (Set.range ((bordered U Λ₁ Λ₂).row ∘ withBorder d Xᶜ)) := fun j =>
    Submodule.subset_span ⟨Sum.inr j, rfl⟩
  rintro _ ⟨c | j, rfl⟩
  · by_cases hc : c ∈ X
    · obtain ⟨v, hv, e⟩ := hX (Pi.single c 1)
      have vc : v c = 1 := by rw [e c hc]; simp
      obtain ⟨β, e1, e2⟩ := row_combination hv vc
      have er : (bordered U Λ₁ Λ₂).row (Sum.inl c) =
          Matrix.vecMul (Sum.elim (fun i => if i = c then 0 else -v i) β) (bordered U Λ₁ Λ₂) := by
        rw [vecMul_bordered, ← e1, ← e2]
        ext i; cases i <;> rfl
      rw [er, Matrix.vecMul_eq_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rcases k with i | j
      · by_cases hi : i ∈ X
        · have : (Sum.elim (fun i => if i = c then 0 else -v i) β (Sum.inl i) : K) = 0 := by
            by_cases hic : i = c
            · simp [hic]
            · simp [hic, e i hi]
          rw [this, zero_smul]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (hin i hi)
      · exact Submodule.smul_mem _ _ (hbo j)
    · exact hin c hc
  · exact hbo j

/-- Half of the structure lemma. The other half exchanges rows and columns. -/
theorem half (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (h₁ : Λ₁.rank = d) (κ : ℕ) (hκ : (bordered U Λ₁ Λ₂).rank + κ = s + d)
    (T S : Finset (Fin s)) (hT : lrank (rowSpace U Λ₁ Λ₂) T = T.card)
    (hS : lrank (rowSpace U Λ₁ Λ₂) S = (T ∩ S).card) :
    ∃ D : Finset (Fin s), D ⊆ Sᶜ \ T ∧ T.card + D.card = κ ∧
      IsBasis (RowKernel U Λ₁ Λ₂) (T ∪ D) ∧ Free (rowSpace U Λ₁ Λ₂) (T ∪ D) ∧
      ∀ c ∈ D, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ Sᶜ \ (T ∪ D), α i = 0) ∧
        U.row c = Matrix.vecMul α U + Λ₁.mulVec β ∧ Λ₂.row c = Matrix.vecMul α Λ₂ := by
  obtain ⟨D, h1, h2, h3, h4, h5⟩ := extend _ (rankFn (rowSpace U Λ₁ Λ₂)) T S hT hS
  have hk : lrank (rowSpace U Λ₁ Λ₂) univ = κ := by
    rw [lrank_univ, finrank_rowSpace U Λ₁ Λ₂ h₁ κ hκ]
  have dTD : Disjoint T D := by
    rw [disjoint_left]; intro x hx hxD; exact (mem_sdiff.1 (h1 hxD)).2 hx
  have hc : (T ∪ D).card = κ := by rw [card_union_of_disjoint dTD, h2, hk]
  have hb : lrank (rowSpace U Λ₁ Λ₂) (T ∪ D) = (T ∪ D).card := by rw [h3, hk, hc]
  refine ⟨D, h1, h2.trans hk, (basis_iff _ _).2 ⟨hb, h3⟩, (free_iff _ _).2 hb, fun c hc => ?_⟩
  have hcS : c ∉ S := mem_compl.1 (mem_sdiff.1 (h1 hc)).1
  have hcT : c ∈ T ∪ D := mem_union_right _ hc
  obtain ⟨v, hv, vc, hz⟩ := dual_vector _ S (T ∪ D) c h4 (h5 c (mem_sdiff.2 ⟨hcT, hcS⟩))
  obtain ⟨β, e1, e2⟩ := row_combination hv vc
  refine ⟨_, β, fun i hi => ?_, e1, e2⟩
  by_cases hic : i = c
  · simp [hic]
  · rw [ite_eq_right hic, hz i ?_, neg_zero]
    simp only [mem_sdiff, mem_compl, mem_union, mem_erase, not_and, not_not] at hi ⊢
    tauto

theorem split_sets (A T D₂ D₁ : Finset (Fin s)) (m2 : ∀ x ∈ D₂, x ∈ A) (m1 : ∀ x ∈ D₁, x ∉ A)
    (n2 : ∀ x ∈ D₂, x ∉ T) (n1 : ∀ x ∈ D₁, x ∉ T) :
    A \ (T ∪ D₂) ∪ Aᶜ \ (T ∪ D₁) ∪ D₁ = (T ∪ D₂)ᶜ := by
  ext x
  have := m2 x; have := m1 x; have := n1 x; have := n2 x
  simp only [mem_union, mem_sdiff, mem_compl]; tauto

theorem split_sets' (A T D₂ D₁ : Finset (Fin s)) (m2 : ∀ x ∈ D₂, x ∈ A) (m1 : ∀ x ∈ D₁, x ∉ A)
    (n2 : ∀ x ∈ D₂, x ∉ T) (n1 : ∀ x ∈ D₁, x ∉ T) :
    A \ (T ∪ D₂) ∪ Aᶜ \ (T ∪ D₁) ∪ D₂ = (T ∪ D₁)ᶜ := by
  ext x
  have := m2 x; have := m1 x; have := n1 x; have := n2 x
  simp only [mem_union, mem_sdiff, mem_compl]; tauto

theorem disj_sets (A T D₂ D₁ : Finset (Fin s)) (m1 : ∀ x ∈ D₁, x ∉ A) :
    Disjoint (A \ (T ∪ D₂) ∪ Aᶜ \ (T ∪ D₁)) D₁ := by
  rw [disjoint_left]
  intro x hx hxD
  have := m1 x hxD
  simp only [mem_union, mem_sdiff, mem_compl] at hx; tauto

/-- Lemma 4.1. Symmetry of `U` is not needed. `G₀` is `A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁)`. -/
theorem structure_lemma (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d) (κ δ : ℕ)
    (hκ : (bordered U Λ₁ Λ₂).rank + κ = s + d) (hδ : δ ≤ κ)
    (hmax : IsGreatest {k : ℕ | ∃ X : Finset (Fin s), X.card = k ∧
      Independent (ColumnKernel U Λ₁ Λ₂) X ∧ Independent (RowKernel U Λ₁ Λ₂) X} (κ - δ)) :
    ∃ A T Δ₂ Δ₁ : Finset (Fin s), Δ₂ ⊆ A \ T ∧ Δ₁ ⊆ Aᶜ \ T ∧
      T.card = κ - δ ∧ Δ₁.card = δ ∧ Δ₂.card = δ ∧
      -- (1)
      IsBasis (RowKernel U Λ₁ Λ₂) (T ∪ Δ₂) ∧ IsBasis (ColumnKernel U Λ₁ Λ₂) (T ∪ Δ₁) ∧
      (A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁)).card + κ + δ = s ∧
      A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁) ∪ Δ₁ = (T ∪ Δ₂)ᶜ ∧
      A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁) ∪ Δ₂ = (T ∪ Δ₁)ᶜ ∧
      -- (2)
      (∀ c ∈ Δ₂, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ A \ (T ∪ Δ₂), α i = 0) ∧
        U.row c = Matrix.vecMul α U + Λ₁.mulVec β ∧ Λ₂.row c = Matrix.vecMul α Λ₂) ∧
      -- (3)
      (∀ c ∈ Δ₁, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ Aᶜ \ (T ∪ Δ₁), α i = 0) ∧
        U.col c = U.mulVec α + Λ₂.mulVec β ∧ Λ₁.row c = Matrix.vecMul α Λ₁) ∧
      -- (4)
      ∃ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
        (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) (withBorder d (T ∪ Δ₁)ᶜ) * P = 1 ∧
        P * (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) (withBorder d (T ∪ Δ₁)ᶜ) = 1 ∧
        bordered U Λ₁ Λ₂ = (bordered U Λ₁ Λ₂).submatrix id (withBorder d (T ∪ Δ₁)ᶜ) * P *
          (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) id := by
  have c₁ : Module.finrank K (rowSpace U.transpose Λ₂ Λ₁) = κ :=
    finrank_rowSpace _ _ _ h₂ κ (by rw [← bordered_transpose, Matrix.rank_transpose]; exact hκ)
  have hκ' : (bordered U.transpose Λ₂ Λ₁).rank + κ = s + d := by
    rw [← bordered_transpose, Matrix.rank_transpose]; exact hκ
  rw [column_eq_row] at hmax ⊢
  have f₁ := rankFn (rowSpace U.transpose Λ₂ Λ₁)
  have f₂ := rankFn (rowSpace U Λ₁ Λ₂)
  obtain ⟨T, A, i₁, i₂, hT⟩ := edmonds _ _ f₁ f₂
  have cT : T.card = κ - δ := by
    refine le_antisymm (hmax.2 ⟨T, rfl, (free_iff _ _).2 i₁, (free_iff _ _).2 i₂⟩) ?_
    obtain ⟨X, hX, j₁, j₂⟩ := hmax.1
    have j₁' := (free_iff (rowSpace U.transpose Λ₂ Λ₁) X).1 j₁
    have j₂' := (free_iff (rowSpace U Λ₁ Λ₂) X).1 j₂
    have a := f₁.indep_subset (inter_subset_left : X ∩ A ⊆ X) j₁'
    have b := f₂.indep_subset (inter_subset_left : X ∩ Aᶜ ⊆ X) j₂'
    have a' := f₁.mono (X ∩ A) A inter_subset_right
    have b' := f₂.mono (X ∩ Aᶜ) Aᶜ inter_subset_right
    have e := card_inter_add_card_sdiff X A
    rw [sdiff_eq_inter_compl] at e
    omega
  have a := f₁.indep_subset (inter_subset_left : T ∩ A ⊆ T) i₁
  have b := f₂.indep_subset (inter_subset_left : T ∩ Aᶜ ⊆ T) i₂
  have a' := f₁.mono (T ∩ A) A inter_subset_right
  have b' := f₂.mono (T ∩ Aᶜ) Aᶜ inter_subset_right
  have e := card_inter_add_card_sdiff T A
  rw [sdiff_eq_inter_compl] at e
  obtain ⟨Δ₂, k1, k2, k3, k4, k5⟩ := half U Λ₁ Λ₂ h₁ κ hκ T Aᶜ i₂ (by omega)
  obtain ⟨Δ₁, l1, l2, l3, l4, l5⟩ := half U.transpose Λ₂ Λ₁ h₂ κ hκ' T A i₁ (by omega)
  rw [compl_compl] at k1 k5
  have d2 : Disjoint T Δ₂ := by
    rw [disjoint_left]; intro x hx hxD; exact (mem_sdiff.1 (k1 hxD)).2 hx
  have d1 : Disjoint T Δ₁ := by
    rw [disjoint_left]; intro x hx hxD; exact (mem_sdiff.1 (l1 hxD)).2 hx
  have m2 : ∀ x ∈ Δ₂, x ∈ A := fun x hx => (mem_sdiff.1 (k1 hx)).1
  have m1 : ∀ x ∈ Δ₁, x ∉ A := fun x hx => mem_compl.1 (mem_sdiff.1 (l1 hx)).1
  have n2 : ∀ x ∈ Δ₂, x ∉ T := fun x hx => (mem_sdiff.1 (k1 hx)).2
  have n1 : ∀ x ∈ Δ₁, x ∉ T := fun x hx => (mem_sdiff.1 (l1 hx)).2
  have g1 := split_sets A T Δ₂ Δ₁ m2 m1 n2 n1
  have g2 := split_sets' A T Δ₂ Δ₁ m2 m1 n2 n1
  have q2 : (T ∪ Δ₂).card = κ := by rw [card_union_of_disjoint d2, k2]
  have q1 : (T ∪ Δ₁).card = κ := by rw [card_union_of_disjoint d1, l2]
  have p2 := card_compl_add_card (T ∪ Δ₂)
  have p1 := card_compl_add_card (T ∪ Δ₁)
  rw [q2, Fintype.card_fin] at p2
  rw [q1, Fintype.card_fin] at p1
  refine ⟨A, T, Δ₂, Δ₁, k1, l1, cT, by omega, by omega, k3, l3, ?_, g1, g2, k5, fun c hc => ?_, ?_⟩
  · have hd := disj_sets A T Δ₂ Δ₁ m1
    have := card_union_of_disjoint hd
    rw [g1] at this
    omega
  · obtain ⟨α, β, w1, w2, w3⟩ := l5 c hc
    rw [Matrix.vecMul_transpose] at w2
    exact ⟨α, β, w1, w2, w3⟩
  · refine rank_factor _ _ _ (rows_span _ k4) ?_ ?_ ?_
    · have := rows_span (U := U.transpose) (Λ₁ := Λ₂) (Λ₂ := Λ₁) _ l4
      rw [← bordered_transpose] at this
      exact this
    · simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
    · simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega

theorem basis_card (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d) (κ : ℕ)
    (hκ : (bordered U Λ₁ Λ₂).rank + κ = s + d) (X : Finset (Fin s)) :
    (IsBasis (RowKernel U Λ₁ Λ₂) X → X.card = κ) ∧
      (IsBasis (ColumnKernel U Λ₁ Λ₂) X → X.card = κ) := by
  have key : ∀ (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
      (_ : Λ₁.rank = d) (_ : (bordered U Λ₁ Λ₂).rank + κ = s + d),
      IsBasis (RowKernel U Λ₁ Λ₂) X → X.card = κ := by
    intro U Λ₁ Λ₂ h₁ hκ h
    have := (basis_iff (rowSpace U Λ₁ Λ₂) X).1 h
    rw [← this.1, this.2, lrank_univ, finrank_rowSpace U Λ₁ Λ₂ h₁ κ hκ]
  refine ⟨key U Λ₁ Λ₂ h₁ hκ, fun h => ?_⟩
  rw [column_eq_row] at h
  exact key _ _ _ h₂ (by rw [← bordered_transpose, Matrix.rank_transpose]; exact hκ) h

end FiniteMath.SymmCount
