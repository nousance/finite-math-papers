module

public import Review.SymmGridProof.Named
public import Review.SymmWeightProof.Upper

@[expose] public section

/-! # Pivots of tables over a finite pool -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when loss loss_nonneg Regime dens lights costC pow_two
  costC_nonneg family_mass label_mass heavy_dense lossC batchC sum_le_inj sum_cover rankLoss)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {n s d q n₀ c₀ : ℕ}
  {β B κ : ℝ}

/-- A matrix with `Bᵀ = εB` has a nonsingular principal block of full rank. -/
theorem principal_sign {m : Type} [Fintype m] [DecidableEq m]
    (B : Matrix m m K) (ε : K) (hB : Bᵀ = ε • B) :
    ∃ I : Finset m, I.card = B.rank ∧
      IsUnit (B.submatrix (fun i : I => i.1) (fun i : I => i.1)) ∧
      B = B.submatrix id (fun i : I => i.1) *
        (B.submatrix (fun i : I => i.1) (fun i : I => i.1))⁻¹ * B.submatrix (fun i : I => i.1) id := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K B.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  classical
  let I : Finset m := Finset.univ.image a
  have hr : Set.range (B.row ∘ fun i : I => i.1) = Set.range (B.row ∘ a) := by
    ext v; simp [I]
  have hc : Fintype.card I = B.rank := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ ha, ← finrank_span_range_row, ← hs,
      finrank_span_eq_card hl, Finset.card_univ]
  have hrow : Set.range B.row ⊆ Submodule.span K (Set.range (B.row ∘ fun i : I => i.1)) := by
    rw [hr, hs]; exact Submodule.subset_span
  have hcol : ∀ i, B.col i = ε • B.row i := by
    intro i; ext j; exact congrFun (congrFun hB i) j
  have hrc : ∀ i, B.row i = ε • B.col i ∨ B.row i = 0 := by
    intro i
    have h2 : B = (ε*ε) • B := by
      conv_lhs => rw [← Matrix.transpose_transpose B, hB, Matrix.transpose_smul, hB, smul_smul]
    by_cases h : ∃ j, B i j ≠ 0
    · left
      obtain ⟨j, hj⟩ := h
      have h3 := congrFun (congrFun h2 i) j
      rw [Matrix.smul_apply, smul_eq_mul] at h3
      have h4 : ε*ε = 1 := by
        have : (ε*ε - 1) * B i j = 0 := by linear_combination -h3
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
      rw [hcol, smul_smul, h4, one_smul]
    · right; ext j; by_contra h'; exact h ⟨j, h'⟩
  have hsub : Set.range B.col ⊆ Submodule.span K (Set.range (B.col ∘ fun i : I => i.1)) := by
    have h1 : Submodule.span K (Set.range (B.row ∘ fun i : I => i.1)) ≤
        Submodule.span K (Set.range (B.col ∘ fun i : I => i.1)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      rcases hrc i.1 with h | h
      · change B.row i.1 ∈ _
        rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · change B.row i.1 ∈ _
        rw [h]; exact Submodule.zero_mem _
    rintro _ ⟨i, rfl⟩
    rw [hcol]
    exact Submodule.smul_mem _ _ (h1 (hrow ⟨i, rfl⟩))
  obtain ⟨P, p1, p2, p3⟩ := rank_factor B (fun i : I => i.1) (fun i : I => i.1) hrow
    hsub hc hc
  have hu : IsUnit (B.submatrix (fun i : I => i.1) (fun i : I => i.1)) :=
    ⟨⟨_, P, p1, p2⟩, rfl⟩
  refine ⟨I, by simpa using hc, hu, ?_⟩
  rw [Matrix.inv_eq_right_inv p1]; exact p3

/-- Tables of symbols. -/
abbrev Tab (Γ : Pool K) (n : ℕ) := Fin n → Fin n → Γ.Sym

/-- Words of symbols. -/
abbrev Word (Γ : Pool K) (s : ℕ) := Fin s → Γ.Sym

/-- The vector of a word. -/
def value (Γ : Pool K) {s : ℕ} (x : Word Γ s) : Fin s → K := fun i => Γ.val (x i)

theorem value_inj {x y : Word Γ s} (h : value Γ x = value Γ y) : x = y := funext fun i => Γ.inj (congrFun h i)

/-- Two columns are compatible if the entry they determine lies in the pool. -/
def Compatible (Γ : Pool K) {s : ℕ} (U : Tab Γ s) (x y : Word Γ s) : Prop :=
  ∃ γ, value Γ x ⬝ᵥ (entries Γ U)⁻¹.mulVec (value Γ y) = Γ.val γ

/-- The invertible tables with the transpose rule. -/
def pivots (Γ : Pool K) (s : ℕ) : Finset (Tab Γ s) :=
  univ.filter fun U => (∀ i j, U i j = Γ.opp (U j i)) ∧ IsUnit (entries Γ U)

/-- The tables of order `n` with the transpose rule and of rank `t`, or at most `t`. -/
def family (Γ : Pool K) (n t : ℕ) (exactRank : Bool) : Finset (Tab Γ n) :=
  univ.filter fun X => (∀ i j, X i j = Γ.opp (X j i)) ∧
    if exactRank then (entries Γ X).rank = t else (entries Γ X).rank ≤ t

theorem entries_injective {X Y : Tab Γ n} (h : entries Γ X = entries Γ Y) : X = Y := by
  funext i j; exact Γ.inj (congrFun (congrFun h i) j)

/-- The pivot index set, listed in increasing order, and the matrix data at it. -/
theorem exists_pivot (X : Tab Γ n) (hX : ∀ i j, X i j = Γ.opp (X j i)) (hr : (entries Γ X).rank = s) :
    ∃ I : Finset (Fin n), ∃ c : I.card = s,
      IsUnit ((entries Γ X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c)) ∧
      entries Γ X = (entries Γ X).submatrix id (I.orderEmbOfFin c) *
        ((entries Γ X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c))⁻¹ *
          (entries Γ X).submatrix (I.orderEmbOfFin c) id := by
  have ht : (entries Γ X).transpose = Γ.ε • entries Γ X := by
    ext i j; exact symm_entries hX j i
  obtain ⟨I, hc, hu, hf⟩ := principal_sign (entries Γ X) Γ.ε ht
  have c : I.card = s := hc.trans hr
  refine ⟨I, c, ?_⟩
  let e : Fin s ≃ I := (I.orderIsoOfFin c).toEquiv
  have he : (I.orderEmbOfFin c : Fin s → Fin n) = (fun i : I => i.1) ∘ e := by
    funext k; simp [e]
  set A := (entries Γ X).submatrix (fun i : I => i.1) (fun i : I => i.1) with hA
  have h1 : (entries Γ X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c) = A.submatrix e e := by
    rw [he, hA, Matrix.submatrix_submatrix]
  rw [h1]
  refine ⟨(Matrix.isUnit_submatrix_equiv e e).2 hu, ?_⟩
  rw [Matrix.inv_submatrix_equiv, he]
  conv_lhs => rw [hf]
  have h2 : (entries Γ X).submatrix id ((fun i : I => i.1) ∘ e) =
      ((entries Γ X).submatrix id (fun i : I => i.1)).submatrix id e := rfl
  have h3 : (entries Γ X).submatrix ((fun i : I => i.1) ∘ e) id =
      ((entries Γ X).submatrix (fun i : I => i.1) id).submatrix e id := rfl
  rw [h2, h3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- The entry fixed by two columns at the pivot indices. -/
theorem entry_eq (X : Tab Γ n) (hX : ∀ i j, X i j = Γ.opp (X j i)) (f : Fin s → Fin n)
    (h : entries Γ X = (entries Γ X).submatrix id f * ((entries Γ X).submatrix f f)⁻¹ *
          (entries Γ X).submatrix f id) (i j : Fin n) :
    entries Γ X i j = Γ.ε * (value Γ (fun k => X (f k) i) ⬝ᵥ
      (entries Γ (fun a b => X (f a) (f b)))⁻¹.mulVec (value Γ fun k => X (f k) j)) := by
  conv_lhs => rw [h]
  rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have : (entries Γ X).submatrix id f i k = Γ.ε * value Γ (fun k => X (f k) i) k := symm_entries hX i (f k)
  rw [this, mul_assoc]
  rfl

theorem determined (X Y : Tab Γ n) (sX : ∀ i j, X i j = Γ.opp (X j i)) (sY : ∀ i j, Y i j = Γ.opp (Y j i))
    (I J : Finset (Fin n)) (h : I = J) (cI : I.card = s) (cJ : J.card = s)
    (dI : Iᶜ.card = n - s) (dJ : Jᶜ.card = n - s)
    (fX : entries Γ X = (entries Γ X).submatrix id (I.orderEmbOfFin cI) *
        ((entries Γ X).submatrix (I.orderEmbOfFin cI) (I.orderEmbOfFin cI))⁻¹ *
          (entries Γ X).submatrix (I.orderEmbOfFin cI) id)
    (fY : entries Γ Y = (entries Γ Y).submatrix id (J.orderEmbOfFin cJ) *
        ((entries Γ Y).submatrix (J.orderEmbOfFin cJ) (J.orderEmbOfFin cJ))⁻¹ *
          (entries Γ Y).submatrix (J.orderEmbOfFin cJ) id)
    (h2 : (fun a b => X (I.orderEmbOfFin cI a) (I.orderEmbOfFin cI b)) =
      fun a b => Y (J.orderEmbOfFin cJ a) (J.orderEmbOfFin cJ b))
    (h3 : (fun j k => X (I.orderEmbOfFin cI k) (Iᶜ.orderEmbOfFin dI j)) =
      fun j k => Y (J.orderEmbOfFin cJ k) (Jᶜ.orderEmbOfFin dJ j)) : X = Y := by
  subst h
  have col : ∀ k i, X (I.orderEmbOfFin cI k) i = Y (I.orderEmbOfFin cI k) i := by
    intro k i
    by_cases hi : i ∈ I
    · have : i ∈ Set.range (I.orderEmbOfFin cI) := by
        rw [range_orderEmbOfFin]; exact hi
      obtain ⟨m, rfl⟩ := this
      exact congrFun (congrFun h2 k) m
    · have : i ∈ Set.range (Iᶜ.orderEmbOfFin dI) := by
        rw [range_orderEmbOfFin]; simpa using hi
      obtain ⟨m, rfl⟩ := this
      exact congrFun (congrFun h3 m) k
  apply entries_injective
  ext i j
  rw [entry_eq X sX _ fX, entry_eq Y sY _ fY]
  simp only [col]

theorem basis_matrix (V : Submodule K (Fin s → K)) (d : ℕ) (hd : Module.finrank K V = d) :
    ∃ Λ : Matrix (Fin s) (Fin d) K, Λ.rank = d ∧ LinearMap.range Λ.mulVecLin = V := by
  let bb := Module.finBasisOfFinrankEq K V hd
  let Λ : Matrix (Fin s) (Fin d) K := Matrix.of fun i j => (bb j).1 i
  have h : LinearMap.range Λ.mulVecLin = V := by
    rw [Matrix.range_mulVecLin]
    have e : Set.range Λ.col = V.subtype '' Set.range bb := by
      rw [← Set.range_comp]; rfl
    rw [e, ← Submodule.map_span, bb.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨Λ, by rw [← Matrix.finrank_range_mulVecLin, h, hd], h⟩

theorem factor_through {a c : ℕ} (Λ : Matrix (Fin s) (Fin a) K) (P : Matrix (Fin s) (Fin c) K)
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range Λ.mulVecLin) : ∃ G, P = Λ * G := by
  have : ∀ j, ∃ x, Λ.mulVec x = fun i => P i j := by
    intro j
    have h1 : (fun i => P i j) ∈ LinearMap.range P.mulVecLin :=
      ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    exact h h1
  choose x hx using this
  exact ⟨Matrix.of fun i j => x j i, by ext i j; exact (congrFun (hx j) i).symm⟩

theorem cross_rank {d₁ d₂ a c : ℕ} (V : Matrix (Fin s) (Fin s) K) (Λ₁ : Matrix (Fin s) (Fin d₁) K)
    (Λ₂ : Matrix (Fin s) (Fin d₂) K) (P₁ : Matrix (Fin s) (Fin a) K) (P₂ : Matrix (Fin s) (Fin c) K)
    (h₁ : ∃ G, P₁ = Λ₁ * G) (h₂ : ∃ G, P₂ = Λ₂ * G) (h0 : P₁ᵀ * V * P₂ = 0) :
    (Λ₁ᵀ * V * Λ₂).rank + P₁.rank + P₂.rank ≤ d₁ + d₂ := by
  obtain ⟨G₁, rfl⟩ := h₁
  obtain ⟨G₂, rfl⟩ := h₂
  -- Frobenius: rank (G₁ᵀ M) + rank (M G₂) ≥ rank M when G₁ᵀ M G₂ = 0, seen on kernels
  set M := Λ₁ᵀ * V * Λ₂ with hM
  have z : G₁ᵀ * (M * G₂) = 0 := by
    rw [← h0, hM, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have r1 := Matrix.rank_add_rank_le_card_of_mul_eq_zero z
  rw [Fintype.card_fin, Matrix.rank_transpose] at r1
  have r2 : (Λ₁ * G₁).rank ≤ G₁.rank := Matrix.rank_mul_le_right _ _
  have r3 : (Λ₂ * G₂).rank ≤ G₂.rank := Matrix.rank_mul_le_right _ _
  -- rank M ≤ rank (M G₂) + (d₂ - rank G₂)
  have r4 : M.rank + G₂.rank ≤ (M * G₂).rank + d₂ := by
    have k1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have k2 := LinearMap.finrank_range_add_finrank_ker
      (M.mulVecLin.domRestrict (LinearMap.range G₂.mulVecLin))
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at k1
    rw [Matrix.finrank_range_mulVecLin] at k2
    have k3 : Module.finrank K (LinearMap.range
        (M.mulVecLin.domRestrict (LinearMap.range G₂.mulVecLin))) ≤ (M * G₂).rank := by
      rw [← Matrix.finrank_range_mulVecLin]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, by simp [Matrix.mulVec_mulVec]⟩
    have k4 : Module.finrank K (LinearMap.ker
        (M.mulVecLin.domRestrict (LinearMap.range G₂.mulVecLin))) ≤
        Module.finrank K (LinearMap.ker M.mulVecLin) := by
      refine LinearMap.finrank_le_finrank_of_injective
        (f := ((Submodule.subtype _).comp (Submodule.subtype _)).codRestrict _ (fun x => x.2)) ?_
      intro x y h
      have h' := congrArg (fun z => (z.1 : Fin d₂ → K)) h
      exact Subtype.ext (Subtype.ext h')
    omega
  omega

/-- The span of the differences of a set of words. -/
def diffs (Γ : Pool K) (Y : Finset (Word Γ s)) : Submodule K (Fin s → K) :=
  Submodule.span K {v | ∃ y ∈ Y, ∃ y' ∈ Y, v = value Γ y - value Γ y'}

theorem diffs_orth (V : Matrix (Fin s) (Fin s) K) (Y₁ Y₂ : Finset (Word Γ s))
    (h : ∀ x ∈ Y₁, ∀ x' ∈ Y₁, ∀ y ∈ Y₂, ∀ y' ∈ Y₂,
      (value Γ x - value Γ x') ⬝ᵥ V.mulVec (value Γ y - value Γ y') = 0) :
    ∀ u ∈ diffs Γ Y₁, ∀ v ∈ diffs Γ Y₂, u ⬝ᵥ V.mulVec v = 0 := by
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨y, hy, y', hy', rfl⟩ := hv; exact h x hx x' hx' y hy y' hy'
    | zero => rw [Matrix.mulVec_zero, dotProduct_zero]
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul t a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  | zero => rw [zero_dotProduct]
  | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
  | smul t a _ ha => rw [smul_dotProduct, ha, smul_zero]


end FiniteMath.SymmGrid
