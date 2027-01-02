module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.CharP.Defs
public import Review.SymmLawsCompletionProof.Main

@[expose] public section

/-! # Ranks of tables with hubs, groups and restricted support -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open scoped Classical

variable {K : Type} [Field K]

theorem rank_add {I J : Type} [Fintype I] [Fintype J] (X Y : Matrix I J K) : (X + Y).rank ≤ X.rank + Y.rank :=
  FiniteMath.SymmLaws.rank_add X Y

theorem rank_sum {I J S : Type} [Fintype I] [Fintype J] (s : Finset S) (X : S → Matrix I J K) (r : ℕ)
    (h : ∀ i ∈ s, (X i).rank ≤ r) : (∑ i ∈ s, X i).rank ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    refine (rank_add _ _).trans ?_
    have := h i (mem_insert_self _ _)
    have := ih fun j hj => h j (mem_insert_of_mem hj)
    omega

/-- Rows read through finitely many classes. -/
theorem rank_classes {I J G : Type} [Fintype I] [Fintype J] (s : Finset G) (M : Matrix I J K) (g : I → G) (hg : ∀ i, g i ∈ s)
    (F : G → J → K) (h : ∀ i j, M i j = F (g i) j) : M.rank ≤ s.card := by
  have e : M = (Matrix.of fun i (k : ↥s) => if g i = k.1 then (1:K) else 0) * (Matrix.of fun (k : ↥s) j => F k.1 j) := by
    ext i j
    rw [Matrix.mul_apply, h, Finset.sum_eq_single (⟨g i, hg i⟩ : ↥s)]
    · simp
    · intro k _ hk
      have : g i ≠ k.1 := fun h => hk (Subtype.ext h.symm)
      simp [this]
    · simp
  rw [e]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))

/-- Only the rows in `s` are nonzero. -/
theorem rank_rows {I J : Type} [Fintype I] [Fintype J] (s : Finset I) (M : Matrix I J K) (h : ∀ i ∉ s, ∀ j, M i j = 0) :
    M.rank ≤ s.card := by
  have e : M = (Matrix.of fun i (k : ↥s) => if i = k.1 then (1:K) else 0) * (Matrix.of fun (k : ↥s) j => M k.1 j) := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : ↥s)]
      · simp
      · intro k _ hk
        have : i ≠ k.1 := fun h => hk (Subtype.ext h.symm)
        simp [this]
      · simp
    · rw [h i hi, sum_eq_zero]
      intro k _
      have : i ≠ k.1 := fun h => hi (h ▸ k.2)
      simp [this]
  rw [e]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))

theorem rank_cross {I : Type} [Fintype I] (s : Finset I) (M : Matrix I I K) (h : ∀ i ∉ s, ∀ j ∉ s, M i j = 0) :
    M.rank ≤ 2 * s.card := by
  have e : M = (Matrix.of fun i j => if i ∈ s then M i j else 0) + (Matrix.of fun i j => if i ∈ s then 0 else M i j) := by
    ext i j; by_cases hi : i ∈ s <;> simp [hi]
  rw [e]
  refine (rank_add _ _).trans ?_
  have h1 := rank_rows s (Matrix.of fun i j => if i ∈ s then M i j else 0) fun i hi j => by simp [hi]
  have h2 := rank_rows s (Matrix.of fun i j => if i ∈ s then 0 else M i j)ᵀ fun j hj i => by
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, h i hi j hj]
  rw [rank_transpose] at h2
  omega

theorem rank_eq_card {J : Type} [Fintype J] (M : Matrix J J K) (h : ∀ v, M.mulVec v = 0 → v = 0) : M.rank = Fintype.card J := by
  have hinj : Function.Injective M.mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact h
  rw [← finrank_range_mulVecLin, LinearMap.finrank_range_of_inj (by rw [Matrix.coe_mulVecLin]; exact hinj)]
  simp

theorem nullity {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix κ ι K) :
    M.rank + finrank K (LinearMap.ker M.mulVecLin) = Fintype.card ι := by
  rw [← finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker]; simp

/-- Hubs with independent join columns raise the rank by two each, whatever their own block is. -/
theorem hub_rank {I J : Type} [Fintype I] [Fintype J] (Q : Matrix I I K) (W : Matrix I J K) (W' : Matrix J I K) (T : Matrix J J K) (ε : K) (hε : ε ≠ 0)
    (hQ : Qᵀ = ε • Q) (hW : W' = ε • Wᵀ) (h : (fromCols Q W).rank = Q.rank + Fintype.card J) :
    (fromBlocks Q W W' T).rank = Q.rank + 2 * Fintype.card J := by
  have h1 := nullity (fromCols Q W)
  have h2 := nullity Q
  rw [Fintype.card_sum] at h1
  -- kernels of `[Q W]` and `Q` have the same dimension
  let emb : LinearMap.ker Q.mulVecLin →ₗ[K] LinearMap.ker (fromCols Q W).mulVecLin :=
    { toFun := fun x => ⟨Sum.elim x.1 0, by
        have := x.2
        rw [LinearMap.mem_ker, mulVecLin_apply] at this ⊢
        rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]
        exact this⟩
      map_add' := fun x y => by ext (i | j) <;> simp
      map_smul' := fun c x => by ext (i | j) <;> simp }
  have emb_inj : Function.Injective emb := by
    intro x y hxy
    ext i
    exact congrFun (congrArg Subtype.val hxy) (.inl i)
  have surj : Function.Surjective emb := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)]
    exact emb_inj
  have zero : ∀ (x : I → K) (y : J → K), Q.mulVec x + W.mulVec y = 0 → y = 0 ∧ Q.mulVec x = 0 := by
    intro x y hxy
    obtain ⟨z, hz⟩ := surj ⟨Sum.elim x y, by rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec]; simpa [Function.comp_def] using hxy⟩
    have e : ∀ s, (Sum.elim z.1 (0 : J → K)) s = Sum.elim x y s := fun s => congrFun (congrArg Subtype.val hz) s
    have y0 : y = 0 := by funext j; exact (e (.inr j)).symm
    refine ⟨y0, ?_⟩
    simpa [y0] using hxy
  -- the kernel of the whole matrix is the kernel of `[Q; W']`
  have tr : (fromRows Q W').rank = Q.rank + Fintype.card J := by
    rw [← h, ← rank_transpose (fromCols Q W), transpose_fromCols]
    have : fromRows Q W' = ε • fromRows (ε⁻¹ • Q) Wᵀ := by
      ext (i | j) k <;> simp [hW, hε]
    have qq : Qᵀ = ε • Q := hQ
    have : fromRows Q W' = fromRows (ε⁻¹ • Qᵀ) (ε • Wᵀ) := by
      rw [hW, qq, smul_smul, inv_mul_cancel₀ hε, one_smul]
    have d : fromRows (ε⁻¹ • Qᵀ) (ε • Wᵀ) = (diagonal (Sum.elim (fun _ : I => ε⁻¹) fun _ : J => ε)) * fromRows Qᵀ Wᵀ := by
      ext (i | j) k <;> simp [diagonal_mul]
    rw [this, d]
    refine rank_mul_eq_right_of_isUnit_det _ _ ?_
    rw [det_diagonal, isUnit_iff_ne_zero, prod_ne_zero_iff]
    rintro (i | j) _ <;> simp [hε]
  have h3 := nullity (fromRows Q W')
  have h4 := nullity (fromBlocks Q W W' T)
  rw [Fintype.card_sum] at h4
  let emb2 : LinearMap.ker (fromRows Q W').mulVecLin →ₗ[K] LinearMap.ker (fromBlocks Q W W' T).mulVecLin :=
    { toFun := fun x => ⟨Sum.elim x.1 0, by
        have := x.2
        rw [LinearMap.mem_ker, mulVecLin_apply] at this ⊢
        rw [fromRows_mulVec] at this
        rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, mulVec_zero, add_zero, add_zero]
        exact this⟩
      map_add' := fun x y => by ext (i | j) <;> simp
      map_smul' := fun c x => by ext (i | j) <;> simp }
  have b2 : Function.Bijective emb2 := by
    constructor
    · intro x y hxy
      ext i
      exact congrFun (congrArg Subtype.val hxy) (.inl i)
    · rintro ⟨z, hz⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, fromBlocks_mulVec] at hz
      obtain ⟨y0, x0⟩ := zero (z ∘ Sum.inl) (z ∘ Sum.inr) (by funext i; exact congrFun hz (.inl i))
      refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, mulVecLin_apply, fromRows_mulVec]
        funext s
        rcases s with i | j
        · exact congrFun x0 i
        · have := congrFun hz (.inr j)
          simpa [y0] using this
      · ext (i | j)
        · rfl
        · exact (congrFun y0 j).symm
  have := (LinearEquiv.ofBijective emb2 b2).finrank_eq
  omega

/-- Words over two letters span everything. -/
theorem span_words {q : ℕ} {c d : K} (h : c ≠ d) : Submodule.span K {v : Fin q → K | ∀ i, v i = c ∨ v i = d} = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, v i • Pi.single i (1:K) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have : (Pi.single i (1:K) : Fin q → K) = (d-c)⁻¹ • ((fun j => if j = i then d else c) - fun _ => c) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [sub_ne_zero.2 h.symm]
    · simp [hj]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span fun j => ?_) (Submodule.subset_span fun j => Or.inl rfl))
  by_cases hj : j = i <;> simp [hj]

theorem extend_span {q : ℕ} {S : Set (Fin q → K)} (hS : Submodule.span K S = ⊤) (V : Submodule K (Fin q → K)) (H : ℕ)
    (h : finrank K V + H ≤ q) : ∃ w : Fin H → Fin q → K, (∀ i, w i ∈ S) ∧ finrank K ↥(V ⊔ Submodule.span K (Set.range w)) = finrank K V + H := by
  induction H with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, by rw [Set.range_eq_empty, Submodule.span_empty, sup_bot_eq, add_zero]⟩
  | succ H ih =>
    obtain ⟨w, hw, hr⟩ := ih (by omega)
    obtain ⟨U, hU⟩ : ∃ U, U = V ⊔ Submodule.span K (Set.range w) := ⟨_, rfl⟩
    rw [← hU] at hr
    have : ∃ s ∈ S, s ∉ U := by
      by_contra hc
      push Not at hc
      have : (⊤ : Submodule K (Fin q → K)) ≤ U := hS ▸ Submodule.span_le.2 hc
      have := Submodule.finrank_mono this
      rw [finrank_top, finrank_fin_fun] at this
      omega
    obtain ⟨s, hs, hsU⟩ := this
    refine ⟨Fin.snoc w s, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hs
      · simpa using hw j
    · rw [Fin.range_snoc, Set.insert_eq, Submodule.span_union, sup_comm (Submodule.span K {s}), ← sup_assoc, ← hU]
      have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {s})
      have s0 : s ≠ 0 := fun h => hsU (h ▸ U.zero_mem)
      have dis : U ⊓ Submodule.span K {s} = ⊥ := by
        rw [← disjoint_iff]
        exact ((Submodule.disjoint_span_singleton' s0).2 hsU)
      rw [dis, finrank_bot, finrank_span_singleton s0] at this
      omega

/-- Join columns over two letters which are independent modulo the columns of `Q`. -/
theorem witness_columns {q H : ℕ} (Q : Matrix (Fin q) (Fin q) K) {c d : K} (h : c ≠ d) (hr : Q.rank + H ≤ q) :
    ∃ W : Matrix (Fin q) (Fin H) K, (∀ i j, W i j = c ∨ W i j = d) ∧ (fromCols Q W).rank = Q.rank + H := by
  obtain ⟨w, hw, h2⟩ := extend_span (span_words h) (Submodule.span K (Set.range Q.col)) H (by rw [Matrix.finrank_span_range_col]; exact hr)
  refine ⟨Matrix.of fun i j => w j i, fun i j => hw j i, ?_⟩
  rw [Matrix.finrank_span_range_col] at h2
  rw [← Matrix.finrank_span_range_col, ← h2]
  rw [← Submodule.span_union]
  have : Set.range (fromCols Q (Matrix.of fun i j => w j i)).col = Set.range Q.col ∪ Set.range w := by
    ext v
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr j, rfl⟩
  rw [this]

theorem rank_cols_le {I J : Type} [Fintype I] [Fintype J] (Q : Matrix I I K) (W : Matrix I J K) :
    (fromCols Q W).rank ≤ Q.rank + Fintype.card J := by
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  have : Set.range (fromCols Q W).col = Set.range Q.col ∪ Set.range W.col := by
    ext v
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr j, rfl⟩
  rw [this, Submodule.span_union]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  exact finrank_range_le_card _

end FiniteMath.SymmTypes
