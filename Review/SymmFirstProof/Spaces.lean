module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Data.Sym.Card
public import Review.SymmFirstProof.First
public import Review.SymmCountEncodingProof.Cube

@[expose] public section

/-! # Linear containers and the two standard spaces of low-rank symmetric matrices -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmFirst
open FiniteMath.SymmCount Finset Module
open scoped Classical

/-- The 0/1 points of an affine space of matrices. -/
theorem affine_points {n : ℕ} (L : AffineSubspace ℝ (Matrix (Fin n) (Fin n) ℝ)) (S : Finset (Board n))
    (hS : ∀ X ∈ S, over ℝ X ∈ L) : S.card ≤ 2 ^ finrank ℝ L.direction := by
  let e : (Fin n × Fin n) ≃ Fin (n*n) := finProdFinEquiv
  let φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n*n) → ℝ) :=
    { toFun := fun M k => M (e.symm k).1 (e.symm k).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (binary_le (L.direction.map φ) S (fun X => φ (over ℝ X)) ?_ ?_ ?_).trans
    (Nat.pow_le_pow_right two_pos (Submodule.finrank_map_le _ _))
  · intro X _ Y _ h
    apply over_inj (K := ℝ)
    ext i j
    have := congrFun h (e (i, j))
    change over ℝ X (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 =
      over ℝ Y (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 at this
    simpa using this
  · intro X _ k
    change over ℝ X _ _ = 0 ∨ over ℝ X _ _ = 1
    simp only [over, Matrix.of_apply]; split_ifs <;> simp
  · intro X hX Y hY
    rw [← map_sub]
    exact Submodule.mem_map_of_mem (AffineSubspace.vsub_mem_direction (hS X hX) (hS Y hY))

theorem containers (n t : ℕ) (Ls : Finset (AffineSubspace ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (hL : ∀ X : Board n, (∀ i j, X i j = X j i) → (over ℚ X).rank ≤ t → ∃ L ∈ Ls, over ℝ X ∈ L) :
    Real.logb 2 (((univ : Finset (Board n)).filter fun X =>
        (∀ i j, X i j = X j i) ∧ (over ℚ X).rank ≤ t).card : ℝ) ≤
      Real.logb 2 Ls.card + (Ls.sup fun L => finrank ℝ L.direction : ℕ) := by
  set S := (univ : Finset (Board n)).filter fun X =>
        (∀ i j, X i j = X j i) ∧ (over ℚ X).rank ≤ t with hS
  set f := Ls.sup fun L => finrank ℝ L.direction with hf
  have hne : S.Nonempty := ⟨fun _ _ => false, mem_filter.2 ⟨mem_univ _, fun _ _ => rfl, by
    have : over ℚ (fun _ _ : Fin n => false) = 0 := by ext i j; simp [over]
    rw [this, Matrix.rank_zero]; exact Nat.zero_le _⟩⟩
  have h1 : S.card ≤ Ls.card * 2^f := by
    have sub : S ⊆ Ls.biUnion fun L => S.filter fun X => over ℝ X ∈ L := by
      intro X hX
      obtain ⟨L, h1, h2⟩ := hL X (mem_filter.1 hX).2.1 (mem_filter.1 hX).2.2
      exact mem_biUnion.2 ⟨L, h1, mem_filter.2 ⟨hX, h2⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun L h => ?_)
    refine (affine_points L _ fun X hX => (mem_filter.1 hX).2).trans (Nat.pow_le_pow_right two_pos ?_)
    exact le_sup (f := fun L : AffineSubspace ℝ (Matrix (Fin n) (Fin n) ℝ) => finrank ℝ L.direction) h
  have c0 : 0 < S.card := hne.card_pos
  have L0 : 0 < Ls.card := by
    rcases Nat.eq_zero_or_pos Ls.card with h | h
    · rw [h, zero_mul] at h1; omega
    · exact h
  have h2 := Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast c0)
    (show (S.card : ℝ) ≤ Ls.card * 2^f by exact_mod_cast h1)
  rwa [Real.logb_mul (by exact_mod_cast L0.ne') (by positivity), Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one] at h2

/-- Symmetric matrices which vanish outside a set of unordered pairs. -/
def supported (n : ℕ) (P : Sym2 (Fin n) → Prop) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | (∀ i j, M i j = M j i) ∧ ∀ i j, ¬ P s(i,j) → M i j = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun i j => by simp [ha.1 i j, hb.1 i j],
    fun i j h => by simp [ha.2 i j h, hb.2 i j h]⟩
  smul_mem' := fun c a ha => ⟨fun i j => by simp [ha.1 i j], fun i j h => by simp [ha.2 i j h]⟩

theorem supported_dim (n : ℕ) (P : Sym2 (Fin n) → Prop) :
    finrank ℝ (supported n P) = ((univ : Finset (Sym2 (Fin n))).filter P).card := by
  let φ : supported n P ≃ₗ[ℝ] ({z // P z} → ℝ) :=
    { toFun := fun M z => Sym2.lift ⟨fun i j => M.1 i j, fun i j => M.2.1 i j⟩ z.1
      map_add' := fun M N => by
        funext z; obtain ⟨z, hz⟩ := z
        induction z using Sym2.ind with | _ i j => rfl
      map_smul' := fun c M => by
        funext z; obtain ⟨z, hz⟩ := z
        induction z using Sym2.ind with | _ i j => rfl
      invFun := fun f => ⟨Matrix.of fun i j => if h : P s(i,j) then f ⟨s(i,j), h⟩ else 0,
        fun i j => by simp only [Matrix.of_apply, Sym2.eq_swap (a := i) (b := j)],
        fun i j h => by simp [h]⟩
      left_inv := fun M => by
        refine Subtype.ext ?_
        ext i j
        by_cases h : P s(i,j)
        · simp [h]
        · simp [h, M.2.2 i j h]
      right_inv := fun f => by
        funext z; obtain ⟨z, hz⟩ := z
        induction z using Sym2.ind with
        | _ i j => simp [hz] }
  rw [φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- The pairs inside a set of indices. -/
theorem pairs_card {n : ℕ} (I : Finset (Fin n)) :
    ((univ : Finset (Sym2 (Fin n))).filter fun z => ∀ i ∈ z, i ∈ I).card = (I.card + 1).choose 2 := by
  have e : ((univ : Finset (Sym2 (Fin n))).filter fun z => ∀ i ∈ z, i ∈ I) = I.sym2 := by
    ext z; simp [mem_sym2_iff]
  rw [e, card_sym2]

theorem block_dim {n a : ℕ} (h : 2*a ≤ n) :
    finrank ℝ (supported n fun z => ∀ i ∈ z, (i:ℕ) < 2*a) = (2*a+1).choose 2 := by
  rw [supported_dim]
  have := pairs_card ((univ : Finset (Fin n)).filter fun i : Fin n => (i:ℕ) < 2*a)
  have c : ((univ : Finset (Fin n)).filter fun i : Fin n => (i:ℕ) < 2*a).card = 2*a := by
    rw [Fin.card_filter_val_lt]; omega
  rw [c] at this
  rw [← this]
  congr 1; ext z; simp

theorem choose_split (a b : ℕ) :
    (a+b+1).choose 2 = (a+1).choose 2 + a*b + (b+1).choose 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h4 : (a+1+b+1).choose 2 = (a+b+1) + (a+b+1).choose 2 := by
      rw [show a+1+b+1 = (a+b+1)+1 by ring, Nat.choose_succ_succ' (a+b+1) 1, Nat.choose_one_right]
    have h5 : (a+1+1).choose 2 = (a+1) + (a+1).choose 2 := by
      rw [Nat.choose_succ_succ' (a+1) 1, Nat.choose_one_right]
    rw [h4, h5, ih]; ring

theorem cross_dim {n a : ℕ} (h : a ≤ n) :
    finrank ℝ (supported n fun z => ∃ i ∈ z, (i:ℕ) < a) = (a+1).choose 2 + a*(n-a) := by
  rw [supported_dim]
  have h1 := pairs_card ((univ : Finset (Fin n)).filter fun i : Fin n => ¬ (i:ℕ) < a)
  have c1 : ((univ : Finset (Fin n)).filter fun i : Fin n => (i:ℕ) < a).card = a := by
    rw [Fin.card_filter_val_lt]; omega
  have c2 : ((univ : Finset (Fin n)).filter fun i : Fin n => ¬ (i:ℕ) < a).card = n - a := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i : Fin n => (i:ℕ) < a)
    rw [c1, card_univ, Fintype.card_fin] at this; omega
  rw [c2] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Sym2 (Fin n))))
    (fun z => ∃ i ∈ z, (i:ℕ) < a)
  have h3 : ((univ : Finset (Sym2 (Fin n))).filter fun z => ¬ ∃ i : Fin n, i ∈ z ∧ (i:ℕ) < a) =
      (univ : Finset (Sym2 (Fin n))).filter fun z => ∀ i ∈ z, i ∈ (univ : Finset (Fin n)).filter fun i : Fin n => ¬ (i:ℕ) < a := by
    ext z; simp
  rw [h3, h1, card_univ, Sym2.card, Fintype.card_fin] at h2
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at h2 ⊢
  have e := choose_split a b
  have h6 := Nat.add_right_cancel (h2.trans e)
  convert h6

theorem rows_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n))
    (h : ∀ i ∉ I, ∀ j, M i j = 0) : M.rank ≤ I.card := by
  have e : M = (Matrix.of fun (i : Fin n) (k : I) => if i = k.1 then (1:ℝ) else 0) *
      M.submatrix (fun k : I => k.1) id := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Matrix.submatrix_apply, id]
    by_cases hi : i ∈ I
    · rw [sum_eq_single (⟨i, hi⟩ : I)]
      · simp
      · intro k _ hk; exact ite_eq_right fun h' => hk (Subtype.ext h'.symm)
      · intro h'; exact absurd (mem_univ _) h'
    · rw [h i hi j, sum_eq_zero]
      intro k _; exact ite_eq_right fun (h' : i = k.1) => hi (h' ▸ k.2)
  rw [e]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  rw [Fintype.card_coe]

theorem rank_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) : (M + N).rank ≤ M.rank + N.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  have : LinearMap.range (M+N).mulVecLin ≤ LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono this).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem first_card (n b : ℕ) : ((univ : Finset (Fin n)).filter fun i : Fin n => (i:ℕ) < b).card ≤ b := by
  rw [Fin.card_filter_val_lt]; exact min_le_right _ _

theorem block_rank {n a : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ supported n fun z => ∀ i ∈ z, (i:ℕ) < 2*a) : M.rank ≤ 2*a := by
  refine (rows_rank M (univ.filter fun i : Fin n => (i:ℕ) < 2*a) fun i hi j => hM.2 i j fun h => hi ?_).trans
    (first_card n (2*a))
  exact mem_filter.2 ⟨mem_univ _, h i (Sym2.mem_mk_left i j)⟩

theorem cross_rank {n a : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ supported n fun z => ∃ i ∈ z, (i:ℕ) < a) : M.rank ≤ 2*a := by
  let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (i:ℕ) < a then M i j else 0
  let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (i:ℕ) < a then 0 else M i j
  have e : M = M₁ + M₂ := by
    ext i j; simp only [M₁, M₂, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  have h1 : M₁.rank ≤ a := (rows_rank M₁ (univ.filter fun i : Fin n => (i:ℕ) < a) fun i hi j =>
    ite_eq_right fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)).trans (first_card n a)
  have h2 : M₂.transpose.rank ≤ a := (rows_rank M₂.transpose (univ.filter fun i : Fin n => (i:ℕ) < a) fun j hj i => by
    change (if (i:ℕ) < a then 0 else M i j) = 0
    split_ifs with h
    · rfl
    · refine hM.2 i j ?_
      rintro ⟨k, hk, hka⟩
      rcases Sym2.mem_iff.1 hk with rfl | rfl
      · exact h hka
      · exact hj (mem_filter.2 ⟨mem_univ _, hka⟩)).trans (first_card n a)
  rw [Matrix.rank_transpose] at h2
  rw [e]
  exact (rank_add _ _).trans (by omega)

end FiniteMath.SymmFirst
