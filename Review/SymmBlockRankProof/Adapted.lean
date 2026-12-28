module

public import Review.SymmCountLevelsProof.Final

@[expose] public section

/-! # Symmetric matrices with prescribed pairings on two subspaces -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

variable {s : ℕ}

theorem rational_symm {U : Board s} (h : ∀ i j, U i j = U j i) : (rational U)ᵀ = rational U := by
  ext i j; simp only [rational, transpose_apply, of_apply, h j i]

theorem adapted_sets (A B : Submodule ℚ (Fin s → ℚ)) :
    ∃ S₁ S₂ : Set (Fin s → ℚ), S₁ ⊆ A ∧ S₂ ⊆ B ∧ S₁.ncard = finrank ℚ A ∧ S₂.ncard = finrank ℚ B ∧
      LinearIndepOn ℚ id (S₁ ∪ S₂) := by
  obtain ⟨S₀, s2, -, s3, s4⟩ := exists_linearIndepOn_id_extension (K := ℚ)
    (s := (∅ : Set (Fin s → ℚ))) (t := ((A ⊓ B : Submodule ℚ (Fin s → ℚ)) : Set (Fin s → ℚ)))
    (linearIndepOn_empty _ _) (Set.empty_subset _)
  have sA : S₀ ⊆ (A : Set (Fin s → ℚ)) := fun x hx => ((Submodule.mem_inf.1 (s2 hx)).1)
  have sB : S₀ ⊆ (B : Set (Fin s → ℚ)) := fun x hx => ((Submodule.mem_inf.1 (s2 hx)).2)
  obtain ⟨S₁, a2, a1, a3, a4⟩ := exists_linearIndepOn_id_extension (K := ℚ) s4 sA
  obtain ⟨S₂, b2, b1, b3, b4⟩ := exists_linearIndepOn_id_extension (K := ℚ) s4 sB
  have card : ∀ (S : Set (Fin s → ℚ)) (C : Submodule ℚ (Fin s → ℚ)), S ⊆ C →
      (C : Set (Fin s → ℚ)) ⊆ Submodule.span ℚ S → LinearIndepOn ℚ id S → S.ncard = finrank ℚ C := by
    intro S C h1 h2 h3
    have e : Submodule.span ℚ S = C := le_antisymm (Submodule.span_le.2 h1) h2
    have : Finite S := (LinearIndependent.finite h3)
    have := Fintype.ofFinite S
    rw [← e, finrank_span_set_eq_card h3, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine ⟨S₁, S₂, a2, b2, card _ _ a2 a3 a4, card _ _ b2 b3 b4, ?_⟩
  have e : S₁ ∪ S₂ = S₁ ∪ (S₂ \ S₀) := by
    ext x; constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases h0 : x ∈ S₀
        · exact Or.inl (a1 h0)
        · exact Or.inr ⟨h, h0⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.1
  rw [e]
  refine LinearIndepOn.id_union a4 (b4.mono Set.diff_subset) ?_
  have hS : S₂ = S₀ ∪ (S₂ \ S₀) := (Set.union_diff_cancel b1).symm
  have dj := ((linearIndepOn_id_union_iff (R := ℚ) (Set.disjoint_sdiff_right (s := S₀) (t := S₂))).1
    (by rw [← hS]; exact b4)).2.2
  rw [Submodule.disjoint_def] at dj ⊢
  intro x h1 h2
  refine dj x (s3 ?_) h2
  exact Submodule.mem_inf.2 ⟨Submodule.span_le.2 a2 h1,
    Submodule.span_le.2 (Set.diff_subset.trans b2) h2⟩

/-- A basis adapted to two subspaces. -/
theorem adapted (A B : Submodule ℚ (Fin s → ℚ)) :
    ∃ (b : Basis (Fin s) ℚ (Fin s → ℚ)) (I J : Finset (Fin s)), I.card = finrank ℚ A ∧
      J.card = finrank ℚ B ∧ (∀ i ∈ I, b i ∈ A) ∧ ∀ j ∈ J, b j ∈ B := by
  obtain ⟨S₁, S₂, h1, h2, c1, c2, hi⟩ := adapted_sets A B
  obtain ⟨T, -, t1, t3, t4⟩ := exists_linearIndepOn_id_extension (K := ℚ) hi (Set.subset_univ _)
  have hT : Finite T := LinearIndependent.finite t4
  have := Fintype.ofFinite T
  let b₀ : Basis T ℚ (Fin s → ℚ) := Basis.mk t4 (by
    intro x _
    have := t3 (Set.mem_univ x)
    simpa using this)
  have cT : Fintype.card T = Fintype.card (Fin s) := by
    rw [Fintype.card_fin, ← finrank_eq_card_basis b₀, finrank_fin_fun]
  let e : T ≃ Fin s := Fintype.equivOfCardEq cT
  have hb : ∀ i, b₀.reindex e i = (e.symm i).1 := fun i => by
    rw [Basis.reindex_apply]; simp [b₀]
  have cnt : ∀ S : Set (Fin s → ℚ), S ⊆ T →
      (univ.filter fun i => (e.symm i).1 ∈ S).card = S.ncard := by
    intro S hS
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun i _ => (e.symm i).1) ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i j _ _ h; exact e.symm.injective (Subtype.ext h)
    · intro x hx; exact ⟨e ⟨x, hS hx⟩, by simpa using hx, by simp⟩
  refine ⟨b₀.reindex e, univ.filter fun i => (e.symm i).1 ∈ S₁, univ.filter fun i => (e.symm i).1 ∈ S₂,
    (cnt _ (Set.subset_union_left.trans t1)).trans c1, (cnt _ (Set.subset_union_right.trans t1)).trans c2,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [hb]; exact h1 (mem_filter.1 hi).2
  · rw [hb]; exact h2 (mem_filter.1 hi).2

theorem inter_card {A B : Submodule ℚ (Fin s → ℚ)} (b : Basis (Fin s) ℚ (Fin s → ℚ))
    {I J : Finset (Fin s)} (hI : ∀ i ∈ I, b i ∈ A) (hJ : ∀ j ∈ J, b j ∈ B) :
    (I ∩ J).card ≤ finrank ℚ (A ⊓ B : Submodule ℚ (Fin s → ℚ)) := by
  have h : LinearIndependent ℚ (fun i : ↥(I ∩ J) => (⟨b i, Submodule.mem_inf.2
      ⟨hI _ (mem_inter.1 i.2).1, hJ _ (mem_inter.1 i.2).2⟩⟩ : (A ⊓ B : Submodule ℚ (Fin s → ℚ)))) := by
    refine LinearIndependent.of_comp (Submodule.subtype _) ?_
    exact b.linearIndependent.comp (fun i : ↥(I ∩ J) => i.1) Subtype.val_injective
  have := h.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

/-- The space of symmetric matrices with a symmetric set of vanishing pairings. -/
theorem con_dim (b : Basis (Fin s) ℚ (Fin s → ℚ)) (W : Submodule ℚ (Matrix (Fin s) (Fin s) ℚ))
    (hsym : ∀ x ∈ W, xᵀ = x) (Z : Finset (Fin s × Fin s)) (hZ : ∀ p ∈ Z, p.swap ∈ Z)
    (h0 : ∀ x ∈ W, ∀ p ∈ Z, b p.1 ⬝ᵥ x *ᵥ b p.2 = 0) : 2 * finrank ℚ W + Z.card ≤ s^2 + s := by
  let T : Finset (Fin s × Fin s) := univ.filter fun p => p ∉ Z ∧ p.1 ≤ p.2
  have pair : ∀ x ∈ W, ∀ i j, b i ⬝ᵥ x *ᵥ b j = b j ⬝ᵥ x *ᵥ b i := by
    intro x hx i j
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hsym x hx]
  let f : W →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun x p => b p.1.1 ⬝ᵥ x.1 *ᵥ b p.1.2
      map_add' := fun x y => by
        ext p; simp only [Submodule.coe_add, add_mulVec, dotProduct_add, Pi.add_apply]
      map_smul' := fun c x => by
        ext p; simp only [Submodule.coe_smul, smul_mulVec, dotProduct_smul, Pi.smul_apply, RingHom.id_apply] }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have all : ∀ i j, b i ⬝ᵥ x.1 *ᵥ b j = 0 := by
      have low : ∀ i j, i ≤ j → b i ⬝ᵥ x.1 *ᵥ b j = 0 := by
        intro i j hij
        by_cases hz : (i, j) ∈ Z
        · exact h0 x.1 x.2 _ hz
        · exact congrFun hx ⟨(i, j), mem_filter.2 ⟨mem_univ _, hz, hij⟩⟩
      intro i j
      rcases le_total i j with h | h
      · exact low i j h
      · rw [pair x.1 x.2]; exact low j i h
    have v0 : ∀ j, x.1 *ᵥ b j = 0 := by
      intro j
      let φ : (Fin s → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun y => y ⬝ᵥ (x.1 *ᵥ b j)
          map_add' := fun _ _ => add_dotProduct _ _ _
          map_smul' := fun _ _ => smul_dotProduct _ _ _ }
      have hφ : φ = 0 := b.ext fun i => all i j
      ext i
      have := LinearMap.congr_fun hφ (Pi.single i 1)
      simpa [φ] using this
    have : x.1.mulVecLin = 0 := b.ext fun j => by rw [mulVecLin_apply, v0]; rfl
    apply Subtype.ext
    exact Matrix.toLin'.injective (this.trans (map_zero _).symm)
  have h1 : finrank ℚ W ≤ T.card := by
    have := LinearMap.finrank_le_finrank_of_injective finj
    rwa [finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  let T' : Finset (Fin s × Fin s) := T.map (Equiv.prodComm _ _).toEmbedding
  have mT' : ∀ p, p ∈ T' ↔ p ∉ Z ∧ p.2 ≤ p.1 := by
    intro p
    simp only [T', T, mem_map_equiv, mem_filter, mem_univ, true_and]
    refine and_congr ⟨fun h hp => h (hZ _ hp), fun h hp => h ?_⟩ Iff.rfl
    have := hZ _ hp; simpa using this
  have c1 : T'.card = T.card := card_map _
  have c2 : (T ∪ T').card + (T ∩ T').card = T.card + T'.card := card_union_add_card_inter _ _
  have c3 : (T ∪ T').card + Z.card ≤ s^2 := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun p hp hz => by
      rcases mem_union.1 hp with h | h
      · exact (mem_filter.1 h).2.1 hz
      · exact ((mT' p).1 h).1 hz)]
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  have c4 : (T ∩ T').card ≤ s := by
    refine (card_le_card_of_injOn (t := (univ : Finset (Fin s))) Prod.fst (fun _ _ => mem_univ _) ?_).trans
      (by simp)
    intro p hp q hq h
    have eqd : ∀ p ∈ (T ∩ T' : Finset _), p.1 = p.2 := fun p hp =>
      le_antisymm (mem_filter.1 (mem_inter.1 hp).1).2.2 ((mT' p).1 (mem_inter.1 hp).2).2
    exact Prod.ext h ((eqd p hp).symm.trans (h.trans (eqd q hq)))
  omega

theorem linear_card (W : Submodule ℚ (Matrix (Fin s) (Fin s) ℚ)) (𝒰 : Finset (Board s))
    (h : ∀ U ∈ 𝒰, ∀ U' ∈ 𝒰, rational U - rational U' ∈ W) : 𝒰.card ≤ 2 ^ finrank ℚ W := by
  let e : Matrix (Fin s) (Fin s) ℚ ≃ₗ[ℚ] (Fin (s*s) → ℚ) :=
    { toFun := fun x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun y => Matrix.of fun i j => y (finProdFinEquiv (i, j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by ext i j; simp
      right_inv := fun y => by
        ext k
        change y (finProdFinEquiv (finProdFinEquiv.symm k)) = y k
        rw [Equiv.apply_symm_apply] }
  have := binary_le (W.map (e : Matrix (Fin s) (Fin s) ℚ →ₗ[ℚ] (Fin (s*s) → ℚ))) 𝒰 (fun U => e (rational U))
    (fun U _ U' _ hUU => rational_inj (e.injective hUU))
    (fun U _ k => by
      change (if _ then (1:ℚ) else 0) = 0 ∨ (if _ then (1:ℚ) else 0) = 1
      split_ifs <;> simp)
    (fun U hU U' hU' => ⟨_, h U hU U' hU', by simp [map_sub]⟩)
  rwa [LinearEquiv.finrank_map_eq] at this

/-- Fixing the pairing of two subspaces. -/
theorem count_cross (A B : Submodule ℚ (Fin s → ℚ)) (𝒰 : Finset (Board s))
    (hs : ∀ U ∈ 𝒰, ∀ i j, U i j = U j i)
    (h : ∀ U ∈ 𝒰, ∀ U' ∈ 𝒰, ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ (rational U - rational U') *ᵥ b = 0) :
    ∃ k, 𝒰.card ≤ 2^k ∧ 2*k + 2*(finrank ℚ A * finrank ℚ B) ≤
      s^2 + s + (finrank ℚ (A ⊓ B : Submodule ℚ (Fin s → ℚ)))^2 := by
  obtain ⟨b, I, J, cI, cJ, hI, hJ⟩ := adapted A B
  let W : Submodule ℚ (Matrix (Fin s) (Fin s) ℚ) :=
    { carrier := {x | xᵀ = x ∧ ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ x *ᵥ b = 0}
      add_mem' := fun {x y} hx hy => ⟨by rw [transpose_add, hx.1, hy.1], fun a ha b hb => by
        rw [add_mulVec, dotProduct_add, hx.2 a ha b hb, hy.2 a ha b hb, add_zero]⟩
      zero_mem' := ⟨transpose_zero, fun a _ b _ => by simp⟩
      smul_mem' := fun c x hx => ⟨by rw [transpose_smul, hx.1], fun a ha b hb => by
        rw [smul_mulVec, dotProduct_smul, hx.2 a ha b hb, smul_zero]⟩ }
  have wsym : ∀ x ∈ W, xᵀ = x := fun x hx => hx.1
  have hc := linear_card W 𝒰 fun U hU U' hU' => ⟨by rw [transpose_sub, rational_symm (hs U hU), rational_symm (hs U' hU')], h U hU U' hU'⟩
  refine ⟨_, hc, ?_⟩
  have hd := con_dim b W wsym (I ×ˢ J ∪ J ×ˢ I) (by
    intro p hp
    simp only [mem_union, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    tauto) (by
    intro x hx p hp
    rcases mem_union.1 hp with hp | hp
    · exact hx.2 _ (hI _ (mem_product.1 hp).1) _ (hJ _ (mem_product.1 hp).2)
    · rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hx.1]
      exact hx.2 _ (hI _ (mem_product.1 hp).2) _ (hJ _ (mem_product.1 hp).1))
  have c1 := card_union_add_card_inter (I ×ˢ J) (J ×ˢ I)
  have c2 : (I ×ˢ J ∩ J ×ˢ I).card ≤ (finrank ℚ (A ⊓ B : Submodule ℚ (Fin s → ℚ)))^2 := by
    calc _ ≤ ((I ∩ J) ×ˢ (I ∩ J)).card := card_le_card fun p hp => by
          simp only [mem_inter, mem_product] at hp ⊢; tauto
      _ = (I ∩ J).card^2 := by rw [card_product, sq]
      _ ≤ _ := Nat.pow_le_pow_left (inter_card b hI hJ) 2
  rw [card_product, card_product, cI, cJ, mul_comm (finrank ℚ B)] at c1
  omega

/-- Fixing both self pairings. -/
theorem count_self (A B : Submodule ℚ (Fin s → ℚ)) (𝒰 : Finset (Board s))
    (hs : ∀ U ∈ 𝒰, ∀ i j, U i j = U j i)
    (h : ∀ U ∈ 𝒰, ∀ U' ∈ 𝒰, (∀ a ∈ A, ∀ b ∈ A, a ⬝ᵥ (rational U - rational U') *ᵥ b = 0) ∧
      ∀ a ∈ B, ∀ b ∈ B, a ⬝ᵥ (rational U - rational U') *ᵥ b = 0) :
    ∃ k, 𝒰.card ≤ 2^k ∧ 2*k + (finrank ℚ A)^2 + (finrank ℚ B)^2 ≤
      s^2 + s + (finrank ℚ (A ⊓ B : Submodule ℚ (Fin s → ℚ)))^2 := by
  obtain ⟨b, I, J, cI, cJ, hI, hJ⟩ := adapted A B
  let W : Submodule ℚ (Matrix (Fin s) (Fin s) ℚ) :=
    { carrier := {x | xᵀ = x ∧ (∀ a ∈ A, ∀ b ∈ A, a ⬝ᵥ x *ᵥ b = 0) ∧ ∀ a ∈ B, ∀ b ∈ B, a ⬝ᵥ x *ᵥ b = 0}
      add_mem' := fun {x y} hx hy => ⟨by rw [transpose_add, hx.1, hy.1], fun a ha b hb => by
        rw [add_mulVec, dotProduct_add, hx.2.1 a ha b hb, hy.2.1 a ha b hb, add_zero], fun a ha b hb => by
        rw [add_mulVec, dotProduct_add, hx.2.2 a ha b hb, hy.2.2 a ha b hb, add_zero]⟩
      zero_mem' := ⟨transpose_zero, fun a _ b _ => by simp, fun a _ b _ => by simp⟩
      smul_mem' := fun c x hx => ⟨by rw [transpose_smul, hx.1], fun a ha b hb => by
        rw [smul_mulVec, dotProduct_smul, hx.2.1 a ha b hb, smul_zero], fun a ha b hb => by
        rw [smul_mulVec, dotProduct_smul, hx.2.2 a ha b hb, smul_zero]⟩ }
  have wsym : ∀ x ∈ W, xᵀ = x := fun x hx => hx.1
  have hc := linear_card W 𝒰 fun U hU U' hU' => ⟨by rw [transpose_sub, rational_symm (hs U hU), rational_symm (hs U' hU')], h U hU U' hU'⟩
  refine ⟨_, hc, ?_⟩
  have hd := con_dim b W wsym (I ×ˢ I ∪ J ×ˢ J) (by
    intro p hp
    simp only [mem_union, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    tauto) (by
    intro x hx p hp
    rcases mem_union.1 hp with hp | hp
    · exact hx.2.1 _ (hI _ (mem_product.1 hp).1) _ (hI _ (mem_product.1 hp).2)
    · exact hx.2.2 _ (hJ _ (mem_product.1 hp).1) _ (hJ _ (mem_product.1 hp).2))
  have c1 := card_union_add_card_inter (I ×ˢ I) (J ×ˢ J)
  have c2 : (I ×ˢ I ∩ J ×ˢ J).card ≤ (finrank ℚ (A ⊓ B : Submodule ℚ (Fin s → ℚ)))^2 := by
    calc _ ≤ ((I ∩ J) ×ˢ (I ∩ J)).card := card_le_card fun p hp => by
          simp only [mem_inter, mem_product] at hp ⊢; tauto
      _ = (I ∩ J).card^2 := by rw [card_product, sq]
      _ ≤ _ := Nat.pow_le_pow_left (inter_card b hI hJ) 2
  rw [card_product, card_product, cI, cJ, ← sq, ← sq] at c1
  omega

end FiniteMath.SymmBlockRank
