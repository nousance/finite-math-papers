module

public import Review.SymmFirstProof.Labelled
public import Review.SymmCountEncodingProof.Bordered

@[expose] public section

/-! # The rows and columns of an omitted index as affine images of its word -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmFirst
open FiniteMath.SymmCount Finset Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {s d : ℕ}

theorem affine_matrix {J : Type} [Fintype J] (G : Finset (Fin s))
    (L : (Fin s → ZMod q) →ₗ[ZMod q] (J → ZMod q)) (a : J → ZMod q) (κ : ↥G → J)
    (hκ : ∀ v k, L v (κ k) = v k.1) :
    ∃ A : Matrix (↥G ⊕ Unit) J (ZMod q),
      (∀ x : ↥G → Bool, withOne q x ᵥ* A = L (spread (ZMod q) x) + a) ∧ Fintype.card ↥G ≤ A.rank := by
  let A : Matrix (↥G ⊕ Unit) J (ZMod q) :=
    Matrix.of (Sum.elim (fun k => L (Pi.single k.1 1)) fun _ => a)
  refine ⟨A, fun x => ?_, ?_⟩
  · have e : spread (ZMod q) x = ∑ k : ↥G, (if x k then (1 : ZMod q) else 0) • (Pi.single k.1 (1 : ZMod q)) := by
      ext i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ G
      · rw [sum_eq_single (⟨i, hi⟩ : ↥G)]
        · simp [spread, hi]
        · intro k _ hk
          have : i ≠ k.1 := fun h => hk (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (mem_univ _) h
      · rw [sum_eq_zero]
        · simp [spread, hi]
        · intro k _
          have : i ≠ k.1 := fun h => hi (h ▸ k.2)
          simp [this]
    rw [e, map_sum]
    ext j
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, withOne, Sum.elim_inl, Sum.elim_inr, A,
      Matrix.of_apply, Finset.univ_unique, sum_singleton, one_mul, Pi.add_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]
  · have h : A.submatrix Sum.inl κ = 1 := by
      ext i k
      change L (Pi.single i.1 1) (κ k) = _
      rw [hκ, Matrix.one_apply, Pi.single_apply]
      by_cases h : i = k
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h'.symm)]
    have := rank_submatrix_le A Sum.inl κ
    rwa [h, rank_one] at this

theorem kept_mem₁ {A T Δ₂ Δ₁ : Finset (Fin s)} (h1 : Δ₁ ⊆ Aᶜ \ T) {i : Fin s}
    (hi : i ∈ kept A T Δ₂ Δ₁) : i ∈ (T ∪ Δ₁)ᶜ := by
  have := @h1 i
  simp only [kept, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at *; tauto

theorem kept_mem₂ {A T Δ₂ Δ₁ : Finset (Fin s)} (h2 : Δ₂ ⊆ A \ T) {i : Fin s}
    (hi : i ∈ kept A T Δ₂ Δ₁) : i ∈ (T ∪ Δ₂)ᶜ := by
  have := @h2 i
  simp only [kept, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at *; tauto

/-- A half of the coordinates is read off, the others are fixed linear forms in the word and a
fixed border row. -/
def linearHalf (K G G' : Finset (Fin s)) (w : ↥G → (↥G' ⊕ Fin d) → ZMod q) :
    (Fin s → ZMod q) →ₗ[ZMod q] (↥G ⊕ Fin d → ZMod q) where
  toFun v := Sum.elim (fun i => if i.1 ∈ K then v i.1 else w i ⬝ᵥ Sum.elim (fun r => v r.1) 0) 0
  map_add' v v' := by
    ext (i | j)
    · have : (Sum.elim (fun r : ↥G' => (v+v') r.1) 0 : ↥G' ⊕ Fin d → ZMod q) =
          Sum.elim (fun r => v r.1) 0 + Sum.elim (fun r => v' r.1) 0 := by
        ext (r | r) <;> simp
      by_cases h : i.1 ∈ K
      · simp [h]
      · simp only [Sum.elim_inl, h, ite_false, Pi.add_apply]; rw [← dotProduct_add, ← this]; rfl
    · simp
  map_smul' t v := by
    ext (i | j)
    · have : (Sum.elim (fun r : ↥G' => (t • v) r.1) 0 : ↥G' ⊕ Fin d → ZMod q) =
          t • Sum.elim (fun r => v r.1) 0 := by
        ext (r | r) <;> simp
      by_cases h : i.1 ∈ K
      · simp [h]
      · simp only [Sum.elim_inl, h, ite_false, Pi.smul_apply, RingHom.id_apply]
        rw [← dotProduct_smul, ← this]; rfl
    · simp

theorem row_matrix (K G G' : Finset (Fin s)) (hK : ∀ i ∈ K, i ∈ G) (w : ↥G → (↥G' ⊕ Fin d) → ZMod q)
    (β β' : Fin d → ZMod q) :
    ∃ A : Matrix (↥K ⊕ Unit) (↥G ⊕ Fin d) (ZMod q), Fintype.card ↥K ≤ A.rank ∧
      ∀ x : ↥K → Bool, withOne q x ᵥ* A = Sum.elim (fun i => if i.1 ∈ K then spread (ZMod q) x i.1 else
        w i ⬝ᵥ Sum.elim (fun r => spread (ZMod q) x r.1) β) β' := by
  obtain ⟨A, h1, h2⟩ := affine_matrix K (linearHalf (d := d) K G G' w)
    (Sum.elim (fun i => if i.1 ∈ K then 0 else w i ⬝ᵥ Sum.elim 0 β) β')
    (fun k => Sum.inl ⟨k.1, hK _ k.2⟩) (fun v k => by
      change (if k.1 ∈ K then _ else _) = _
      exact ite_eq_left k.2)
  refine ⟨A, h2, fun x => ?_⟩
  rw [h1]
  ext (i | j)
  · have : (Sum.elim (fun r : ↥G' => spread (ZMod q) x r.1) β : ↥G' ⊕ Fin d → ZMod q) =
        Sum.elim (fun r => spread (ZMod q) x r.1) 0 + (Sum.elim 0 β : ↥G' ⊕ Fin d → ZMod q) := by
      ext (r | r) <;> simp
    by_cases h : i.1 ∈ K
    · simp [linearHalf, h]
    · simp only [linearHalf, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Sum.elim_inl, h, ite_false]
      rw [this, dotProduct_add]
  · simp [linearHalf]

/-- Two dense families of words for two omitted indices. -/
theorem fits_pair {η γ C₀ : ℝ} (h2 : TwoSets q η γ C₀) (γ0 : 0 ≤ γ)
    (U : Matrix (Fin s) (Fin s) (ZMod q)) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) (ZMod q))
    (A T Δ₂ Δ₁ : Finset (Fin s)) (hΔ₂ : Δ₂ ⊆ A \ T) (hΔ₁ : Δ₁ ⊆ Aᶜ \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) (ZMod q))
    (p1 : core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (c c' : Fin s)
    (S S' : Finset (↥(kept A T Δ₂ Δ₁) → Bool)) (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hd : η * (S.card * S'.card) < (((S ×ˢ S').filter fun t =>
      Fits U Λ₁ Λ₂ A T Δ₂ Δ₁ P c c' t.1 t.2).card : ℝ)) :
    (S.card : ℝ) * S'.card ≤
      C₀ * (2:ℝ)^((1+γ)*((Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℕ)+2)) := by
  obtain ⟨R, r1, r2⟩ := row_matrix (kept A T Δ₂ Δ₁) (T ∪ Δ₁)ᶜ (T ∪ Δ₂)ᶜ (fun i => kept_mem₁ hΔ₁)
    (fun i => Matrix.vecMul (fun k => bordered U Λ₁ Λ₂ (Sum.inl i.1) (withBorder d _ k)) P) (Λ₁ c) (Λ₂ c)
  obtain ⟨C, c1, c2⟩ := row_matrix (kept A T Δ₂ Δ₁) (T ∪ Δ₂)ᶜ (T ∪ Δ₁)ᶜ (fun i => kept_mem₂ hΔ₂)
    (fun i => P.mulVec (fun k => bordered U Λ₁ Λ₂ (withBorder d _ k) (Sum.inl i.1))) (Λ₂ c') (Λ₁ c')
  have er : ∀ x, rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x = withOne q x ᵥ* R := fun x => (r2 x).symm
  have ec : ∀ x, colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x = Cᵀ *ᵥ withOne q x := fun x => by
    rw [mulVec_transpose, c2]
    unfold colMap
    congr 1
    funext i
    split_ifs
    · rfl
    · exact dotProduct_comm _ _
  have ev : ∀ x y, rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x ⬝ᵥ P *ᵥ colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' y =
      withOne q x ⬝ᵥ (R * (P * Cᵀ)) *ᵥ withOne q y := by
    intro x y
    rw [er, ec, mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul]
  refine fibre h2 γ0 (R * (P * Cᵀ)) _ ?_ S S' hS hS' ?_
  · have h3 := sylvester R (P * Cᵀ)
    have h4 := rank_mul_le_right (core U Λ₁ Λ₂ T Δ₂ Δ₁) (P * Cᵀ)
    rw [← Matrix.mul_assoc, p1, Matrix.one_mul, rank_transpose] at h4
    omega
  · refine lt_of_lt_of_le hd (Nat.cast_le.2 (card_le_card fun t ht => ?_))
    obtain ⟨h3, h4⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨h3, ?_⟩
    rw [← ev]; exact h4

end FiniteMath.SymmFirst
