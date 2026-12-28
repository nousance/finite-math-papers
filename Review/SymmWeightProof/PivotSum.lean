module

public import Review.SymmWeightProof.Complete

@[expose] public section

/-! # Weighted tables by pivot and columns -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

theorem sum_cover {A ι : Type} (S : Finset A) (T : Finset ι) (L : ι → Finset A) (f : A → ℝ)
    (f0 : ∀ x, 0 ≤ f x) (hc : ∀ x ∈ S, ∃ i ∈ T, x ∈ L i) :
    ∑ x ∈ S, f x ≤ ∑ i ∈ T, ∑ x ∈ L i, f x := by
  have w0 : ∀ i x, 0 ≤ if x ∈ L i then f x else 0 := fun i x => by
    split
    · exact f0 x
    · exact le_rfl
  calc ∑ x ∈ S, f x ≤ ∑ x ∈ S, ∑ i ∈ T, if x ∈ L i then f x else 0 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨i, hi, h⟩ := hc x hx
        refine le_trans ?_ (single_le_sum (fun i _ => w0 i x) hi)
        rw [ite_eq_left h]
    _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.1 hx).2) fun x _ _ => f0 x

variable {n s : ℕ} {a : ℝ}

theorem table_split {σ : Sym2 (Fin n) → Bool → ℝ} (hσ : IsSym a σ) (X : Board n)
    (hX : ∀ i j, X i j = X j i) {R : ℕ} (f : Fin s → Fin n) (g : Fin R → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) :
    bwt σ X ≤ bwt (fun z => σ (z.map f)) (fun i j => X (f i) (f j)) *
      ∏ j, wgt (fun k => σ s(f k, g j)) (fun k => X (f k) (g j)) := by
  let ψ : Sym2 (Fin s) ⊕ (Fin R × Fin s) → Sym2 (Fin n) :=
    Sum.elim (Sym2.map f) fun q => s(f q.2, g q.1)
  have hψ : Function.Injective ψ := by
    refine (Sym2.map.injective hf).sumElim ?_ ?_
    · rintro ⟨j, k⟩ ⟨j', k'⟩ h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (hg h2) (hf h1)
      · exact absurd h1 (hfg _ _)
    · rintro z ⟨j, k⟩ h
      have : g j ∈ Sym2.map f z := by rw [h]; exact Sym2.mem_mk_right _ _
      obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 this
      exact hfg _ _ hy
  refine (prod_sub_le (F := fun z => σ z (bitAt X z)) (fun z => hσ.nonneg _ _) (fun z => hσ.le_one _ _)
    ψ hψ).trans (le_of_eq ?_)
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · refine prod_congr rfl fun z _ => ?_
    induction z with
    | _ i j =>
      rw [bitAt_mk fun i j => hX _ _]
      change σ s(f i, f j) (bitAt X s(f i, f j)) = _
      rw [bitAt_mk hX]; rfl
  · refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
    change σ s(f k, g j) (bitAt X s(f k, g j)) = _
    rw [bitAt_mk hX]

theorem IsSym.comap {σ : Sym2 (Fin n) → Bool → ℝ} (h : IsSym a σ) {f : Fin s → Fin n}
    (hf : Function.Injective f) : IsSym a fun z => σ (z.map f) :=
  ⟨fun _ => h.nonneg _, fun _ => h.le_one _, fun z hz => h.total _ fun h' => hz (by
    induction z with
    | _ i j =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h'
      rw [Sym2.mk_isDiag_iff]; exact hf h')⟩

theorem pivot_mass (hsn : s ≤ n) (hollow : Bool) {σ : Sym2 (Fin n) → Bool → ℝ} (hσ : IsSym a σ) (W : ℝ)
    (hW : ∀ (f : Fin s → Fin n) (g : Fin (n-s) → Fin n), Function.Injective f → Function.Injective g →
      (∀ i j, f i ≠ g j) → ∑ U ∈ pivots s, bwt (fun z => σ (z.map f)) U *
        compMass U (n-s) (fun j k => σ s(f k, g j)) ≤ W) :
    ∑ X ∈ family n s hollow true, bwt σ X ≤ (n.choose s : ℝ) * W := by
  let L : Finset (Fin n) → Finset (Board n) := fun I => (family n s hollow true).filter fun X =>
    ∃ c : I.card = s, IsUnit ((rational X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c)) ∧
      rational X = (rational X).submatrix id (I.orderEmbOfFin c) *
        ((rational X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c))⁻¹ *
          (rational X).submatrix (I.orderEmbOfFin c) id
  refine (sum_cover _ (powersetCard s (univ : Finset (Fin n))) L _ hσ.bwt_nonneg fun X hX => ?_).trans ?_
  · have hX' := hX
    simp only [family, mem_filter, mem_univ, true_and, ite_true] at hX'
    obtain ⟨I, c, h1, h2⟩ := exists_pivot X hX'.1.1 hX'.2
    exact ⟨I, mem_powersetCard.2 ⟨subset_univ _, c⟩, mem_filter.2 ⟨hX, c, h1, h2⟩⟩
  have per : ∀ I ∈ powersetCard s (univ : Finset (Fin n)), ∑ X ∈ L I, bwt σ X ≤ W := by
    intro I hI
    have c := (mem_powersetCard.1 hI).2
    have dI : Iᶜ.card = n - s := by rw [card_compl, c, Fintype.card_fin]
    have hne : ∀ i j, I.orderEmbOfFin c i ≠ Iᶜ.orderEmbOfFin dI j := by
      intro i j e
      have h1 := orderEmbOfFin_mem I c i
      have h2 := orderEmbOfFin_mem Iᶜ dI j
      rw [← e, mem_compl] at h2; exact h2 h1
    refine le_trans ?_ (hW (I.orderEmbOfFin c) (Iᶜ.orderEmbOfFin dI) (I.orderEmbOfFin c).injective
      (Iᶜ.orderEmbOfFin dI).injective hne)
    unfold compMass
    simp only [mul_sum]
    rw [← sum_sigma (pivots s) (fun U => (univ : Finset (Fin (n-s) → Cube s)).filter
        (fun z => ∀ i j, i < j → Compatible U (z i) (z j)))
      (fun q => bwt (fun z => σ (z.map (I.orderEmbOfFin c))) q.1 *
        ∏ j, wgt (fun k => σ s(I.orderEmbOfFin c k, Iᶜ.orderEmbOfFin dI j)) (q.2 j))]
    refine sum_le_inj _ _ (fun X => (⟨fun a b => X (I.orderEmbOfFin c a) (I.orderEmbOfFin c b),
      fun j k => X (I.orderEmbOfFin c k) (Iᶜ.orderEmbOfFin dI j)⟩ :
        (_ : Board s) × (Fin (n-s) → Cube s))) ?_ ?_ _ _
      (fun y => mul_nonneg (Finset.prod_nonneg fun z _ => hσ.nonneg _ _)
        (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun k _ => hσ.nonneg _ _)) ?_
    · intro X hX
      obtain ⟨hX, c', hu, hf⟩ := mem_filter.1 hX
      have hs : ∀ i j, X i j = X j i := (mem_filter.1 hX).2.1.1
      refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨fun i j => hs _ _, by simp⟩, hu⟩,
        mem_filter.2 ⟨mem_univ _, fun i j _ => ?_⟩⟩
      have := entry_eq X hs _ hf (Iᶜ.orderEmbOfFin dI i) (Iᶜ.orderEmbOfFin dI j)
      unfold Compatible
      rw [← this]
      simp only [rational, Matrix.of_apply]
      split <;> simp
    · intro X hX Y hY e
      obtain ⟨hX, _, -, hf⟩ := mem_filter.1 hX
      obtain ⟨hY, _, -, hg⟩ := mem_filter.1 hY
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      exact determined X Y (mem_filter.1 hX).2.1.1 (mem_filter.1 hY).2.1.1 I I rfl c c dI dI hf hg e.1 e.2
    · intro X hX
      exact table_split hσ X (mem_filter.1 (mem_filter.1 hX).1).2.1.1 _ _ (I.orderEmbOfFin c).injective
        (Iᶜ.orderEmbOfFin dI).injective hne
  refine (sum_le_sum per).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

end FiniteMath.SymmWeight
