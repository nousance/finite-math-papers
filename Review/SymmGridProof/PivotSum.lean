module

public import Review.SymmGridProof.Complete
public import Review.SymmWeightProof.PivotSum

@[expose] public section

/-! # Weighted tables by pivot and columns -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when loss loss_nonneg Regime dens lights costC pow_two
  costC_nonneg family_mass label_mass heavy_dense lossC batchC sum_le_inj sum_cover rankLoss)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {n s d q n₀ c₀ : ℕ}
  {β B κ : ℝ}

theorem table_split {a : ℝ} {σ : Fin n → Fin n → Γ.Sym → ℝ} (hσ : IsSym Γ a σ) (X : Tab Γ n)
    (hX : ∀ i j, X i j = Γ.opp (X j i)) {R : ℕ} (f : Fin s → Fin n) (g : Fin R → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) :
    bwt σ X ≤ bwt (fun i j => σ (f i) (f j)) (fun i j => X (f i) (f j)) *
      ∏ j, wgt (fun k => σ (f k) (g j)) (fun k => X (f k) (g j)) := by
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
  refine (prod_sub_le (F := cell σ (symAt X)) (fun z => hσ.cell_nonneg _ z) (fun z => hσ.cell_le_one _ z)
    ψ hψ).trans (le_of_eq ?_)
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · refine prod_congr rfl fun z _ => ?_
    induction z with
    | _ i j =>
      refine Eq.trans ?_ (cell_mk (hσ.comap hf) (U := fun i j => X (f i) (f j)) (fun i j => hX _ _) i j).symm
      exact cell_mk hσ hX (f i) (f j)
  · refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
    exact cell_mk hσ hX (f k) (g j)

theorem pivot_mass {a : ℝ} (hsn : s ≤ n) {σ : Fin n → Fin n → Γ.Sym → ℝ} (hσ : IsSym Γ a σ) (W : ℝ)
    (hW : ∀ (f : Fin s → Fin n) (g : Fin (n-s) → Fin n), Function.Injective f → Function.Injective g →
      (∀ i j, f i ≠ g j) → ∑ U ∈ pivots Γ s, bwt (fun i j => σ (f i) (f j)) U *
        compMass U (n-s) (fun j k => σ (f k) (g j)) ≤ W) :
    ∑ X ∈ family Γ n s true, bwt σ X ≤ (n.choose s : ℝ) * W := by
  let L : Finset (Fin n) → Finset (Tab Γ n) := fun I => (family Γ n s true).filter fun X =>
    ∃ c : I.card = s, IsUnit ((entries Γ X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c)) ∧
      entries Γ X = (entries Γ X).submatrix id (I.orderEmbOfFin c) *
        ((entries Γ X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c))⁻¹ *
          (entries Γ X).submatrix (I.orderEmbOfFin c) id
  refine (sum_cover _ (powersetCard s (univ : Finset (Fin n))) L _ hσ.bwt_nonneg fun X hX => ?_).trans ?_
  · have hX' := hX
    simp only [family, mem_filter, mem_univ, true_and, ite_true] at hX'
    obtain ⟨I, c, h1, h2⟩ := exists_pivot X hX'.1 hX'.2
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
    rw [← sum_sigma (pivots Γ s) (fun U => (univ : Finset (Fin (n-s) → Word Γ s)).filter
        (fun z => ∀ i j, i < j → Compatible Γ U (z i) (z j)))
      (fun q => bwt (fun i j => σ (I.orderEmbOfFin c i) (I.orderEmbOfFin c j)) q.1 *
        ∏ j, wgt (fun k => σ (I.orderEmbOfFin c k) (Iᶜ.orderEmbOfFin dI j)) (q.2 j))]
    refine sum_le_inj _ _ (fun X => (⟨fun a b => X (I.orderEmbOfFin c a) (I.orderEmbOfFin c b),
      fun j k => X (I.orderEmbOfFin c k) (Iᶜ.orderEmbOfFin dI j)⟩ :
        (_ : Tab Γ s) × (Fin (n-s) → Word Γ s))) ?_ ?_ _ _
      (fun y => mul_nonneg ((hσ.comap (I.orderEmbOfFin c).injective).bwt_nonneg _)
        (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun k _ => hσ.nonneg _ _ _)) ?_
    · intro X hX
      obtain ⟨hX, c', hu, hf⟩ := mem_filter.1 hX
      have hs : ∀ i j, X i j = Γ.opp (X j i) := (mem_filter.1 hX).2.1
      refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, fun i j => hs _ _, hu⟩,
        mem_filter.2 ⟨mem_univ _, fun i j _ => ?_⟩⟩
      have := entry_eq X hs _ hf (Iᶜ.orderEmbOfFin dI i) (Iᶜ.orderEmbOfFin dI j)
      refine ⟨Γ.opp (X (Iᶜ.orderEmbOfFin dI i) (Iᶜ.orderEmbOfFin dI j)), ?_⟩
      rw [Γ.val_opp]
      change _ = Γ.ε * entries Γ X _ _
      rw [this, ← mul_assoc, Γ.sq, one_mul]
    · intro X hX Y hY e
      obtain ⟨hX, _, -, hf⟩ := mem_filter.1 hX
      obtain ⟨hY, _, -, hg⟩ := mem_filter.1 hY
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      exact determined X Y (mem_filter.1 hX).2.1 (mem_filter.1 hY).2.1 I I rfl c c dI dI hf hg e.1 e.2
    · intro X hX
      exact table_split hσ X (mem_filter.1 (mem_filter.1 hX).1).2.1 _ _ (I.orderEmbOfFin c).injective
        (Iᶜ.orderEmbOfFin dI).injective hne
  refine (sum_le_sum per).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]


end FiniteMath.SymmGrid
