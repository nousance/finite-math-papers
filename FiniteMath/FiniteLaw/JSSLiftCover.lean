module

public import FiniteMath.FiniteLaw.JSSLiftOrder
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# A polynomial family of layouts

Specify the ordered pivots and at most d other columns. Complete the
second set to size d and move it into the middle block. One permutation
for each injection from the r + d named positions suffices.
-/

noncomputable section
namespace JSS
open Finset
open scoped Classical

variable {n r a b d H W : ℕ}

/-- Before any columns are observed, fix a family of layouts that can
accommodate any d designated nonpivots in the middle block. -/
theorem lift_order_cover (hs : n = r + a + b + b) (hd : d ≤ b) :
    ∃ S : Finset (LiftOrder n r a b), S.card ≤ (n+1)^(r+d) ∧
      ∀ (I : Fin r ↪ Fin n) (T : Finset (Fin n)), T ⊆ (univ.image I)ᶜ → T.card ≤ d →
        ∃ E ∈ S, (∀ i, E.symm (.inl i) = I i) ∧
          (∀ j ∈ T, ∃ t : Fin b, E.symm (.inr (.inr (.inl t))) = j) := by
  let E₀ : LiftOrder n r a b := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega)
  let tag : Fin r ⊕ Fin d → Fin r ⊕ Fin a ⊕ Fin b ⊕ Fin b :=
    Sum.elim Sum.inl (fun i => .inr (.inr (.inl (Fin.castLE hd i))))
  have htag : Function.Injective tag := by
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> simp [tag, Fin.ext_iff]
  have hall (F : (Fin r ⊕ Fin d) ↪ Fin n) :
      ∃ E : LiftOrder n r a b, ∀ i, E.symm (tag i) = F i := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (E₀ ∘ F) tag
      (E₀.injective.comp F.injective) htag
    refine ⟨E₀.trans σ, fun i => ?_⟩
    rw [Equiv.symm_apply_eq]
    exact (hσ i).symm
  choose complete hcomplete using hall
  refine ⟨univ.image complete, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_univ]
    have hc : Fintype.card ((Fin r ⊕ Fin d) ↪ Fin n) ≤
        Fintype.card ((Fin r ⊕ Fin d) → Fin n) :=
      Fintype.card_le_of_injective (fun f => ⇑f) Function.Embedding.coe_injective
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at hc
    exact hc.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  · intro I T hT ht
    have hsize : d ≤ #((univ.image I)ᶜ) := by
      rw [card_compl, card_image_of_injective _ I.injective, card_univ,
        Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨U, hTU, hU, hu⟩ := exists_subsuperset_card_eq hT ht hsize
    let F : (Fin r ⊕ Fin d) ↪ Fin n := ⟨Sum.elim I (U.orderEmbOfFin hu), by
      rw [Sum.elim_injective]
      refine ⟨I.injective, (U.orderEmbOfFin hu).injective, ?_⟩
      intro i j hij
      exact (mem_compl.mp (hU (U.orderEmbOfFin_mem hu j)))
        (mem_image.mpr ⟨i, mem_univ _, hij⟩)⟩
    refine ⟨complete F, mem_image_of_mem complete (mem_univ F),
      fun i => hcomplete F (.inl i), ?_⟩
    intro j hj
    have hmem : j ∈ Set.range (U.orderEmbOfFin hu) := by
      rw [U.range_orderEmbOfFin hu]
      exact hTU hj
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨Fin.castLE hd i, hcomplete F (.inr i)⟩

/-- H witnesses for every nontrivial test fit in a common set of at most
H times the number of tests, outside the prescribed pivot positions. -/
theorem lift_hit_set {C : Type} [Fintype C] [Zero C] (I : Fin r ↪ Fin n)
    (hits : C → Fin n → Prop) [∀ χ, DecidablePred (hits χ)] (hw : r + H ≤ W)
    (hs : ∀ χ : C, χ ≠ 0 → W < #{j | hits χ j}) :
    ∃ T : Finset (Fin n), T ⊆ (univ.image I)ᶜ ∧ T.card ≤ H * Fintype.card C ∧
      ∀ χ : C, χ ≠ 0 → H ≤ #{j ∈ T | hits χ j} := by
  let U χ := (univ.filter (hits χ)) \ (univ.image I)
  have h (χ : C) : ∃ T ⊆ U χ, T.card ≤ H ∧ (χ ≠ 0 → T.card = H) := by
    by_cases hχ : χ = 0
    · exact ⟨∅, empty_subset _, by simp, fun hne => False.elim (hne hχ)⟩
    have hcard : H ≤ #(U χ) := by
      apply le_trans _ (le_card_sdiff _ _)
      rw [card_image_of_injective _ I.injective, card_univ, Fintype.card_fin]
      exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hw.trans (hs χ hχ).le)
    obtain ⟨T, ht, hT⟩ := exists_subset_card_eq hcard
    exact ⟨T, ht, hT.le, fun _ => hT⟩
  choose T hT hsize using h
  refine ⟨univ.biUnion T, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨χ, _, hχ⟩ := mem_biUnion.mp hj
    exact mem_compl.mpr (mem_sdiff.mp (hT χ hχ)).2
  · apply card_biUnion_le.trans
    calc
      ∑ χ, #(T χ) ≤ ∑ _χ : C, H := sum_le_sum fun χ _ => (hsize χ).1
      _ = H * Fintype.card C := by simp [Nat.mul_comm]
  · intro χ hχ
    rw [← (hsize χ).2 hχ]
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨χ, mem_univ _, hj⟩,
      (mem_filter.mp (mem_sdiff.mp (hT χ hj)).1).2⟩

end JSS
