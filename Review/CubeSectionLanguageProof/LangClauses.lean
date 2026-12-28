module

public import Review.CubeSectionLanguageProof.LangFrame

@[expose] public section

/-! # Languages with and without (CA)

(CA) holds for affine relations and for relations of arity at most two, and it is a condition on each
relation separately. It fails for a relation that is full on one cylinder and not closed under
`x + y + z` on a parallel one, in particular for the clauses with three literals. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

theorem ca_mono {L L' : Set Relation} (h : L ⊆ L') (hL : CA L') : CA L := fun R hR => hL R (h hR)

theorem ca_union {L L' : Set Relation} (h : CA L) (h' : CA L') : CA (L ∪ L') := by
  rintro R (hR | hR)
  · exact h R hR
  · exact h' R hR

/-- Affine relations satisfy (CA): their minors and restrictions are affine. -/
theorem ca_affine {L : Set Relation} (h : ∀ R ∈ L, IsAffine R.tuples) : CA L := by
  intro R hR s p _ B _ _ β'
  rw [restrict_affine]
  exact (closed3_cons (h R hR) p).inter (closed3_cyl _ _)

/-- Relations of arity at most two satisfy (CA): a minor with two free coordinates has no others. -/
theorem ca_arity_two {L : Set Relation} (h : ∀ R ∈ L, R.arity ≤ 2) : CA L := by
  rintro R hR s p hp B hB ⟨β, hβ⟩ β'
  have hs : s ≤ R.arity := by simpa using Fintype.card_le_of_surjective p hp
  have h2 := h R hR
  have hB0 : B = ∅ := card_eq_zero.1 (by omega)
  subst hB0
  have : β' = β := Subsingleton.elim _ _
  rw [this, hβ, isAffine_iff]
  exact fun _ _ _ _ _ _ => trivial

/-- A relation that contains all tuples with the values `γ₀` on `B`, and three tuples that agree on `B`
but not their sum, does not satisfy (CA). -/
theorem not_ca_of {L : Set Relation} {R : Relation} (hR : R ∈ L) (B : Finset (Fin R.arity))
    (γ₀ : Fin R.arity → ZMod 2) (hfull : ∀ x, (∀ i ∈ B, x i = γ₀ i) → x ∈ R.tuples)
    (x y z : Fin R.arity → ZMod 2) (hx : x ∈ R.tuples) (hy : y ∈ R.tuples) (hz : z ∈ R.tuples)
    (hxy : ∀ i ∈ B, y i = x i) (hxz : ∀ i ∈ B, z i = x i) (h : x + y + z ∉ R.tuples) : ¬ CA L := by
  intro hL
  exact h (closed3_of_full hL hR id B (fun w hw => hfull w hw) x x ⟨hx, fun _ _ => rfl⟩
    y ⟨hy, hxy⟩ z ⟨hz, hxz⟩).1

/-- A clause with three literals does not satisfy (CA). -/
theorem not_ca_clause {L : Set Relation} {R : Relation} (hR : R ∈ L) (h3 : R.arity = 3)
    {ξ : Fin R.arity → ZMod 2} (h : R.tuples = {ξ}ᶜ) : ¬ CA L := by
  obtain ⟨r, h1, T⟩ := R
  simp only at h3 ξ h
  subst h3
  have hne : ∀ d : Fin 3 → ZMod 2, d ≠ 0 → ξ + d ∈ T := by
    intro d hd
    rw [h]
    exact fun hc => hd (by simpa using (hc : ξ + d = ξ))
  refine not_ca_of hR {0} (ξ + ![1,0,0]) ?_ (ξ + ![0,1,0]) (ξ + ![0,0,1]) (ξ + ![0,1,1])
    (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) ?_ ?_ ?_
  · intro x hx
    show x ∈ T
    rw [h]
    intro hc
    have h0 := hx 0 (mem_singleton_self 0)
    rw [(hc : x = ξ)] at h0
    revert h0
    show ξ 0 = ξ 0 + 1 → False
    generalize ξ 0 = a
    revert a; decide
  · intro i hi
    rw [mem_singleton.1 hi]
    rfl
  · intro i hi
    rw [mem_singleton.1 hi]
    rfl
  · show ξ + ![0,1,0] + (ξ + ![0,0,1]) + (ξ + ![0,1,1]) ∉ T
    have : ξ + ![0,1,0] + (ξ + ![0,0,1]) + (ξ + ![0,1,1]) = ξ := by
      revert ξ
      intro ξ _ _
      funext i
      simp only [Pi.add_apply]
      generalize ξ i = a
      revert a i
      decide
    rw [this, h]
    exact fun hc => hc rfl

end FiniteMath.Verification.CubeSectionLanguages.Lang
