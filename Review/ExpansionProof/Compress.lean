module

public import Review.ExpansionProof.CompressEventually
public import Review.ExpansionProof.LawBridge

@[expose] public section

/-! # Localization of a compressible projected normal

The target subspace is fixed before sampling. The head probabilities are
uniform in the labels and in the prescribed subspace of bounded dimension.
The support size and compression parameters precede the dimension bounds.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset FiniteMath.Review Compression
open scoped Classical

variable {m l : ℕ}

def columnBlock (x : Sample m l) : Block m l := optBlock l m (transpose x)

theorem prob_columnBlock (ρ δ : ℝ) (P : Block m l → Prop) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => P (columnBlock x)) =
      Tikhomirov.prob (arr ρ δ m l) P := by
  unfold columnBlock
  rw [prob_transpose (fun y => P (optBlock l m y)), prob_optBlock]
  simp only [ExpansionProjection.eventMass, ExpansionProjection.mass, ExpansionProjection.entry_eq]
  rfl

theorem compressible_iff (α ν : ℝ) (V : Target l) (x : Sample m l) :
    Compressible α ν V x ↔ FitsComp α ν V (columnBlock x) := by
  unfold Compressible FitsComp
  apply exists_congr
  intro u
  have he : (_root_.RareZero.ternaryRealMat (columnBlock x)).mulVec u =
      (fun j => ∑ i, (vector (x j) i : ℝ) * u i) := by
    unfold columnBlock
    rw [ternaryRealMat_optBlock]
    rfl
  rw [he, ← and_assoc]
  apply and_congr_left'
  constructor
  · rintro ⟨hu,h⟩
    refine ⟨hu, ?_⟩
    by_contra hbad
    apply h
    refine ⟨hu, ?_⟩
    intro y hy
    exact lt_of_not_ge fun hd => hbad ⟨y,hy,hd⟩
  · rintro ⟨hu,y,hy,hd⟩
    exact ⟨hu, fun h => (not_lt.mpr hd) (h.2 y hy)⟩

/-- Scalar localization with arbitrary small exceptional base and any head
base strictly greater than one half, for biased rare-zero matrices. -/
theorem localization_target : LocalizationTarget := by
  intro T c ζ hT hc hz
  obtain ⟨α,ν,H,hα,hα',hν,hν',h⟩ := eventually_localized T c ζ hT hc hz
  refine ⟨α,ν,H,hα,hα',hν,hν',?_⟩
  intro J k
  obtain ⟨N,hN⟩ := h J k
  refine ⟨N, ?_⟩
  intro m l hm hml hlm ρ δ hρ hρ' hδ ht V hk
  obtain ⟨E,he,hb⟩ := hN m l hm hml hlm ρ δ hρ hρ' hδ ht V hk
  refine ⟨fun I x => E I (columnBlock x), ?_, ?_⟩
  · intro I hi
    refine ⟨(prob_columnBlock ρ δ (E I)).le.trans (he I hi).1, ?_⟩
    intro x y hxy
    apply (he I hi).2
    intro j i hin
    exact congrArg optLetter (hxy j i hin)
  · simp only [compressible_iff]
    exact (prob_columnBlock ρ δ
      (fun A => FitsComp α ν V A ∧ ¬∃ I, I.card ≤ H ∧ E I A)).le.trans hb

end FiniteMath.Boundary
end
