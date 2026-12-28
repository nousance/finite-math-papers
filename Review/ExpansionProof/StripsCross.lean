module

public import Review.ExpansionProof.StripsSupport

@[expose] public section

/-! # Disjoint tests for simultaneous left and right occurrences -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Strips
open scoped Classical

variable {m l : ℕ} {r p b : ℝ}

/-- Keep all row tests, restricting them to the columns active in U.
The other columns are available for independent V tests in their entirety. -/
theorem opposite_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h : r + p + b = 1) (V : Core.Space m) (U : Core.Space l) :
    prob r p b (fun x => occurs V x ∧ occurs U (transpose x)) ≤
      actual r p b V ^ (l - (active U).card) * actual r p b U ^ m := by
  let I := active U
  let s : Entry m Iᶜ.card → Entry m l := Prod.map (labels Iᶜ) id
  let t : Entry I.card m → Entry m l := fun j => (labels I j.2, j.1)
  have hs : Function.Injective s := (labels Iᶜ).injective.prodMap Function.injective_id
  have ht : Function.Injective t := by
    intro i j h'
    exact Prod.ext (congrArg Prod.snd h') ((labels I).injective (congrArg Prod.fst h'))
  have hne (i : Entry m Iᶜ.card) (j : Entry I.card m) : s i ≠ t j := by
    intro h'
    have he : labels Iᶜ i.1 = labels I j.2 := congrArg Prod.fst h'
    exact mem_compl.mp (labels_mem Iᶜ i.1) (he.symm ▸ labels_mem I j.2)
  let Q := fun y : Sample I.card m => ∀ i, activeTest U (y i)
  have hQ : prob r p b Q = actual r p b U ^ m := by
    rw [actual_restrict h U]
    exact prob_all_col m (activeTest U)
  have hcard : Iᶜ.card = l - (active U).card := by rw [card_compl, Fintype.card_fin]
  calc
    _ ≤ prob r p b (fun x => occurs V (readBlock s x) ∧ Q (readBlock t x)) := by
      apply prob_mono hr hp hb
      rintro x ⟨hV, hU⟩
      exact ⟨fun j => hV (labels Iᶜ j), fun i => (activeTest_iff U (transpose x i)).mpr (hU i)⟩
    _ = prob r p b (occurs V (l := Iᶜ.card)) * prob r p b Q :=
      prob_blocks_and h hs ht hne (occurs V) Q
    _ = _ := by rw [prob_occurs, hQ, hcard]

end FiniteMath.Boundary.Expansion
end
