module

public import Review.ExpansionProof.CoreIncidence
public import Review.ExpansionProof.CoreExpansion

@[expose] public section

/-!
# Normalized ternary directions of a signed copy system

A code records ordinary digits 0, 1 and 2, before the translation down by
one and the prescribed orientation at each coordinate. A zero in every block
fixes the translations. A digit 1 excludes the doubled binary codes, and a
digit 2 excludes the binary ones.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k)

def normalized (a : Word m) : Prop :=
  ∀ j, ∃ i, C.block i = j ∧ a i = 0

def nonbinary (a : Word m) : Prop :=
  C.normalized a ∧ (∃ i, a i = 1) ∧ (∃ i, a i = 2)

def direction (a : Word m) : Fin m → ℝ :=
  fun i => sign (C.orient i) * (((a i).val : ℝ) - 1)

def extra : Finset (Space m) :=
  (univ.filter C.nonbinary).image (fun a => C.extend (C.direction a))

theorem mem_extra {V : Space m} :
    V ∈ C.extra ↔ ∃ a, C.nonbinary a ∧ C.extend (C.direction a) = V := by
  simp [extra]

end FiniteMath.Boundary.Core.SignedCopy
end
