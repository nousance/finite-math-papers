module

public import Review.ExpansionProof.PartitionSupport
public import Review.ExpansionProof.SignLaw

@[expose] public section

/-! # Finite counts of selected signed partitions at exact deficiency -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Expansion
open scoped Classical Matrix

variable {m n : ℕ}

abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def fits (V : Core.Space m) (A : Board m n) : Prop := ∀ j, (fun i => A i j) ∈ V

def hits (F : Finset (Core.Space m)) (A : Board m n) : Prop := ∃ V ∈ F, fits V A

def columns (m n k : ℕ) : Finset (Core.Space n) :=
  if m = n then Partition.family n k else ∅

def fullCount (d n : ℕ) : ℕ :=
  ((univ : Finset (SignArray d n)).filter fun x => (signMatrix x).rank = d).card

def count (m n d : ℕ) (E : Board m n → Prop) : ℕ :=
  ((univ : Finset (SignArray m n)).filter fun x =>
    (signMatrix x).rank = d ∧ E (signMatrix x)).card

def uniqueHit (k : ℕ) (F : Finset (Core.Space m)) (G : Finset (Core.Space n))
    (A : Board m n) : Prop :=
  (hits F A ∧ ¬ hits (columns m n k) Aᵀ) ∨
    (hits G Aᵀ ∧ ¬ hits (Partition.family m k) A)

end FiniteMath.Boundary.Links.Fiber
end
