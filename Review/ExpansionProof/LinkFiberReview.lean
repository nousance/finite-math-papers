module

public import Review.ExpansionProof.LinkFiberDecision

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Fibers

open Filter Finset Topology
open scoped Classical

/-! # Finite law of a signed copy system at exact rank

The allowed spaces contain every column of the matrix or every column of
its transpose. Count signed partitions with the same labels on opposite
sides as distinct. A proper rectangle tests only the row side when asking
for uniqueness in the leading list.
-/

open scoped Matrix

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)
abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def board (x : Fin m → Fin n → Bool) : Board m n :=
  Matrix.of fun i j => if x i j then 1 else -1

def family (m k : ℕ) : Finset (Space m) :=
  let spaces := (univ : Finset (Finset (Fin m → Bool))).image
    fun S : Finset (Fin m → Bool) => Submodule.span ℝ (signs '' (S : Set (Fin m → Bool)))
  spaces.filter fun V => Module.finrank ℝ V + k = m ∧
    ((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V).card = 2^(Module.finrank ℝ V)

def columns (m n k : ℕ) : Finset (Space n) := if m = n then family n k else ∅

def fits (V : Space m) (A : Board m n) : Prop := ∀ j, (fun i => A i j) ∈ V
def hits (F : Finset (Space m)) (A : Board m n) : Prop := ∃ V ∈ F, fits V A

def fullCount (d n : ℕ) : ℕ :=
  ((univ : Finset (Fin d → Fin n → Bool)).filter fun x => (board x).rank = d).card

def count (m n d : ℕ) (E : Board m n → Prop) : ℕ :=
  ((univ : Finset (Fin m → Fin n → Bool)).filter fun x =>
    (board x).rank = d ∧ E (board x)).card

/-- A selected row fit with no column fit, or a selected column fit with no row fit. -/
def uniqueHit (k : ℕ) (F : Finset (Space m)) (G : Finset (Space n)) (A : Board m n) : Prop :=
  (hits F A ∧ ¬ hits (columns m n k) Aᵀ) ∨ (hits G Aᵀ ∧ ¬ hits (family m k) A)

def allSingle (m n d k : ℕ) : ℕ :=
  count m n d (uniqueHit k (family m k) (columns m n k))

theorem family_eq (m k : ℕ) :
    family m k = Expansion.Partition.family m k := by
  ext V
  rw [family, mem_filter, Expansion.Partition.family_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  refine mem_image.mpr ⟨Core.accepted V, mem_univ _, ?_⟩
  change Core.signSpan V = V
  obtain ⟨C,hC⟩ := (Core.maximal_iff V).mp h.2
  exact (congrArg Core.signSpan hC.symm).trans (C.span_eq.trans hC)

theorem columns_eq (m n k : ℕ) : columns m n k = Links.Fiber.columns m n k := by
  rw [columns,family_eq,Links.Fiber.columns]

theorem uniqueHit_eq (k : ℕ) (F : Finset (Space m)) (G : Finset (Space n)) :
    uniqueHit k F G = Links.Fiber.uniqueHit k F G := by
  funext A
  rw [uniqueHit,columns_eq,family_eq]
  rfl

theorem allSingle_eq (m n d k : ℕ) : allSingle m n d k = Links.Fiber.allSingle m n d k := by
  rw [allSingle,uniqueHit_eq,columns_eq,family_eq]
  rfl

end FiniteMath.Boundary.Verification.Fibers
end
