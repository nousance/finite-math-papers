module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Filling a small set of positions to recover rank

Paper 11, prescribed counts companion, §3. The positions, their alphabets
and the matrix entries are separate. An entry can be fixed or depend on
one position, and one position can affect many matrix entries. -/

noncomputable section

namespace FiniteMath.Verification.SymmetricRepair
open Matrix Finset
open scoped Classical

variable {ι : Type} {B : ι → Type} {I J : Type}

/-- The positions and the two options on each are fixed before the other
positions are filled. For every input we may change only those positions. -/
def Repair (d : ℕ) (P : ((i : ι) → B i) → Prop) : Prop :=
  ∃ (s : Finset ι) (a b : (i : ι) → B i), s.card ≤ d ∧
    ∀ y : (i : ι) → B i, ∃ z : (i : ι) → B i, (∀ i ∉ s, z i = y i) ∧ (∀ i ∈ s, z i = a i ∨ z i = b i) ∧ P z

/-- Each summand sees at most d positions. No bound on the number of summands. -/
theorem repair_sum [Fintype ι] {T G : Type} [Fintype T] [AddCommGroup G] {d : ℕ}
    (g : T → ((i : ι) → B i) → G)
    (locality : ∀ t, ∃ s : Finset ι, s.card ≤ d ∧ DependsOn (g t) (s : Set ι))
    (x : (i : ι) → B i) (hx : ∑ t, g t x ≠ 0) :
    Repair d (fun z => ∑ t, g t z ≠ 0) := by
  sorry

/-- A square determinant on any pattern of repeated positions. -/
theorem repair_det [Fintype ι] [Fintype I] [DecidableEq I] {K : Type} [CommRing K]
    (A : ((i : ι) → B i) → Matrix I I K)
    (entry : ∀ i j, ∃ s : Finset ι, s.card ≤ 1 ∧
      DependsOn (fun x => A x i j) (s : Set ι))
    (x : (i : ι) → B i) (hx : (A x).det ≠ 0) :
    Repair (Fintype.card I) (fun z => (A z).det ≠ 0) := by
  sorry

/-- Restore at least the rank of the witness, hence exactly the maximum
when the witness maximizes the rank. Rectangular matrices are allowed. -/
theorem repair_rank [Fintype ι] [Fintype I] [Fintype J] {K : Type} [Field K]
    (A : ((i : ι) → B i) → Matrix I J K)
    (entry : ∀ i j, ∃ s : Finset ι, s.card ≤ 1 ∧
      DependsOn (fun x => A x i j) (s : Set ι))
    (x : (i : ι) → B i) :
    Repair (A x).rank (fun z => (A x).rank ≤ (A z).rank) := by
  sorry

/-- Adjoin a hub and its private leaf. The old indices are doubly wrapped;
`some none` is the hub and `none` the leaf. -/
def attach {K : Type} [Field K] (A : Matrix I J K) (u : I → K) (v : J → K) (c : K) :
    Matrix (Option (Option I)) (Option (Option J)) K :=
  Matrix.of fun i j => match i, j with
    | some (some i), some (some j) => A i j
    | some (some i), some none => u i
    | some none, some (some j) => v j
    | some none, some none => c
    | some none, none | none, some none => 1
    | _, _ => 0

/-- The rank increase is two for every choice of the hub's incident entries. -/
theorem attach_rank [Fintype I] [Fintype J] {K : Type} [Field K]
    (A : Matrix I J K) (u : I → K) (v : J → K) (c : K) :
    (attach A u v c).rank = A.rank + 2 := by
  sorry

end FiniteMath.Verification.SymmetricRepair
