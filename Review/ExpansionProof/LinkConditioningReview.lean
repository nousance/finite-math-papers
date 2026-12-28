module

public import Review.ExpansionProof.LinkMatchingLaw

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Conditioning

open Filter Finset Topology
open scoped Classical

/-! # Conditioning on the row deficiency of a fair sign rectangle

Every Boolean array represents one real sign matrix. The point flag
chooses exact deficiency and the other choice gives the upper tail.
A column lies in an allowed space precisely when it satisfies all the
associated row relations. The transposed test detects column relations.
-/

open scoped Matrix

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)
abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def matrix (x : Fin m → Fin n → Bool) : Board m n :=
  Matrix.of fun i j => if x i j then 1 else -1

def rankTest (point : Bool) (k : ℕ) (A : Board m n) : Prop :=
  if point then A.rank + k = m else A.rank + k ≤ m

def probability (E : Board m n → Prop) : ℝ :=
  (((univ : Finset (Fin m → Fin n → Bool)).filter fun x => E (matrix x)).card : ℝ) / 2^(m*n)

def conditional (point : Bool) (k : ℕ) (E : Board m n → Prop) : ℝ :=
  probability (fun A => rankTest point k A ∧ E A) /
    probability (m := m) (n := n) (rankTest point k)

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

/-- All distinct cube spans of codimension k accepting 2^(m-k) sign vectors. -/
def family (m k : ℕ) : Finset (Space m) :=
  let spaces := (univ : Finset (Finset (Fin m → Bool))).image
    fun S : Finset (Fin m → Bool) => Submodule.span ℝ (signs '' (S : Set (Fin m → Bool)))
  spaces.filter fun V => Module.finrank ℝ V + k = m ∧
    ((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V).card = 2^(Module.finrank ℝ V)

def colFamily (m n k : ℕ) : Finset (Space n) :=
  if m = n then family n k else ∅

def rowCount (F : Finset (Space m)) (A : Board m n) : ℕ :=
  (F.filter fun V => ∀ j, (fun i => A i j) ∈ V).card

def count (F : Finset (Space m)) (G : Finset (Space n)) (A : Board m n) : ℕ :=
  rowCount F A + rowCount G Aᵀ

/-- Exactly one labelled space occurs across the entire two-sided list.
It belongs to the requested selection and the deficiency is exactly k. -/
def selected (k : ℕ) (F : Finset (Space m)) (G : Finset (Space n)) (A : Board m n) : Prop :=
  rankTest true k A ∧ count (family m k) (colFamily m n k) A = 1 ∧ count F G A = 1

def matching (k : ℕ) (A : Board m n) : Prop :=
  ∃ e : Fin k × Bool ↪ Fin m, ∀ i,
    (∀ j, A (e (i,false)) j = A (e (i,true)) j) ∨
    (∀ j, A (e (i,false)) j = -A (e (i,true)) j)

def missing (k : ℕ) (A : Board m n) : Prop :=
  ¬ (matching k A ∨ (m = n ∧ matching k Aᵀ))

def fraction (m k : ℕ) : ℝ :=
  1 - (m.descFactorial (2*k) : ℝ) /
    (k.factorial * (2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ))

theorem family_eq (m k : ℕ) :
    family m k = Expansion.Partition.family m k := by
  ext V
  rw [family, mem_filter, Expansion.Partition.family_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  refine mem_image.mpr ⟨Core.accepted V, mem_univ _, ?_⟩
  change Core.signSpan V = V
  obtain ⟨C, hc⟩ := (Core.maximal_iff V).mp h.2
  exact (congrArg Core.signSpan hc.symm).trans (C.span_eq.trans hc)

theorem colFamily_eq (m n k : ℕ) :
    colFamily m n k = Links.colList m n k := by rw [colFamily, family_eq, Links.colList]

theorem probability_eq (E : Board m n → Prop) :
    probability E = prob 0 (1/2) (1/2) (fun x => E (realMat x)) := by
  rw [prob_fair_eq_card, probability]
  congr 3
  ext x
  simp only [mem_filter, realMat_signSample]
  rfl

theorem given_eq (point : Bool) (k : ℕ) (E : Board m n → Prop) :
    conditional point k E = Links.givenRowRank point k (fun x => E (realMat x)) := by
  rw [conditional, probability_eq, probability_eq]
  rfl

theorem rowCount_eq (F : Finset (Space m)) (x : Sample m n) :
    rowCount F (realMat x) = Links.rowCount F x := by
  rw [rowCount, Links.rowCount]
  congr 1
  ext V
  simp only [mem_filter]
  rfl

theorem count_eq (F : Finset (Space m)) (G : Finset (Space n)) (x : Sample m n) :
    count F G (realMat x) = Links.countBoth F G x := by
  rw [count, ← realMat_transpose, rowCount_eq, rowCount_eq]
  rfl

theorem selected_eq (k : ℕ) (F : Finset (Space m)) (G : Finset (Space n)) :
    (fun x => selected k F G (realMat x)) = Links.onlyOne k F G := by
  funext x
  rw [selected, family_eq, colFamily_eq, count_eq, count_eq]
  rfl

theorem missing_eq (point : Bool) (m n k : ℕ) :
    conditional point k (missing (m := m) (n := n) k) =
      Links.givenRowRank (m := m) (n := n) point k (fun x => Links.unpaired k (realMat x)) :=
  given_eq point k _

end FiniteMath.Boundary.Verification.Conditioning
end
