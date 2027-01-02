module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecificLimits.Normed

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

/-- Size of the list of distinct labelled spaces on one side. -/
theorem family_size (m d k : ℕ) (hd : d+k=m) :
    (family m k).card = 2^k * Nat.stirlingSecond m d := by
  sorry

/-- Prescribing a row system leaves a full-row-rank array on its representatives.
There is no restriction on the number of columns. -/
theorem row_count (m n d k : ℕ) (hd : d+k=m) (F : Finset (Space m)) (hf : F ⊆ family m k) :
    count m n d (hits F) = F.card * fullCount d n := by
  sorry

/-- Prescribe both sides at their respective deficiencies, even off the diagonal.
Only the square core must have full rank. -/
theorem intersection (m n d k l : ℕ) (hd : d+k=m) (he : d+l=n)
    (F : Finset (Space m)) (G : Finset (Space n))
    (hf : F ⊆ family m k) (hg : G ⊆ family n l) :
    count m n d (fun A => hits F A ∧ hits G Aᵀ) = F.card * G.card * fullCount d d := by
  sorry

/-- A fit on one side at exact rank fixes the whole allowed space on that side.
Thus the event excludes all additional fits on the counted list. -/
theorem unique_event (m n d k : ℕ) (hd : d+k=m)
    (F : Finset (Space m)) (G : Finset (Space n))
    (hf : F ⊆ family m k) (hg : G ⊆ columns m n k)
    (A : Board m n) (hr : A.rank = d) :
    uniqueHit k F G A ↔
    ((∃! V, V ∈ family m k ∧ fits V A) ∧ hits F A ∧ ¬ hits (columns m n k) Aᵀ) ∨
    ((∃! W, W ∈ columns m n k ∧ fits W Aᵀ) ∧ hits G Aᵀ ∧ ¬ hits (family m k) A) := by
  sorry

/-- The exact union and the count with no other explanation in the full list. -/
theorem finite_counts (m n d k : ℕ) (hd : d+k=m)
    (F : Finset (Space m)) (G : Finset (Space n))
    (hf : F ⊆ family m k) (hg : G ⊆ columns m n k) :
    count m n d (fun A => hits F A ∨ hits G Aᵀ) + F.card * G.card * fullCount d d =
      (F.card + G.card) * fullCount d n ∧
    count m n d (uniqueHit k F G) = (F.card + G.card) *
      (fullCount d n - (columns m n k).card * fullCount d d) := by
  sorry

/-- At positive rank and deficiency a square admits a unique fit exactly
from rank three on. The one-sided list on proper rectangles always admits one. -/
theorem nonempty_iff (m n d k : ℕ) (hd : d+k=m) (hmn : m ≤ n) (hd₀ : 0 < d) (hk : 0 < k) :
    0 < allSingle m n d k ↔ m < n ∨ 3 ≤ d := by
  sorry

/-- For a uniformly sampled sign array, conditional on exact rank and a unique
leading witness, that witness is exactly uniform. Both signs and side are recorded. -/
theorem uniform_finite (m n d k : ℕ) (hd : d+k=m)
    (F : Finset (Space m)) (G : Finset (Space n))
    (hf : F ⊆ family m k) (hg : G ⊆ columns m n k)
    (hmn : m ≤ n) (hd₀ : 0 < d) (hk : 0 < k) (h : m < n ∨ 3 ≤ d) :
    0 < allSingle m n d k ∧
    (count m n d (uniqueHit k F G) : ℝ) / allSingle m n d k =
      ((F.card : ℝ) + G.card) / ((family m k).card + ((columns m n k).card : ℝ)) := by
  sorry

/-- Up to rank three every sign array has an explanation on at least
one side. Use the actual deficiency of each side on rectangles. -/
theorem low_ranks (m n d k l : ℕ) (hd : d+k=m) (he : d+l=n) (h3 : d ≤ 3) :
    (∀ x : Fin m → Fin n → Bool, (board x).rank = d →
      hits (family m k) (board x) ∨ hits (family n l) (board x)ᵀ) ∧
    count m n d (fun _ => True) +
      (family m k).card * (family n l).card * fullCount d d =
      (family m k).card * fullCount d n + (family n l).card * fullCount d m := by
  sorry

/-- A five-by-five example shows that the rank-three threshold is sharp. -/
theorem failure_at_four :
    ∃ x : Fin 5 → Fin 5 → Bool, (board x).rank = 4 ∧
      ¬ hits (family 5 1) (board x) ∧ ¬ hits (family 5 1) (board x)ᵀ := by
  sorry

end FiniteMath.Boundary.Verification.Fibers
end
