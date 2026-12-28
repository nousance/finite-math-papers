module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Spaces with the most sign vectors

A real space V of codimension k in ℝ^m contains at most 2^(m−k) sign vectors. When it
contains that many, its coordinates split into m−k blocks and agree up to signs inside
each block. The sizes of the blocks decide the lazy probability of V. One block of
three and two pairs are compared at the end.
-/

noncomputable section
namespace FiniteMath.Verification.WalkMatrix

open Finset Module
open scoped Classical

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m d k : ℕ}

/-- The sign named by a truth value. -/
def unit (e : Bool) : ℝ := if e then 1 else -1

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => unit (y i)

/-- Probability that independent fair signs lie in V. -/
def fair (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V).card : ℝ) / 2^m

/-- Probability that independent lazy steps, with mass p at each of 1 and −1, lie in V. -/
def mass (p : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V
    then ∏ i, ![1-2*p,p,p] (y i) else 0

/-- The labels whose coordinate vector lies outside V. -/
def active (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ V

/-- V has codimension k and contains 2^(m−k) sign vectors. -/
def Maximal (k : ℕ) (V : Space m) : Prop :=
  finrank ℝ V + k = m ∧
    ((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V).card = 2^(m-k)

/-- The set S names coordinates that determine every vector of V. -/
def Determines (V : Space m) (S : Finset (Fin m)) : Prop :=
  ∀ x ∈ V, (∀ i ∈ S, x i = 0) → x = 0

/-- The vectors whose coordinates agree inside each block f = b after multiplication
by the signs e. -/
def blocks (f : Fin m → Fin d) (e : Fin m → Bool) : Space m where
  carrier := {x | ∀ i j, f i = f j → unit (e i) * x i = unit (e j) * x j}
  add_mem' := fun hx hy i j h => by
    simp only [Pi.add_apply, mul_add, hx i j h, hy i j h]
  zero_mem' := fun i j _ => by simp
  smul_mem' := fun c x hx i j h => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, hx i j h]

/-- The number of labels in block b. -/
def size (f : Fin m → Fin d) (b : Fin d) : ℕ := (univ.filter fun i => f i = b).card

/-- The remaining coordinates are signed copies of m−k independent ones, for every
choice of the latter. Such a choice exists. -/
theorem signed_copies (V : Space m) (h : Maximal k V) :
    (∃ S : Finset (Fin m), S.card = m-k ∧ Determines V S) ∧
    ∀ S : Finset (Fin m), S.card = m-k → Determines V S →
      ∀ j, ∃ i ∈ S, ∃ s : Bool, ∀ x ∈ V, x j = unit s * x i := by
  sorry

/-- The spaces with the most sign vectors are exactly the signed partitions into m−k
nonempty blocks. -/
theorem partition (V : Space m) :
    Maximal k V ↔ k ≤ m ∧ ∃ (f : Fin m → Fin (m-k)) (e : Fin m → Bool),
      Function.Surjective f ∧ V = blocks f e := by
  sorry

/-- A block of size s contributes s−1 relations. Its labels are active exactly when s ≥ 2. -/
theorem block_counts (f : Fin m → Fin d) (e : Fin m → Bool) (hf : Function.Surjective f) :
    finrank ℝ (blocks f e) + ∑ b, (size f b - 1) = m ∧
    (∀ i, i ∈ active (blocks f e) ↔ 2 ≤ size f (f i)) ∧
    (active (blocks f e)).card = ∑ b with 2 ≤ size f b, size f b := by
  sorry

/-- At most 2k labels are active. Equality means that every block is a pair or a single
label. One label fewer means one triple and k−2 pairs. -/
theorem active_labels (hk : k ≤ m) (f : Fin m → Fin (m-k)) (e : Fin m → Bool)
    (hf : Function.Surjective f) :
    (active (blocks f e)).card ≤ 2*k ∧
    ((active (blocks f e)).card = 2*k ↔ ∀ b, size f b ≤ 2) ∧
    ((active (blocks f e)).card + 1 = 2*k ↔
      (univ.filter fun b => size f b = 3).card = 1 ∧
      (univ.filter fun b => size f b = 2).card + 2 = k ∧ ∀ b, size f b ≤ 3) := by
  sorry

/-- For the kernel of a matrix the active labels are the nonzero columns. -/
theorem active_columns {N : Type} (A : Matrix N (Fin m) ℝ) (i : Fin m) :
    i ∈ active (LinearMap.ker A.mulVecLin) ↔ A.col i ≠ 0 := by
  sorry

/-- Every such space is the kernel of a rational matrix with k rows. -/
theorem rational_matrix (V : Space m) (h : Maximal k V) :
    ∃ A : Matrix (Fin k) (Fin m) ℚ, V = LinearMap.ker (A.map ((↑) : ℚ → ℝ)).mulVecLin := by
  sorry

/-- The lazy probability is a product over the blocks. -/
theorem block_mass (p : ℝ) (f : Fin m → Fin d) (e : Fin m → Bool) (hf : Function.Surjective f) :
    mass p (blocks f e) = ∏ b, ((1-2*p)^size f b + 2*p^size f b) := by
  sorry

/-- One signed triple and two disjoint signed pairs have fair probability 1/4 each. Their lazy
probabilities differ by 2p(1−2p)(1−3p)², which is zero only at p = 0, 1/3 and 1/2. -/
theorem triple_and_pairs (p : ℝ) (i j l n : Fin m) (s t : Bool)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hin : i ≠ n) (hjn : j ≠ n) (hln : l ≠ n)
    (T P : Space m) (hT : ∀ x, x ∈ T ↔ x i = unit s * x j ∧ x i = unit t * x l)
    (hP : ∀ x, x ∈ P ↔ x i = unit s * x j ∧ x l = unit t * x n) :
    Maximal 2 T ∧ Maximal 2 P ∧ fair T = 1/4 ∧ fair P = 1/4 ∧
    mass p T = (1-2*p)^3 + 2*p^3 ∧ mass p P = (1 - 4*p + 6*p^2)^2 ∧
    mass p T - mass p P = 2*p*(1-2*p)*(1-3*p)^2 := by
  sorry

end FiniteMath.Verification.WalkMatrix
