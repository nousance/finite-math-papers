module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Review.CubeSectionArityProof.Ones
public import Review.CubeSectionLanguageProof.Modular

@[expose] public section

/-! # Conditional affineness at unbounded arity

The claim of Section 11.5 and of Section 1.3: for languages of unbounded arity, (CA) does not make the
counts above a density sums of boundedly many powers of two, although for the example here these counts
are polynomially many. The definitions are those of `CubeSectionExamples` and `CubeSectionLanguages`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionArity

open Finset Matrix
open scoped Classical

-- The proof modules import the field structure of `ZMod 3`, the statement file does not. Without this
-- line the sums modulo three would be read in the field, not in the ring.
attribute [-instance] ZMod.instField

/-- A relation of arity `r ≥ 1`: a set of assignments of `r` variables with values in `ZMod 2`. -/
structure Relation where
  arity : ℕ
  one_le : 1 ≤ arity
  tuples : Set (Fin arity → ZMod 2)

/-- A formula on the variables `0, …, k-1`. Constraint `j` applies the relation `rel j` to the
variables `var j 0, var j 1, …`, which need not be distinct. -/
structure Formula (k : ℕ) where
  size : ℕ
  rel : Fin size → Relation
  var : ∀ j, Fin (rel j).arity → Fin k

/-- The solutions of a formula. -/
def Formula.solutions {k : ℕ} (φ : Formula k) : Finset (Fin k → ZMod 2) :=
  univ.filter fun x => ∀ j, (fun i => x (φ.var j i)) ∈ (φ.rel j).tuples

/-- `N_L(k)`: the counts of the formulas over `L` on `k` variables. -/
def counts (L : Set Relation) (k : ℕ) : Set ℕ :=
  {c | ∃ φ : Formula k, (∀ j, φ.rel j ∈ L) ∧ c = #φ.solutions}

/-- The minor of `R` for `p`: the `z` with `(z (p 0), z (p 1), …) ∈ R`. In `CA` the map `p` is
surjective, so that the minor identifies coordinates of `R`. -/
def minor (R : Relation) {s : ℕ} (p : Fin R.arity → Fin s) : Set (Fin s → ZMod 2) :=
  {z | z ∘ p ∈ R.tuples}

/-- The restriction `Q|_β` to the values `β` on the coordinates in `B`: the assignments `y` of the
free coordinates, those outside `B`, such that `Q` contains the tuple with `β` on `B` and `y`
elsewhere. -/
def restrict {s : ℕ} (Q : Set (Fin s → ZMod 2)) (B : Finset (Fin s)) (β : B → ZMod 2) :
    Set ({i // i ∉ B} → ZMod 2) :=
  {y | (fun i => if h : i ∈ B then β ⟨i, h⟩ else y ⟨i, h⟩) ∈ Q}

/-- Affine over `𝔽₂`: the set of solutions of a system of linear equations over `ZMod 2`. An
inconsistent system gives the empty set, the empty system the full one. -/
def IsAffine {Y : Type} [Fintype Y] (A : Set (Y → ZMod 2)) : Prop :=
  ∃ (m : ℕ) (M : Matrix (Fin m) Y (ZMod 2)) (c : Fin m → ZMod 2), A = {y | M *ᵥ y = c}

/-- (CA), conditional affineness: for every minor of a relation of `L` and every set `B` of its
coordinates that leaves at least two of them free, if the restriction to some values on `B` is
full, then the restriction to any values on `B` is affine. -/
def CA (L : Set Relation) : Prop :=
  ∀ R ∈ L, ∀ (s : ℕ) (p : Fin R.arity → Fin s), Function.Surjective p →
    ∀ B : Finset (Fin s), 2 ≤ s - #B →
      (∃ β, restrict (minor R p) B β = Set.univ) →
      ∀ β', IsAffine (restrict (minor R p) B β')

/-- `𝓜`: the relations on `{0,1}^r`, for all `r ≥ 1`, given by one equation
`a₁ x₁ + ⋯ + a_r x_r ≡ b` modulo three with `a_i ∈ {1,2}` and `b ∈ {0,1,2}`. -/
def modular : Set Relation :=
  {R | ∃ (a : Fin R.arity → ZMod 3) (b : ZMod 3), (∀ i, a i ≠ 0) ∧
    R.tuples = {x | ∑ i, a i * ((x i).val : ZMod 3) = b}}

/-- `a` is a sum of at most `T` powers of two, repetitions allowed. -/
def IsPowerSum (T a : ℕ) : Prop :=
  ∃ E : List ℕ, E.length ≤ T ∧ a = (E.map (2 ^ ·)).sum

/-- The same relation in the file on the examples. -/
private def toE (R : Relation) : CubeSectionExamples.Relation := ⟨R.arity, R.one_le, R.tuples⟩

private theorem counts_eq (k : ℕ) : counts modular k = CubeSectionExamples.counts CubeSectionExamples.modular k := by
  apply Set.Subset.antisymm
  · rintro c ⟨φ, hφ, rfl⟩
    exact ⟨⟨φ.size, fun j => toE (φ.rel j), φ.var⟩, fun j => hφ j, rfl⟩
  · rintro c ⟨φ, hφ, rfl⟩
    exact ⟨⟨φ.size, fun j => ⟨(φ.rel j).arity, (φ.rel j).one_le, (φ.rel j).tuples⟩, φ.var⟩,
      fun j => hφ j, rfl⟩

/-- `𝓜` satisfies (CA), and above every density its counts on `k` variables are at most polynomially
many. But for no `T` are the counts at least `2^k / 4` all sums of at most `T` powers of two. -/
theorem unbounded_sums :
    CA modular ∧
    (∀ α : ℝ, 0 < α → ∃ c D : ℕ, ∀ k, {q ∈ counts modular k | α * 2^k ≤ q}.ncard ≤ c * (k+1)^D) ∧
    ∀ T : ℕ, ∃ k, ∃ a ∈ counts modular k, (1/4 : ℝ) * 2^k ≤ a ∧ ¬ IsPowerSum T a := by
  obtain ⟨h1, h2, h3, _⟩ := CubeSectionExamples.Modular.modular_counts_proof
  refine ⟨fun R hR => h1 (toE R) hR, fun α hα => ?_, fun T => ?_⟩
  · obtain ⟨c, D, h⟩ := ArityProof.poly_of_sum (h2 α hα)
    exact ⟨c, D, fun k => by rw [counts_eq]; exact h k⟩
  · obtain ⟨k, a, ha, hq, hT⟩ := ArityProof.many_ones T
    refine ⟨k, a, by rw [counts_eq]; exact ha, hq, ?_⟩
    rintro ⟨E, hE, rfl⟩
    exact hT E hE rfl

#print axioms unbounded_sums

/-- The densities of `𝓜` contain an infinite increasing sequence. -/
theorem increasing_densities :
    ∃ δ : ℕ → ℝ, StrictMono δ ∧ ∀ n, ∃ k, ∃ a ∈ counts modular k, δ n = a / 2^k := by
  obtain ⟨δ, h1, h2⟩ := ArityProof.increasing
  refine ⟨δ, h1, fun n => ?_⟩
  obtain ⟨k, a, ha, hn⟩ := h2 n
  exact ⟨k, a, by rw [counts_eq]; exact ha, hn⟩

#print axioms increasing_densities

end FiniteMath.Verification.CubeSectionArity
