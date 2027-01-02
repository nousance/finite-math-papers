module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic
public import Review.ExpansionSuppMoreProof.FormPairs
public import Review.ExpansionSuppMoreProof.Family

@[expose] public section

/-! # Binary sections, pairs of forms, and planes at the cutoff

Three finite steps of the supplement to Paper 4. The sign vectors in a space of dimension k
correspond to the binary vectors in a space of dimension k - 1 with one coordinate less.
Two signed sums with 3, 5 or 7 terms have the joint success fractions of a table. At half of
the leading mass there are uncountably many planes of relations. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppSpaces

open Module Finset
open scoped Classical

variable {m k d : ℕ}

/-- The normalized mass is the fraction of signs in the space V of solutions, relative to
`2^(dim V)`. -/
theorem fraction (H : Plane m) : finrank ℝ (solutions H) + finrank ℝ H = m ∧
    beta H = (signs (solutions H)).card / 2 ^ finrank ℝ (solutions H) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.fraction H

#print axioms fraction

/-- Above the cutoff there is a successful sign vector. -/
theorem successful (H : Plane m) (hH : 1/2 < beta H) : (signs (solutions H)).Nonempty := by
  exact FiniteMath.Boundary.Expansion.SuppMore.successful H hH

#print axioms successful

/-- Flipping by a sign vector in V puts the all-ones vector into the space. Dimension and
number of signs do not change. -/
theorem flips (V : Submodule ℝ (Fin m → ℝ)) (e : Fin m → Bool) (he : e ∈ signs V) :
    1 ∈ flip e V ∧ finrank ℝ (flip e V) = finrank ℝ V ∧
      (signs (flip e V)).card = (signs V).card := by
  exact FiniteMath.Boundary.Expansion.SuppMore.flips V e he

#print axioms flips

/-- If V contains the all-ones vector, the map `x ↦ (1+x)/2` identifies its sign vectors with
its binary vectors, and complementation preserves the binary vectors. -/
theorem halves (V : Submodule ℝ (Fin m → ℝ)) (h1 : 1 ∈ V) (x : Fin m → Bool) :
    (fun i => (1 + sign (x i)) / 2) = (fun i => bit (x i)) ∧ (x ∈ signs V ↔ x ∈ bits V) ∧
      ((fun i => !x i) ∈ bits V ↔ x ∈ bits V) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.halves V h1 x

#print axioms halves

/-- The binary vectors of V which end in zero form the binary section of W. Its dimension is
one less, its size is half, and the normalized fraction is the same. -/
theorem sections (V : Submodule ℝ (Fin (m+1) → ℝ)) (h1 : 1 ∈ V) :
    (∀ y : Fin m → Bool, Fin.snoc y false ∈ bits V ↔ y ∈ bits (slice V)) ∧
      finrank ℝ (slice V) + 1 = finrank ℝ V ∧ (signs V).card = 2 * (bits (slice V)).card ∧
      ((signs V).card : ℝ) / 2 ^ finrank ℝ V = (bits (slice V)).card / 2 ^ finrank ℝ (slice V) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.sections V h1

#print axioms sections

/-- Slicing and lifting are inverse to each other. -/
theorem lifts : (∀ W : Submodule ℝ (Fin m → ℝ), 1 ∈ lift W ∧ slice (lift W) = W) ∧
    ∀ V : Submodule ℝ (Fin (m+1) → ℝ), 1 ∈ V → lift (slice V) = V := by
  exact FiniteMath.Boundary.Expansion.SuppMore.lifts

#print axioms lifts

/-- The nonzero sizes of sign sections are twice the sizes of the binary sections in one
dimension less. -/
theorem sizes (m k : ℕ) :
    {c | ∃ V : Submodule ℝ (Fin (m+1) → ℝ), finrank ℝ V = k + 1 ∧ (signs V).Nonempty ∧
      c = (signs V).card} =
    {c | ∃ W : Submodule ℝ (Fin m → ℝ), finrank ℝ W = k ∧ c = 2 * (bits W).card} := by
  exact FiniteMath.Boundary.Expansion.SuppMore.sizes m k

#print axioms sizes

/-- For a plane of relations above the cutoff, β is the fraction of binary vectors in a space W
with one coordinate and one dimension less. -/
theorem correspondence (H : Plane (m+1)) (hH : 1/2 < beta H) :
    ∃ (e : Fin (m+1) → Bool) (W : Submodule ℝ (Fin m → ℝ)), flip e (solutions H) = lift W ∧
      finrank ℝ W + 1 + finrank ℝ H = m + 1 ∧ beta H = (bits W).card / 2 ^ finrank ℝ W := by
  exact FiniteMath.Boundary.Expansion.SuppMore.correspondence H hH

#print axioms correspondence

/-- The joint success fraction of two forms which agree on their common support up to one sign.
Here u and v are their numbers of terms and h is the overlap. -/
theorem formula {a b : Fin m → ℝ} (ha : Form a) (hb : Form b) (c : Bool)
    (hab : ∀ i ∈ support a ∩ support b, b i = sign c * a i) :
    let u := (support a).card
    let v := (support b).card
    let h := (support a ∩ support b).card
    joint a b = ∑ z ∈ Icc (-(h : ℤ)) h, D h z * T (u - h) z * T (v - h) z := by
  exact FiniteMath.Boundary.Expansion.SuppMore.formula ha hb c hab

#print axioms formula

/-- The table. The overlap of two distinct supports always has an entry. -/
theorem pairs {a b : Fin m → ℝ} (ha : Form a) (hb : Form b) (c : Bool)
    (hab : ∀ i ∈ support a ∩ support b, b i = sign c * a i) (hne : support a ≠ support b)
    (hl : ((support a).card, (support b).card) ∈ lengths) :
    (entries (support a).card (support b).card)[(support a ∩ support b).card]? =
      some (joint a b) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.pairs ha hb c hab hne hl

#print axioms pairs

/-- Every entry of the table occurs for two forms with distinct supports. -/
theorem occurring (u v h : ℕ) (hl : (u, v) ∈ lengths) (hh : h < (entries u v).length) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), Form a ∧ Form b ∧ (∀ i ∈ support a ∩ support b, b i = a i) ∧
      support a ≠ support b ∧ (support a).card = u ∧ (support b).card = v ∧
      (support a ∩ support b).card = h := by
  exact FiniteMath.Boundary.Expansion.SuppMore.occurring u v h hl hh

#print axioms occurring

/-- The planes of the family have half of the leading mass. The sign vectors which satisfy them
do not depend on t. -/
theorem cutoff (hd : 1 ≤ d) (hm : 2 * d + 1 ≤ m) (b : Fin d → Bool) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) :
    finrank ℝ (family m d b t) = d ∧ mass (family m d b t) = (1/2) ^ (d+1) ∧
      beta (family m d b t) = 1/2 ∧
      ∀ x : Fin m → Bool, Satisfies (family m d b t) (fun i => sign (x i)) ↔
        ∀ i j : Fin m, (i.val < 2 ∧ j.val = 2 → x i = x j) ∧
          ∀ l : Fin d, 1 ≤ l.val → i.val = 2 * l.val + 1 → j.val = 2 * l.val + 2 →
            sign (x i) = sign (b l) * sign (x j) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.cutoff hm b hd h0 h1

#print axioms cutoff

/-- The rows depend continuously on t, and different t give different planes. -/
theorem varying (hd : 1 ≤ d) (hm : 2 * d + 1 ≤ m) (b : Fin d → Bool) :
    Continuous (rows m d b) ∧ Set.InjOn (family m d b) (Set.Ioo 0 1) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.varying hd hm b

#print axioms varying

/-- With the weak inequality there are uncountably many planes, already on 2d + 1 coordinates.
With the strict one there are finitely many. -/
theorem uncountable (hd : 1 ≤ d) :
    (2 * d + 1 ≤ m → ¬ {H : Plane m | finrank ℝ H = d ∧ 1/2 ≤ beta H}.Countable) ∧
      {H : Plane m | finrank ℝ H = d ∧ 1/2 < beta H}.Finite := by
  exact FiniteMath.Boundary.Expansion.SuppMore.uncountable hd

#print axioms uncountable

end FiniteMath.Verification.ExpansionSuppSpaces
end
