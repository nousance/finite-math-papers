module

public import FiniteMath.FiniteLaw.JSSMultiplicityUnion
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Exact probabilities of prescribed dominant blocks

Weight-preserving permutations model multiplication by a scalar symmetry
of a finite law. A prescribed proportional block has collision-moment
mass per column, and independent columns raise it to their number.
These are finite sum identities, with no asymptotic or complement premise.
-/

namespace JSS.Multiplicity

open Finset
open scoped Classical
noncomputable section

variable {ι I J : Type*} [Fintype ι] [Fintype I] [Fintype J]

/-- One common symbol, acted on by a specified permutation at each position. -/
def permutationPattern (γ : I → Equiv.Perm ι) (z : I → ι) : Prop :=
  ∃ a : ι, ∀ i, z i = γ i a

/-- A prescribed block of s positions has mass Σₐ wₐˢ. An anchor makes the
parameterization injective; no normalization of the weights is needed. -/
theorem permutationPattern_mass (i₀ : I) (γ : I → Equiv.Perm ι) (w : ι → ℝ)
    (hγ : ∀ i a, w (γ i a) = w a) :
    eventMass (fun z : I → ι => ∏ i, w (z i)) (permutationPattern γ) =
      ∑ a, w a ^ Fintype.card I := by
  let e : ι → I → ι := fun a i => γ i a
  have he : Function.Injective e := by
    intro a b h
    exact (γ i₀).injective (congrFun h i₀)
  unfold eventMass
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro z hz
    apply ite_eq_right
    rintro ⟨a, ha⟩
    exact hz ⟨a, funext fun i => (ha i).symm⟩
  · intro a
    rw [ite_eq_left (show permutationPattern γ (e a) from ⟨a, fun _ => rfl⟩)]
    simp [e, hγ]

/-- The probability of imposing the same event on independent finite draws. -/
theorem independent_event_mass (w : ι → ℝ) (E : ι → Prop) :
    eventMass (fun x : J → ι => ∏ j, w (x j)) (fun x => ∀ j, E (x j)) =
      eventMass w E ^ Fintype.card J := by
  have h := Fintype.prod_sum (κ := fun _ : J => ι)
    (fun _ a => if E a then w a else 0)
  simpa [eventMass, Fintype.prod_ite_zero] using h.symm

/-- A fixed proportional pattern on s rows, imposed in n independent columns,
has exactly the n-th power of the s-th collision moment. -/
theorem permutationPattern_block_mass (i₀ : I) (γ : I → Equiv.Perm ι) (w : ι → ℝ)
    (hγ : ∀ i a, w (γ i a) = w a) :
    eventMass (fun X : J → I → ι => ∏ j, ∏ i, w (X j i))
      (fun X => ∀ j, permutationPattern γ (X j)) =
      (∑ a, w a ^ Fintype.card I) ^ Fintype.card J := by
  calc
    _ = eventMass (fun z : I → ι => ∏ i, w (z i)) (permutationPattern γ) ^
        Fintype.card J :=
      independent_event_mass (J := J) (fun z : I → ι => ∏ i, w (z i)) (permutationPattern γ)
    _ = _ := by rw [permutationPattern_mass i₀ γ w hγ]

/-- A rectangular block constrained entry by entry has the corresponding
one-entry event mass raised to the number of entries. -/
theorem all_entry_event_mass (w : ι → ℝ) (E : ι → Prop) :
    eventMass (fun X : J → I → ι => ∏ j, ∏ i, w (X j i))
      (fun X => ∀ j i, E (X j i)) =
      eventMass w E ^ (Fintype.card I * Fintype.card J) := by
  calc
    _ = eventMass (fun z : I → ι => ∏ i, w (z i)) (fun z => ∀ i, E (z i)) ^
        Fintype.card J :=
      independent_event_mass (J := J) (fun z : I → ι => ∏ i, w (z i)) (fun z => ∀ i, E (z i))
    _ = _ := by rw [independent_event_mass (J := I) w E, pow_mul]

/-- The exact zero-row block probability, including an absent zero letter. -/
theorem zero_block_mass {F : Type*} [Zero F] (a : ι → F) (w : ι → ℝ) :
    eventMass (fun X : J → I → ι => ∏ j, ∏ i, w (X j i))
      (fun X => ∀ j i, a (X j i) = 0) =
      eventMass w (fun i => a i = 0) ^ (Fintype.card I * Fintype.card J) :=
  all_entry_event_mass w (fun i => a i = 0)

end
end JSS.Multiplicity
