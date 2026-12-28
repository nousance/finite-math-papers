module

public import Review.ExpansionProof.ExpansionTemplates

@[expose] public section

/-! # A finite sum over fully active templates -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset
open scoped Classical

variable {D : Bool} {B r p b : ℝ} {m k s l : ℕ}

open Place

/-- On a fixed set of active labels, the full contribution agrees with
the corresponding sum on a numbered set of that size. -/
theorem Z_fiber {I : Finset (Fin m)} (h : I.card = s) (hB : 0 < B)
    (hlaw : r+p+b = 1) (D : Bool) (k l : ℕ) :
    (∑ i : Witness D B m k with active (space i) = I, w i * actual r p b (space i)^l) =
      ∑ i : Witness D B s k with active (space i) = univ, w i * actual r p b (space i)^l := by
  symm
  refine sum_bij (fun i _ => inflateWitness h hB i) ?_
    (fun _ _ _ _ he => inflateWitness_injective h hB he) ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (active_inflate h _).mpr (mem_filter.mp hi).2⟩
  · intro j hj
    have ha := (mem_filter.mp hj).2
    obtain ⟨i, rfl⟩ := inflateWitness_of_support h hB j ha.le
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (active_inflate h _).mp ha⟩, rfl⟩
  · intro i _
    rw [w_inflateWitness]
    exact congrArg (fun c => w i * c^l) (actual_inflate h hlaw (space i)).symm

/-- There is no multiplicity from a choice of numbering or from a
symmetry of a template. Each label set is counted once. -/
theorem Z_at_size (hB : 0 < B) (hlaw : r+p+b = 1) (D : Bool) (m k l s : ℕ) :
    (∑ i : Witness D B m k with (active (space i)).card = s, w i * actual r p b (space i)^l) =
      (m.choose s : ℝ) * ∑ i : Witness D B s k with active (space i) = univ,
        w i * actual r p b (space i)^l := by
  let F := (univ : Finset (Witness D B m k)).filter (fun i => (active (space i)).card = s)
  let T := powersetCard s (univ : Finset (Fin m))
  have ht : ∀ i ∈ F, active (space i) ∈ T :=
    fun i hi => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hi).2⟩
  have hc : T.card = m.choose s := by rw [show T = _ from rfl, card_powersetCard, card_fin]
  rw [← sum_fiberwise_of_maps_to ht, ← hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun I hi => ?_
  have h := (mem_powersetCard.mp hi).2
  have he : F.filter (fun i => active (space i) = I) =
      univ.filter (fun i : Witness D B m k => active (space i) = I) := by
    ext i
    simp only [F, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun ha => by rw [ha, h]
  rw [he, Z_fiber h hB hlaw]

/-- The degree bound is independent of the ambient dimension and the law.
Both the weights and the individual column probabilities are evaluated on
the finite list of fully active templates. -/
theorem Z_placements (h : ℕ) :
    ∃ S : ℕ, ∀ (D : Bool) (m k l : ℕ) (r p b : ℝ), r+p+b = 1 →
      Z D ((1/2)^h) m k l r p b =
        ∑ s ∈ range (S+1), (m.choose s : ℝ) *
          ∑ i : Witness D ((1/2)^h) s k with active (space i) = univ,
            w i * actual r p b (space i)^l := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  refine ⟨S, ?_⟩
  intro D m k l r p b hlaw
  have ht : ∀ i : Witness D ((1/2)^h) m k, i ∈ univ → (active (space i)).card ∈ range (S+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hS _ _ (space_listed i).2.2))
  rw [Z, ← sum_fiberwise_of_maps_to ht]
  exact sum_congr rfl fun s _ => Z_at_size (by positivity) hlaw D m k l s

end FiniteMath.Boundary.Expansion
end
