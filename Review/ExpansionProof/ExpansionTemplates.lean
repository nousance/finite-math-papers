module

public import Review.ExpansionProof.ExpansionClosure

@[expose] public section

/-! # Finitely many witness spaces up to placement -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Module Finset
open scoped Classical

open Core

variable {D : Bool} {B : ℝ} {m k s : ℕ}

namespace Place

variable {I : Finset (Fin m)} (h : I.card = s)

/-- A placement preserves all three tests for inclusion in the list. -/
theorem listed_inflate_iff (hB : 0 < B) (U : Space s) :
    listed D B k (inflate h U) ↔ listed D B k U := by
  have hs := size (labels h)
  simp only [listed, dim_inflate, fair_inflate]
  constructor
  · rintro ⟨hc, hd, hf⟩
    exact ⟨by simpa only [shrink_inflate] using closed_shrink_grid h hc, by omega, hf⟩
  · rintro ⟨hc, hd, hf⟩
    have hne : (accepted U).Nonempty := by
      by_contra hn
      rw [fair, not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, zero_div] at hf
      exact hB.not_ge hf
    exact ⟨closed_inflate_grid h hc hne, by omega, hf⟩

def inflateWitness (hB : 0 < B) (u : Witness D B s k) : Witness D B m k :=
  OrderDual.toDual ⟨inflate h (space u), (listed_inflate_iff h hB _).mpr (space_listed u)⟩

theorem inflateWitness_injective (hB : 0 < B) :
    Function.Injective (inflateWitness (D := D) (k := k) h hB) := by
  intro u v he
  have h' : inflate h (space u) = inflate h (space v) := congrArg space he
  apply space_injective
  simpa only [shrink_inflate] using congrArg (shrink h) h'

theorem inflateWitness_lt (hB : 0 < B) (u v : Witness D B s k) :
    inflateWitness h hB u < inflateWitness h hB v ↔ u < v := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, witness_le_iff, witness_le_iff,
    witness_le_iff, witness_le_iff]
  exact and_congr (inflate_le_iff h) (not_congr (inflate_le_iff h))

theorem inflateWitness_of_support (hB : 0 < B) (v : Witness D B m k)
    (ha : active (space v) ⊆ I) : ∃ u, inflateWitness h hB u = v := by
  have he := inflate_shrink h (space v) ha
  have hu : listed D B k (shrink h (space v)) := by
    rw [← listed_inflate_iff h hB, he]
    exact space_listed v
  exact ⟨OrderDual.toDual ⟨_, hu⟩, space_injective he⟩

theorem w_inflateWitness (hB : 0 < B) (u : Witness D B s k) :
    w (inflateWitness h hB u) = w u := by
  refine w_of_lower_ideal _ (inflateWitness_injective h hB) (inflateWitness_lt h hB) ?_ u
  intro v j hj
  exact inflateWitness_of_support h hB j
    ((active_anti (witness_le_iff.mp hj.le)).trans (active_inflate_subset h _))

end Place

/-- The defect and the size of the active set at the endpoint cutoff. -/
theorem witness_support {a b : ℕ} (ha : 0 < a) (i : Witness D ((1/2)^(a+b-1)) m k) :
    let d := m - finrank ℝ (space i)
    k ≤ d ∧ d ≤ a+b-1 ∧ (active (space i)).card ≤ d * ell (a+b-d) := by
  obtain ⟨_, hd, hf⟩ := space_listed i
  refine ⟨by omega, codim_le_of_le_fair hf, ?_⟩
  have hs := active_card_le hf
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ a+b)] at hs

/-- The template carries only its active labels and their restricted space. -/
abbrev Template (D : Bool) (B : ℝ) (k S : ℕ) :=
  Σ s : Fin (S+1), {u : Witness D B s.val k // active (space u) = univ}

/-- A single finite family works in every ambient dimension. Its fair mass,
actual mass and incidence coefficient are unchanged by placement. -/
theorem finite_templates (h k : ℕ) (D : Bool) :
    ∃ S : ℕ, Finite (Template D ((1/2)^h) k S) ∧
      ∀ (m : ℕ) (v : Witness D ((1/2)^h) m k),
        ∃ T : Template D ((1/2)^h) k S, ∃ e : (active (space v)).card = T.1.val,
          Place.inflate e (space T.2.val) = space v ∧
          w T.2.val = w v ∧ fair (space T.2.val) = fair (space v) ∧
          ∀ r p b : ℝ, r+p+b = 1 → actual r p b (space T.2.val) = actual r p b (space v) := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  refine ⟨S, inferInstance, ?_⟩
  intro m v
  have hB : 0 < (1/2:ℝ)^h := by positivity
  let I := active (space v)
  have hI : I.card < S+1 := Nat.lt_succ_of_le (hS m _ (space_listed v).2.2)
  have e : I.card = I.card := rfl
  obtain ⟨u, hu⟩ := Place.inflateWitness_of_support e hB v (Subset.refl I)
  have he : Place.inflate e (space u) = space v := congrArg space hu
  have ha : active (space u) = univ := (Place.active_inflate e _).mp (by rw [he])
  refine ⟨⟨⟨I.card, hI⟩, ⟨u, ha⟩⟩, e, he, ?_, ?_, ?_⟩
  · exact (Place.w_inflateWitness e hB u).symm.trans (congrArg w hu)
  · exact (Place.fair_inflate e (space u)).symm.trans (congrArg fair he)
  · intro r p b hlaw
    exact (Place.actual_inflate e hlaw (space u)).symm.trans (congrArg (actual r p b) he)

end FiniteMath.Boundary.Expansion
end
