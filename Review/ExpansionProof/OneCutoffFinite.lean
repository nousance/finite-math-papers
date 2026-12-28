module

public import Review.ExpansionProof.ExpansionPlacement

@[expose] public section

/-! # Finite lists for a real one-sided cutoff -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Module Expansion
open scoped Classical

variable {m k h : ℕ} {D : Bool} {θ : ℝ}

/-- Every retained space is in the dyadic list. Write d for its exact
defect, which may exceed the minimum k. -/
theorem cutoff_support (hθ : (1/2:ℝ)^h ≤ θ) (v : Witness D θ m k) :
    let d := m - finrank ℝ (space v)
    k ≤ d ∧ d ≤ h ∧ (active (space v)).card ≤ d * ell (h+1-d) := by
  obtain ⟨_, hd, hf⟩ := space_listed v
  exact ⟨by omega, codim_le_of_le_fair (hθ.trans hf), active_card_le (hθ.trans hf)⟩

/-- At a strictly higher cutoff even a maximal-mass space of defect h
is excluded. This applies in particular with h the column deficit. -/
theorem strict_cutoff_support (hθ : (1/2:ℝ)^h < θ) (v : Witness D θ m k) :
    let d := m - finrank ℝ (space v)
    k ≤ d ∧ d < h ∧ (active (space v)).card ≤ d * ell (h+1-d) := by
  obtain ⟨hk, _, hs⟩ := cutoff_support hθ.le v
  have hf := hθ.trans_le (space_listed v).2.2
  rw [fair, one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hf
  have hc : 2^m < (Core.accepted (space v)).card * 2^h := by exact_mod_cast hf
  have hlt := hc.trans_le (Nat.mul_le_mul_right _ (Core.card_le (space v)))
  rw [← pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hlt
  have hd := (space_listed v).2.1
  exact ⟨hk, by omega, hs⟩

theorem Z_above_pivot (hθ : (1/2:ℝ)^k < θ) (D : Bool) (m l : ℕ) (r p b : ℝ) :
    Z D θ m k l r p b = 0 := by
  apply sum_eq_zero
  intro v _
  obtain ⟨hk, hlt, _⟩ := strict_cutoff_support hθ v
  exact (hlt.not_ge hk).elim

/-- A bound determined entirely by the chosen dyadic lower cutoff. -/
def supportCap (h : ℕ) : ℕ :=
  (range (h+1)).sup fun d => d * ell (h+1-d)

theorem active_le_cap (hθ : (1/2:ℝ)^h ≤ θ) (v : Witness D θ m k) :
    (active (space v)).card ≤ supportCap h := by
  obtain ⟨_, hd, hs⟩ := cutoff_support hθ v
  exact hs.trans (le_sup (f := fun d => d * ell (h+1-d))
    (mem_range.mpr (Nat.lt_succ_of_le hd)))

/-- Each retained template has the same weight and both the same fair
and actual masses as the space it represents on the ambient labels. -/
theorem template_of_cutoff (hθ : (1/2:ℝ)^h ≤ θ) (v : Witness D θ m k) :
    ∃ T : Template D θ k (supportCap h), ∃ e : (active (space v)).card = T.1.val,
      Place.inflate e (space T.2.val) = space v ∧
      w T.2.val = w v ∧ fair (space T.2.val) = fair (space v) ∧
      ∀ r p b : ℝ, r+p+b = 1 → actual r p b (space T.2.val) = actual r p b (space v) := by
  have hpos : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  let I := active (space v)
  have e : I.card = I.card := rfl
  obtain ⟨u, hu⟩ := Place.inflateWitness_of_support e hpos v (Subset.refl I)
  have he : Place.inflate e (space u) = space v := congrArg space hu
  have ha : active (space u) = univ := (Place.active_inflate e _).mp (by rw [he])
  have hI : I.card < supportCap h + 1 := Nat.lt_succ_of_le (active_le_cap hθ v)
  refine ⟨⟨⟨I.card, hI⟩, ⟨u, ha⟩⟩, e, he, ?_, ?_, ?_⟩
  · exact (Place.w_inflateWitness e hpos u).symm.trans (congrArg w hu)
  · exact (Place.fair_inflate e (space u)).symm.trans (congrArg fair he)
  · intro r p b hlaw
    exact (Place.actual_inflate e hlaw (space u)).symm.trans (congrArg (actual r p b) he)

theorem finite_templates (hθ : 0 < θ) (k : ℕ) (D : Bool) :
    ∃ S : ℕ, Finite (Template D θ k S) ∧
      ∀ (m : ℕ) (v : Witness D θ m k),
        ∃ T : Template D θ k S, ∃ e : (active (space v)).card = T.1.val,
          Place.inflate e (space T.2.val) = space v ∧
          w T.2.val = w v ∧ fair (space T.2.val) = fair (space v) ∧
          ∀ r p b : ℝ, r+p+b = 1 → actual r p b (space T.2.val) = actual r p b (space v) := by
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hθ (by norm_num : (1/2:ℝ) < 1)
  exact ⟨supportCap h, inferInstance, fun _ => template_of_cutoff hh.le⟩

/-- An exact binomial placement formula, including equality at the threshold. -/
theorem Z_placements_of_dyadic (hθ : (1/2:ℝ)^h ≤ θ) (D : Bool) (m k l : ℕ)
    (r p b : ℝ) (hlaw : r+p+b = 1) :
    Z D θ m k l r p b =
      ∑ s ∈ range (supportCap h + 1), (m.choose s : ℝ) *
        ∑ i : Witness D θ s k with active (space i) = univ,
          w i * actual r p b (space i)^l := by
  have ht : ∀ i : Witness D θ m k, i ∈ univ → (active (space i)).card ∈ range (supportCap h+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (active_le_cap hθ i))
  rw [Z, ← sum_fiberwise_of_maps_to ht]
  have hpos : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  exact sum_congr rfl fun s _ => Z_at_size hpos hlaw D m k l s

theorem Z_placements (hθ : 0 < θ) :
    ∃ S : ℕ, ∀ (D : Bool) (m k l : ℕ) (r p b : ℝ), r+p+b = 1 →
      Z D θ m k l r p b =
        ∑ s ∈ range (S+1), (m.choose s : ℝ) *
          ∑ i : Witness D θ s k with active (space i) = univ,
            w i * actual r p b (space i)^l := by
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hθ (by norm_num : (1/2:ℝ) < 1)
  exact ⟨supportCap h, Z_placements_of_dyadic hh.le⟩

end FiniteMath.Boundary.OneSide
end
