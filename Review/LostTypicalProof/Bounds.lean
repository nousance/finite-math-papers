module

public import Review.LostTypicalProof.PartFour

@[expose] public section

/-!
# Theorem 6.1, Parts 2, 3 and 4
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

variable {r h : ℕ} {P : Measure (Simplex (Fin (r+1)))}

theorem part_two [prob : IsProbabilityMeasure P] (hP : hasDensity P) (hr : 1 ≤ r) (hh : 1 ≤ h) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (blend ⊤ p w) ≤ ((max (4*h) (2*(r+1)) : ℕ) : ℕ∞) := by
  filter_upwards [generic_first (h := h) hP ⟨0, hr⟩] with p inj w hw tw
  exact size_le (interpolate hr hh p hw tw inj)

theorem part_three [prob : IsProbabilityMeasure P] (hP : hasDensity P) (hr : 1 ≤ r) (hh : 1 ≤ h) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ((2*(r+1) : ℕ) : ℕ∞) ≤ size ⊤ (blend ⊤ p w) := by
  filter_upwards [generic_interior (h := h) hP] with p int w hw tw
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  have := Order.add_one_le_of_lt (lt_size
    (split_atom hr p hw tw ⟨0, hh⟩ (int _).1 (int _).2 (n := 2*(r+1)-1) (by omega)))
  have e : 2*(r+1) = (2*(r+1)-1) + 1 := by omega
  rw [e]
  exact_mod_cast this

theorem part_four [prob : IsProbabilityMeasure P] (hP : hasDensity P) (hr : 1 ≤ r) {n : ℕ}
    (H : (∃ z : Fin h → Fin r → ℝ, rigid n z) ∨ ∃ z : Fin h → Fin r → ℂ, rigid n z) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (n : ℕ∞) < size ⊤ (blend ⊤ p w) := by
  have R : ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), rigid n fun j => place (p j).1 := by
    rcases H with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact rigid_real hP hz
    · exact rigid_complex hP hz
  filter_upwards [generic_interior (h := h) hP, R] with p int R w hw tw
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  exact lt_size (rigid_lower hr p hw tw int R)

theorem part_four_count [prob : IsProbabilityMeasure P] (hP : hasDensity P) (hr : 1 ≤ r)
    (hh : 1 ≤ h) {n : ℕ} (hn : monomials r (n-2) ≤ h) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (n : ℕ∞) < size ⊤ (blend ⊤ p w) :=
  part_four hP hr (.inl (count_rigid hh hn))

end FiniteMath.LostTypical
