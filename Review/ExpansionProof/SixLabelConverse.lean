module

public import Review.ExpansionProof.SixLabelEquation

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Converse for normalized five-term equations

Fixing the doubled sign to be positive leaves exactly eighty candidate
equations. The eighty previously counted cores inject into this family,
so every candidate defines a core. Two positive and two negative signed
ordinary positions give a witness for the exceptional zero.
-/

theorem mem_equationSpace {i : Fin m} {σ : Fin m → Bool} {x : Fin m → ℝ} :
    x ∈ equationSpace i σ ↔
      2 * sign (σ i) * x i = ∑ j ∈ univ.erase i, sign (σ j) * x j := Iff.rfl

theorem equationSpace_twist (i : Fin m) (σ : Fin m → Bool) (b : Bool) :
    equationSpace i (fun j => twist b (σ j)) = equationSpace i σ := by
  ext x
  rw [mem_equationSpace, mem_equationSpace]
  simp_rw [sign_twist]
  have hl : 2 * (sign b * sign (σ i)) * x i = sign b * (2 * sign (σ i) * x i) := by ring
  have hr : (∑ j ∈ univ.erase i, sign b * sign (σ j) * x j) =
      sign b * (∑ j ∈ univ.erase i, sign (σ j) * x j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  rw [hl,hr]
  exact mul_right_inj' (sign_ne_zero b)

abbrev EquationCode := Fin 5 × (Fin 4 → Bool)

def normalized (p : EquationCode) : Space 5 :=
  equationSpace p.1 (p.1.insertNth (α := fun _ => Bool) true p.2)

theorem represented (i : Fin 5) (σ : Fin 5 → Bool) :
    equationSpace i σ ∈ univ.image normalized := by
  let t := fun j => twist (σ i) (σ j)
  have ht : t i = true := by unfold t; cases σ i <;> rfl
  refine mem_image.mpr ⟨(i,i.removeNth t),mem_univ _,?_⟩
  change equationSpace i (i.insertNth (α := fun _ => Bool) true (i.removeNth t)) = _
  rw [Fin.insertNth_removeNth, ← ht, update_eq_self]
  exact equationSpace_twist i σ (σ i)

theorem forcedZero_equation (i : Fin 5) (σ : Fin 5 → Bool) :
    (forcedZero (equationSpace i σ) i).Nonempty := by
  let t : Fin 4 → Bool := ![true,true,false,false]
  let y := i.insertNth (α := fun _ => Bool) true
    (fun k => twist (σ (i.succAbove k)) (t k))
  refine ⟨y,mem_forcedZero.mpr (mem_equationSpace.mpr ?_)⟩
  rw [update_self,mul_zero]
  calc
    (0:ℝ) = ∑ k, sign (t k) := by
      norm_num [Fin.sum_univ_four,t,sign,FiniteMath.Review.ExpansionGeometry.sign]
    _ = _ := by
      apply sum_bij (fun k _ => i.succAbove k)
      · exact fun k _ => mem_erase.mpr ⟨i.succAbove_ne k, mem_univ _⟩
      · exact fun _ _ _ _ he => Fin.succAbove_inj.mp he
      · intro j hj
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (mem_erase.mp hj).1
        exact ⟨k,mem_univ _,hk⟩
      · intro k _
        rw [update_of_ne (i.succAbove_ne k)]
        change sign (t k) = sign (σ (i.succAbove k)) * sign (y (i.succAbove k))
        unfold y
        rw [Fin.insertNth_apply_succAbove, sign_twist, ← mul_assoc, Core.sign_mul_self, one_mul]

end FourCube

end FiniteMath.Boundary.Expansion.Sixth

namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Sixth Sixth.FourCube
open scoped Classical

theorem cores_five_eq : cores 5 1 = univ.image normalized := by
  apply eq_of_subset_of_card_le
  · intro V hV
    obtain ⟨i,-,hc,-⟩ := cores_five_forcedZero hV
    have hi := card_pos.mp (show 0 < (forcedZero V i).card from by omega)
    obtain ⟨σ,hσ⟩ := cores_five_circuit hV hi
    have he : V = equationSpace i σ := Submodule.ext hσ
    rw [he]
    exact represented i σ
  · apply card_image_le.trans
    rw [card_univ, card_cores_four 5 1 rfl]
    simp [EquationCode]

theorem cores_five_circuit_iff {V : Space 5} {i : Fin 5} :
    V ∈ cores 5 1 ∧ (forcedZero V i).Nonempty ↔
      ∃ σ : Fin 5 → Bool, ∀ x, x ∈ V ↔
        2 * sign (σ i) * x i = ∑ j ∈ univ.erase i, sign (σ j) * x j := by
  constructor
  · exact fun h => cores_five_circuit h.1 h.2
  · rintro ⟨σ,hσ⟩
    have he : V = equationSpace i σ := Submodule.ext hσ
    rw [he,cores_five_eq]
    exact ⟨represented i σ,forcedZero_equation i σ⟩

end FiniteMath.Boundary.Expansion.Lift
end
