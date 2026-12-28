module

public import Review.ExpansionProof.SixLabelCircuit
public import Review.ExpansionProof.BiasDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Where a single zero can occur

Fix a complete projective parity class. A zero in that class is
impossible by the five-column circuit. If a different column vanishes,
any surviving opposite column would reduce all successful forms to axes.
Thus only the unique label opposite the complete class can vanish.
-/

def SoleOpposite (A : Rows m) (b : Bool) (i : Fin m) :=
  (ray A i).1 = !b ∧ ∀ j, j ≠ i → (ray A j).1 = b

theorem ray_mem (A : Rows m) (j : Fin m) : ray A j ∈ rays A :=
  mem_image_of_mem _ (mem_univ j)

theorem ray_eq {A : Rows m} {i : Fin m} {b : Bool} (h : (ray A i).1 = b) :
    ray A i = (b,(ray A i).2) := Prod.ext h rfl

theorem test_at_label {A : Rows m} {x : Coeff} {j : Fin m} :
    UnitSign (synth A x j) ↔ UnitSign (dot x (vertex (ray A j))) := by
  rw [synth_apply]
  constructor
  · intro h
    have hh := h.with_orientation (col A j).2
    rw [← mul_assoc, Core.sign_mul_self, one_mul] at hh
    exact hh
  · exact fun h => h.with_orientation _

theorem forced_tests {A : Rows m} {i : Fin m} {y : Fin m → Bool}
    (h : y ∈ forcedZero (rowSpan A) i) :
    ∃ x, synth A x = update (signs y) i 0 ∧ dot x (vertex (ray A i)) = 0 ∧
      ∀ j, j ≠ i → UnitSign (dot x (vertex (ray A j))) := by
  obtain ⟨x,hx⟩ := mem_forcedZero.mp h
  refine ⟨x,hx,synth_zero_of_eq A (by rw [hx, update_self]),?_⟩
  intro j hj
  rw [← test_at_label, hx, update_of_ne hj]
  exact ⟨y j,rfl⟩

theorem test_other {A : Rows m} {i : Fin m} {x : Coeff}
    (h : ∀ j, j ≠ i → UnitSign (dot x (vertex (ray A j))))
    {p : Ray} (hp : p ∈ rays A) (hne : p ≠ ray A i) : UnitSign (dot x (vertex p)) := by
  obtain ⟨j,-,rfl⟩ := mem_image.mp hp
  exact h j (fun he => hne (congrArg (ray A) he))

theorem survives_class {A : Rows m} {b : Bool} {i : Fin m} {x : Coeff}
    (hb : ∀ k, (b,k) ∈ rays A) (hi : (ray A i).1 = !b)
    (h : ∀ j, j ≠ i → UnitSign (dot x (vertex (ray A j)))) (k : Index) :
    UnitSign (dot x (vertex (b,k))) := by
  apply test_other h (hb k)
  intro he
  have : b = !b := (congrArg Prod.fst he).trans hi
  cases b <;> contradiction

theorem opposite_of_zero {A : Rows m} {b : Bool} {i : Fin m} {x : Coeff}
    (hb : ∀ k, (b,k) ∈ rays A) (ht : ∃ k, (!b,k) ∈ rays A)
    (hz : dot x (vertex (ray A i)) = 0)
    (h : ∀ j, j ≠ i → UnitSign (dot x (vertex (ray A j)))) :
    (ray A i).1 = !b := by
  obtain ⟨j,hj⟩ := ht
  by_contra hn
  have hi : (ray A i).1 = b := by cases b <;> cases he : (ray A i).1 <;> simp_all
  rw [ray_eq hi] at hz
  apply circuit_excludes_zero hz _ (test_other h hj ?_)
  · intro k hk
    apply test_other h (hb k)
    intro he
    exact hk (congrArg Prod.snd he)
  · intro he
    have : (!b) = b := (congrArg Prod.fst he).trans hi
    cases b <;> contradiction

theorem soleOpposite_of_forcedZero {A : Rows m} {b : Bool} {i : Fin m}
    (hb : ∀ k, (b,k) ∈ rays A) (ht : ∃ k, (!b,k) ∈ rays A)
    (hf : (forcedZero (rowSpan A) i).Nonempty) : SoleOpposite A b i := by
  obtain ⟨y,hy⟩ := hf
  obtain ⟨x,-,hz,h⟩ := forced_tests hy
  have hi := opposite_of_zero hb ht hz h
  refine ⟨hi,?_⟩
  intro j hj
  obtain ⟨q|q,hq⟩ := exists_candidate b (survives_class hb hi h)
  · rw [hq] at hz
    exact ((axis_pass q _).ne_zero hz).elim
  · by_contra hn
    have he : (ray A j).1 = !b := by cases b <;> cases he : (ray A j).1 <;> simp_all
    have hv := h j hj
    rw [hq, ray_eq he] at hv
    exact half_fail b q _ hv

theorem SoleOpposite.unique {A : Rows m} {b : Bool} {i j : Fin m}
    (hi : SoleOpposite A b i) (hj : SoleOpposite A b j) : i = j := by
  by_contra h
  have : (!b) = b := hi.1.symm.trans (hj.2 i h)
  cases b <;> contradiction

theorem SoleOpposite.size {A : Rows m} {b : Bool} {i : Fin m}
    (hi : SoleOpposite A b i) (ha : Injective (ray A)) : m ≤ 5 := by
  have hs : univ.image (ray A) ⊆ insert (ray A i) (parity b) := by
    apply image_subset_iff.mpr
    intro j _
    by_cases he : j = i
    · rw [he]; exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_parity.mpr (hi.2 j he))
  have hc := (card_le_card hs).trans (card_insert_le ..)
  rw [card_image_of_injective _ ha, card_univ, Fintype.card_fin, parity_card] at hc
  exact hc

theorem soleOpposite_five {A : Rows 5} {b : Bool}
    (hb : ∀ k, (b,k) ∈ rays A) (ht : ∃ k, (!b,k) ∈ rays A)
    (ha : Injective (ray A)) : ∃ i, SoleOpposite A b i := by
  obtain ⟨k,hk⟩ := ht
  obtain ⟨i,-,hi⟩ := mem_image.mp hk
  change ray A i = (!b,k) at hi
  have hn : ray A i ∉ parity b := by rw [hi, mem_parity]; cases b <;> simp
  have he : insert (ray A i) (parity b) = univ.image (ray A) := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff]
      exact ⟨ray_mem A i, image_subset_iff.mpr fun j _ => hb j⟩
    · rw [card_insert_of_notMem hn, parity_card, card_image_of_injective _ ha,
        card_univ, Fintype.card_fin]
  refine ⟨i, by rw [hi], ?_⟩
  intro j hj
  have h : ray A j ∈ insert (ray A i) (parity b) := he.symm ▸ ray_mem A j
  exact mem_parity.mp ((mem_insert.mp h).resolve_left (fun h => hj (ha h)))

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
