module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# Exchanging binary columns

Choose a basis among the last columns, then complete it by choosing a
basis among the images of the coordinate vectors in the quotient. The
two resulting blocks only need to determine a character by its values.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {F R : Type}

private lemma select_fourth_basis {I V : Type} [Fintype I] [AddCommGroup V] [Module Bit V]
    (a : I → V) :
    ∃ S : Finset I, S.card = Module.finrank Bit (Submodule.span Bit (Set.range a)) ∧
      ∀ v ∈ Submodule.span Bit (Set.range a), ∃ x : S → Bit, bitSum (fun i : S => a i) x = v := by
  obtain ⟨κ, f, hf, hspan, hind⟩ := exists_linearIndependent' Bit a
  let _ := Fintype.ofInjective f hf
  let S := (Set.range f).toFinset
  refine ⟨S, ?_, ?_⟩
  · rw [← hspan, finrank_span_eq_card hind, Set.toFinset_card]
    exact (Fintype.card_congr (Equiv.ofInjective f hf)).symm
  · intro v hv
    have he : Set.range (fun i : S => a i) = Set.range (a ∘ f) := by
      ext w
      simp [S, Function.comp_def]
    rw [← hspan, ← he, ← Fintype.range_linearCombination, LinearMap.mem_range] at hv
    obtain ⟨x, hx⟩ := hv
    exact ⟨x, (bitSum_linear _ _).trans hx⟩

/-- Spanning by the retained coordinate vectors together with selected residual columns. -/
def fourthSpans (D : Finset F) (J : Finset R) (d : R → F → Bit) : Prop :=
  ∀ v : F → Bit, ∃ (x : D → Bit) (y : J → Bit),
    bitSum (fun i : D => Pi.single (i : F) (1 : Bit)) x +
      bitSum (fun j : J => d j) y = v

variable [Fintype F] [Fintype R]

/-- The displaced coordinates have cardinality equal to the residual binary rank. -/
theorem fourth_exchange (d : R → F → Bit) :
    ∃ (D : Finset F) (J : Finset R),
      Dᶜ.card = Module.finrank Bit (Submodule.span Bit (Set.range d)) ∧
      fourthSpans D J d := by
  let W := Submodule.span Bit (Set.range d)
  let b := Pi.basisFun Bit F
  let a := W.mkQ ∘ b
  have ha : Submodule.span Bit (Set.range a) = ⊤ := by
    rw [show a = W.mkQ ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, LinearMap.range_eq_top.mpr W.mkQ_surjective]
  obtain ⟨D, hcard, hD⟩ := select_fourth_basis a
  obtain ⟨J, _, hJ⟩ := select_fourth_basis d
  rw [ha, finrank_top] at hcard
  refine ⟨D, J, ?_, ?_⟩
  · rw [card_compl, hcard, ← Module.finrank_pi Bit, ← W.finrank_quotient_add_finrank]
    exact Nat.add_sub_cancel_left _ _
  · intro v
    obtain ⟨x, hx⟩ := hD (W.mkQ v) (by rw [ha]; exact Submodule.mem_top)
    let u : F → Bit := bitSum (fun i : D => Pi.single (i : F) (1 : Bit)) x
    have hu : W.mkQ u = W.mkQ v := by
      simpa only [u, bitSum, map_sum, map_nsmul, a, b, Function.comp_apply,
        Pi.basisFun_apply] using hx
    have hv : v - u ∈ W := by
      rw [← W.ker_mkQ, LinearMap.mem_ker, map_sub, hu, sub_self]
    obtain ⟨y, hy⟩ := hJ (v - u) hv
    exact ⟨x, y, by rw [hy]; exact add_sub_cancel _ _⟩

/-- Splitting the original coordinate basis into a set and its complement. -/
theorem fourth_original (D : Finset F) :
    fourthSpans D Dᶜ (fun i : F => Pi.single i 1) := by
  intro v
  refine ⟨fun i => v i, fun j => v j, ?_⟩
  let f (i : F) := (v i).val • (Pi.single i 1 : F → Bit)
  change (∑ i : D, f i) + (∑ i : ↥(Dᶜ : Finset F), f i) = v
  rw [← D.sum_subtype (fun _ => Iff.rfl), ← Dᶜ.sum_subtype (fun _ => Iff.rfl),
    sum_add_sum_compl]
  funext i
  rw [Finset.sum_apply, Fintype.sum_eq_single i]
  · simp only [f, Pi.smul_apply, Pi.single_eq_same]
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  · intro j hj
    simp [f, Pi.single_eq_of_ne (Ne.symm hj)]

end LazyWalk.Exact
