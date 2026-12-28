module

public import Review.BinaryProductProof.ProjectiveSystem

@[expose] public section

/-!
# Completing a family of columns

A minimal extension of a spanning set needs one new column per missing
dimension. For sign columns, it takes at most one of a column and its
negative. A second application with empty starting family gives a row basis.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical
variable {I : Type} [Fintype I]

lemma dim_insert {v : I → ℝ} {X : Finset (I → ℝ)} (h : v ∉ space X) :
    dim (insert v X) = dim X + 1 := by
  have nz : v ≠ 0 := by rintro rfl; exact h (Submodule.zero_mem _)
  have lt : space X < space (insert v X) := by
    have le : space X ≤ space (insert v X) := Submodule.span_mono (subset_insert _ _)
    apply lt_of_le_not_ge le
    exact fun e => h (e (Submodule.subset_span (mem_insert_self _ _)))
  have lo : dim X < dim (insert v X) := Submodule.finrank_lt_finrank_of_lt lt
  have hi : dim (insert v X) ≤ 1 + dim X := by
    unfold dim space
    rw [coe_insert, Submodule.span_insert]
    have eq := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {v}) (Submodule.span ℝ (X : Set _))
    rw [finrank_span_singleton nz] at eq
    omega
  omega

structure Complement (X C : Finset (I → ℝ)) where
  U : Finset (I → ℝ)
  sub : U ⊆ C
  fresh : ∀ u ∈ U, u ∉ space X
  unique : ∀ u ∈ U, -u ∉ U
  span : space (U ∪ X) = space C
  size : #U + dim X = dim C

theorem complete {X C : Finset (I → ℝ)} (inc : X ⊆ C) : Nonempty (Complement X C) := by
  suffices aux : ∀ n : ℕ, ∀ Y : Finset (I → ℝ), Y ⊆ C → dim C ≤ dim Y + n →
      Nonempty (Complement Y C) from aux (dim C) X inc (by omega)
  intro n
  induction n with
  | zero =>
    intro Y sub h
    have le : space Y ≤ space C := Submodule.span_mono sub
    have e := Submodule.eq_of_le_of_finrank_le le (show dim C ≤ dim Y by omega)
    exact ⟨⟨∅, empty_subset _, by simp, by simp, by simpa,
      by rw [card_empty, zero_add]; unfold dim; rw [e]⟩⟩
  | succ n ih =>
    intro Y sub h
    by_cases e : dim C ≤ dim Y + n
    · exact ih Y sub e
    have missing : ∃ v ∈ C, v ∉ space Y := by
      by_contra! no
      have le : space C ≤ space Y := Submodule.span_le.mpr no
      have d : dim C ≤ dim Y := Submodule.finrank_mono le
      omega
    obtain ⟨v,hv,nv⟩ := missing
    have hv0 : v ≠ 0 := by rintro rfl; exact nv (Submodule.zero_mem _)
    have size := dim_insert nv
    obtain ⟨E⟩ := ih (insert v Y) (insert_subset hv sub) (by omega)
    have disj : v ∉ E.U := fun hv =>
      E.fresh v hv (Submodule.subset_span (mem_insert_self _ _))
    have neg : -v ∉ E.U := fun hv =>
      E.fresh (-v) hv ((space (insert v Y)).neg_mem (Submodule.subset_span (mem_insert_self _ _)))
    refine ⟨⟨insert v E.U, insert_subset hv E.sub, ?_, ?_, ?_, ?_⟩⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact nv
      have le : space Y ≤ space (insert v Y) := Submodule.span_mono (subset_insert _ _)
      exact fun h => E.fresh u hu (le h)
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · rw [mem_insert, not_or]
        exact ⟨fun e => hv0 (neg_eq_self.mp e), neg⟩
      rw [mem_insert, not_or]
      refine ⟨fun e => neg ?_, E.unique u hu⟩
      have z : -v = u := by rw [← e, neg_neg]
      rw [z]
      exact hu
    · rw [show insert v E.U ∪ Y = E.U ∪ insert v Y by
        ext; simp]
      exact E.span
    · rw [card_insert_of_notMem disj]
      have := E.size
      omega

namespace Complement

variable {X C : Finset (I → ℝ)} (E : Complement X C)

theorem avoid (f : I → ℝ) (h : f ∈ E.U) : f ∉ X :=
  fun g => E.fresh _ h (Submodule.subset_span g)

lemma many (hx : Closed X) :
    #(X ∪ (E.U ∪ E.U.image Neg.neg)) = #X + 2 * #E.U := by
  have u : Disjoint E.U (E.U.image Neg.neg) := by
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact E.unique u hu hv
  have x : Disjoint X (E.U ∪ E.U.image Neg.neg) := by
    apply disjoint_left.mpr
    intro v hv h
    rcases mem_union.mp h with h|h
    · exact E.avoid _ h hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact E.avoid _ hu (by simpa using hx _ hv)
  rw [card_union_of_disjoint x, card_union_of_disjoint u, card_image_of_injective _ neg_injective]
  omega

lemma within (inc : X ⊆ C) (hc : Closed C) :
    X ∪ (E.U ∪ E.U.image Neg.neg) ⊆ C := by
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · exact inc hv
  rcases mem_union.mp hv with hv|hv
  · exact E.sub hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  exact hc _ (E.sub hu)

lemma represent {f : I → ℝ} (hf : f ∈ C) :
    ∃ L : (E.U → ℝ) →ₗ[ℝ] ℝ, ∃ g ∈ space X,
      ∀ i, f i = L (rowEval E.U i) + g i := by
  have mem : f ∈ Submodule.span ℝ (↑(E.U ∪ X) : Set _) := by
    change f ∈ space _
    rw [E.span]
    exact Submodule.subset_span hf
  clear hf
  induction mem using Submodule.span_induction with
  | mem v hv =>
    rcases mem_union.mp hv with hv|hv
    · refine ⟨LinearMap.proj ⟨v,hv⟩,0,Submodule.zero_mem _,fun i => ?_⟩
      exact (add_zero _).symm
    · exact ⟨0,v,Submodule.subset_span hv,fun _ => (zero_add _).symm⟩
  | zero =>
    exact ⟨0,0,Submodule.zero_mem _,fun _ => (zero_add _).symm⟩
  | add f g _ _ a b =>
    obtain ⟨F,u,hu,fa⟩ := a
    obtain ⟨G,v,hv,gb⟩ := b
    refine ⟨F+G,u+v,(space X).add_mem hu hv,fun i => ?_⟩
    simp only [Pi.add_apply, LinearMap.add_apply, fa, gb]
    ring
  | smul a f _ e =>
    obtain ⟨F,u,hu,fa⟩ := e
    refine ⟨a • F,a • u,(space X).smul_mem a hu,fun i => ?_⟩
    simp only [Pi.smul_apply, LinearMap.smul_apply, fa, smul_eq_mul]
    ring

end Complement
end SignProjection
