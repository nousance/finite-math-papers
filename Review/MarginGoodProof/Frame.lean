module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # Choosing pivot rows for the short relations and for the others

E is the space of relations modulo two, and ℓ i reads the coefficient at row i. -/

noncomputable section
namespace MarginGood
open Finset Module
open scoped Classical

variable {m : ℕ} {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]

/-- Independent rows extend to pivots for the whole space. -/
lemma extend_pivots {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (l : Fin m → Dual F E) {s t : Set (Fin m)} (hs : LinearIndepOn F l s) (hst : s ⊆ t)
    (sep : ∀ x : E, (∀ i ∈ t, l i x = 0) → x = 0) :
    ∃ b : Finset (Fin m), s ⊆ b ∧ (b : Set (Fin m)) ⊆ t ∧ LinearIndepOn F l b ∧ #b = finrank F E ∧
      ∀ x : E, (∀ i ∈ b, l i x = 0) → x = 0 := by
  obtain ⟨b, bt, sb, sp, li⟩ := exists_linearIndepOn_extension hs hst
  have sepb : ∀ x : E, (∀ i ∈ b, l i x = 0) → x = 0 := by
    intro x hx
    apply sep
    intro i hi
    have h1 : l i ∈ Submodule.span F (l '' b) := sp (Set.mem_image_of_mem _ hi)
    have h2 : Submodule.span F (l '' b) ≤ LinearMap.ker (Dual.eval F E x) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact hx j hj
    exact h2 h1
  have top : Submodule.span F (Set.range fun i : b => l i) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span F (Set.range fun i : b => l i))]
    have : (Submodule.span F (Set.range fun i : b => l i)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_dualCoannihilator] at hx
      exact sepb x fun i hi => hx _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    rw [this, Submodule.dualAnnihilator_bot]
  have card : Fintype.card b = finrank F E := by
    have B := Basis.mk (v := fun i : b => l i) li top.ge
    rw [← finrank_eq_card_basis B, Subspace.dual_finrank_eq]
  refine ⟨b.toFinset, by simpa using sb, by simpa using bt, by simpa using li, ?_, ?_⟩
  · rw [Set.toFinset_card, card]
  · intro x hx; exact sepb x fun i hi => hx i (by simpa using hi)

/-- Values on pivot rows can be prescribed. -/
lemma prescribe {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (l : Fin m → Dual F E) (b : Finset (Fin m)) (card : #b = finrank F E)
    (sep : ∀ x : E, (∀ i ∈ b, l i x = 0) → x = 0) (a : Fin m → F) : ∃ x : E, ∀ i ∈ b, l i x = a i := by
  let L : E →ₗ[F] (b → F) := LinearMap.pi fun i => l i
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    exact sep x fun i hi => congrFun hx ⟨i, hi⟩
  have sur : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact inj
    · rw [Module.finrank_pi, Fintype.card_coe, card]
  obtain ⟨x, hx⟩ := sur fun i => a i
  exact ⟨x, fun i hi => congrFun hx ⟨i, hi⟩⟩

/-- The pivots of Lemma 4.1. S is the space of short relations. -/
theorem frame (l : Fin m → Dual (ZMod 2) E) (one : E) (hone : ∀ i, l i one = 1) (S : Submodule (ZMod 2) E)
    (oneS : one ∉ S) (tP tA : Set (Fin m)) (sepS : ∀ x ∈ S, (∀ i ∈ tP, l i x = 0) → x = 0)
    (sepA : ∀ x : E, (∀ i ∈ tA, l i x = 0) → x ∈ S) :
    ∃ (P Q : Finset (Fin m)) (i₀ : Fin m), (P : Set (Fin m)) ⊆ tP ∧ (Q : Set (Fin m)) ⊆ tA ∧ i₀ ∈ tA ∧
      i₀ ∉ P ∧ i₀ ∉ Q ∧ Disjoint P Q ∧ #P = finrank (ZMod 2) S ∧ #P + 1 + #Q = finrank (ZMod 2) E ∧
      (∀ x : E, (∀ i ∈ P, l i x = 0) → l i₀ x = 0 → (∀ i ∈ Q, l i x = 0) → x = 0) ∧
      (∀ a ∈ P, ∃ x ∈ S, ∀ i ∈ P, l i x = if i = a then 1 else 0) ∧
      ∀ z : E, z ≠ 0 → (∀ i ∈ P, l i z = 0) → l i₀ z = 0 → z ∉ S ∧ z + one ∉ S := by
  obtain ⟨P, -, PtP, liP, cP, sP⟩ := extend_pivots (E := S) (fun i => (l i).comp S.subtype)
    (linearIndepOn_empty (ZMod 2) _) (Set.empty_subset tP) (fun x hx => Subtype.ext (sepS x x.2 hx))
  have liP' : LinearIndepOn (ZMod 2) l P := by
    refine LinearIndependent.of_comp (Submodule.dualRestrict S) ?_
    exact liP
  obtain ⟨e, he⟩ := prescribe (E := S) (fun i => (l i).comp S.subtype) P cP sP fun _ => 1
  have he' : ∀ i ∈ P, l i (e : E) = 1 := he
  set y := one - e with hy
  have y0 : y ∉ S := fun h => oneS (by simpa [hy] using S.add_mem h e.2)
  have yP : ∀ i ∈ P, l i y = 0 := fun i hi => by rw [hy, map_sub, hone, he' i hi, sub_self]
  obtain ⟨i₀, h0A, h0y⟩ : ∃ i ∈ tA, l i y ≠ 0 := by
    by_contra h; push Not at h; exact y0 (sepA y h)
  have h0P : i₀ ∉ P := fun h => h0y (yP i₀ h)
  have li0 : LinearIndepOn (ZMod 2) l (insert i₀ (P : Set (Fin m))) := by
    apply liP'.insert
    intro h
    have h2 : Submodule.span (ZMod 2) (l '' P) ≤ LinearMap.ker (Dual.eval (ZMod 2) E y) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact yP j hj
    exact h0y (h2 h)
  obtain ⟨b, sb, bt, -, cb, sepb⟩ := extend_pivots l li0 (t := insert i₀ (P : Set (Fin m)) ∪ tA)
    Set.subset_union_left (by
      intro x hx
      have xS := sepA x fun i hi => hx i (Or.inr hi)
      exact congrArg Subtype.val (sP ⟨x, xS⟩ fun i hi => hx i (Or.inl (Or.inr hi))))
  have sb' : insert i₀ P ⊆ b := by
    intro i hi
    apply sb
    simpa using hi
  refine ⟨P, b \ insert i₀ P, i₀, PtP, ?_, h0A, h0P, by simp, ?_, cP, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' := mem_sdiff.1 (mem_coe.1 hi)
    rcases bt hi'.1 with h | h
    · exact absurd (by simpa using h) hi'.2
    · exact h
  · rw [disjoint_left]; intro i hi h; exact (mem_sdiff.1 h).2 (mem_insert_of_mem hi)
  · have := card_sdiff_add_card_eq_card sb'
    rw [card_insert_of_notMem h0P] at this
    omega
  · intro x h1 h2 h3
    apply sepb
    intro i hi
    by_cases h : i ∈ insert i₀ P
    · rcases mem_insert.1 h with rfl | h
      · exact h2
      · exact h1 i h
    · exact h3 i (mem_sdiff.2 ⟨hi, h⟩)
  · intro a ha
    obtain ⟨x, hx⟩ := prescribe (E := S) (fun i => (l i).comp S.subtype) P cP sP fun i => if i = a then 1 else 0
    exact ⟨x, x.2, hx⟩
  · intro z hz zP z0
    have zS : z ∉ S := fun h => hz (congrArg Subtype.val (sP ⟨z, h⟩ zP))
    refine ⟨zS, fun h => ?_⟩
    have two : ∀ x : E, x + x = 0 := fun x => by
      have : (2 : ZMod 2) = 0 := rfl
      rw [← two_smul (ZMod 2) x, this, zero_smul]
    have eq : (⟨z + one, h⟩ : S) = e := by
      rw [← sub_eq_zero]
      apply sP
      intro i hi
      change l i (z + one - e) = 0
      rw [map_sub, map_add, zP i hi, hone, he' i hi]; simp
    have : z = y := by
      have h1 : z + one = e := congrArg Subtype.val eq
      have h2 : z + one + (one + e) = e + (one + e) := by rw [h1]
      have h3 : z + one + (one + e) = z + e + (one + one) := by abel
      have h4 : (e : E) + (one + e) = one + (e + e) := by abel
      rw [h3, h4, two, two, add_zero, add_zero] at h2
      rw [hy, ← h2]; abel
    exact h0y (this ▸ z0)

end MarginGood
