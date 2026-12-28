module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Review.SymmCountStructureProof.Intersection

@[expose] public section

/-! # The coordinate matroid of a subspace -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Module

variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type} [Field K]

/-- Vectors vanishing on `X`. -/
def vanish (K : Type) [Field K] (X : Finset σ) : Submodule K (σ → K) where
  carrier := {v | ∀ i ∈ X, v i = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  smul_mem' := by intro c a ha i hi; simp [ha i hi]

theorem mem_vanish {X : Finset σ} {v : σ → K} : v ∈ vanish K X ↔ ∀ i ∈ X, v i = 0 := Iff.rfl

def lrank (L : Submodule K (σ → K)) (X : Finset σ) : ℕ :=
  finrank K L - finrank K ↥(L ⊓ vanish K X)

theorem lrank_add (L : Submodule K (σ → K)) (X : Finset σ) :
    lrank L X + finrank K ↥(L ⊓ vanish K X) = finrank K L :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

theorem lrank_univ (L : Submodule K (σ → K)) : lrank L univ = finrank K L := by
  have : L ⊓ vanish K univ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    exact funext fun i => hv.2 i (mem_univ i)
  have h := lrank_add L univ
  rw [this, finrank_bot] at h
  exact h

/-- Restriction to the coordinates `X`. -/
def restrict (L : Submodule K (σ → K)) (X : Finset σ) : L →ₗ[K] (X → K) :=
  (LinearMap.funLeft K K (fun i : X => i.1)).comp L.subtype

theorem lrank_eq (L : Submodule K (σ → K)) (X : Finset σ) :
    lrank L X = finrank K (LinearMap.range (restrict L X)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (restrict L X)
  have h2 := lrank_add L X
  have h3 : finrank K (LinearMap.ker (restrict L X)) = finrank K ↥(L ⊓ vanish K X) := by
    have : L ⊓ vanish K X = (LinearMap.ker (restrict L X)).map L.subtype := by
      ext v
      simp only [Submodule.mem_inf, mem_vanish, Submodule.mem_map, LinearMap.mem_ker,
        Submodule.subtype_apply]
      constructor
      · rintro ⟨hv, h⟩
        exact ⟨⟨v, hv⟩, funext fun i => h i.1 i.2, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, fun i hi => congrFun hw ⟨i, hi⟩⟩
    rw [this, Submodule.finrank_map_subtype_eq]
  omega

/-- Prescribed values on `X` are attained in `L`. -/
def Free (L : Submodule K (σ → K)) (X : Finset σ) : Prop :=
  ∀ c : σ → K, ∃ v ∈ L, ∀ i ∈ X, v i = c i

theorem free_iff (L : Submodule K (σ → K)) (X : Finset σ) : Free L X ↔ lrank L X = X.card := by
  have hs : Free L X ↔ Function.Surjective (restrict L X) := by
    constructor
    · intro h c
      obtain ⟨v, hv, e⟩ := h fun i => if hi : i ∈ X then c ⟨i, hi⟩ else 0
      refine ⟨⟨v, hv⟩, funext fun i => ?_⟩
      have := e i.1 i.2
      simpa [restrict, LinearMap.funLeft] using this
    · intro h c
      obtain ⟨w, hw⟩ := h fun i => c i.1
      exact ⟨w.1, w.2, fun i hi => congrFun hw ⟨i, hi⟩⟩
  rw [hs, lrank_eq, ← LinearMap.range_eq_top]
  constructor
  · intro h; rw [h, finrank_top]; simp
  · intro h; exact Submodule.eq_top_of_finrank_eq (by rw [h]; simp)

theorem rankFn (L : Submodule K (σ → K)) : RankFn (lrank L) := by
  refine ⟨?_, fun X Y h => ?_, fun X Y => ?_, fun e => ?_⟩
  · have := (free_iff L ∅).1 fun c => ⟨0, L.zero_mem, by simp⟩
    simpa using this
  · have h1 := lrank_add L X
    have h2 := lrank_add L Y
    have h3 : finrank K ↥(L ⊓ vanish K Y) ≤ finrank K ↥(L ⊓ vanish K X) :=
      Submodule.finrank_mono (inf_le_inf_left _ fun v hv i hi => hv i (h hi))
    omega
  · have h1 := lrank_add L X
    have h2 := lrank_add L Y
    have h3 := lrank_add L (X ∪ Y)
    have h4 := lrank_add L (X ∩ Y)
    have h5 := Submodule.finrank_sup_add_finrank_inf_eq (L ⊓ vanish K X) (L ⊓ vanish K Y)
    have h6 : finrank K ↥((L ⊓ vanish K X) ⊔ (L ⊓ vanish K Y)) ≤
        finrank K ↥(L ⊓ vanish K (X ∩ Y)) := by
      refine Submodule.finrank_mono (sup_le ?_ ?_) <;>
        exact inf_le_inf_left _ fun v hv i hi => hv i (by simp at hi; tauto)
    have h7 : finrank K ↥((L ⊓ vanish K X) ⊓ (L ⊓ vanish K Y)) ≤
        finrank K ↥(L ⊓ vanish K (X ∪ Y)) := by
      refine Submodule.finrank_mono fun v hv => ⟨hv.1.1, fun i hi => ?_⟩
      rcases mem_union.1 hi with h | h
      · exact hv.1.2 i h
      · exact hv.2.2 i h
    omega
  · rw [lrank_eq]
    exact (Submodule.finrank_le _).trans (by simp)

/-- If the rank stays below the full one on `X`, a nonzero vector of `L` vanishes there. -/
theorem exists_vanish (L : Submodule K (σ → K)) (X : Finset σ) (h : lrank L X < lrank L univ) :
    ∃ v ∈ L, v ≠ 0 ∧ ∀ i ∈ X, v i = 0 := by
  have h1 := lrank_add L X
  rw [lrank_univ] at h
  have : 0 < finrank K ↥(L ⊓ vanish K X) := by omega
  have hne : L ⊓ vanish K X ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at this; omega
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv.1, h0, hv.2⟩

theorem eq_zero_of_full (L : Submodule K (σ → K)) (X : Finset σ) (h : lrank L X = lrank L univ)
    (v : σ → K) (hv : v ∈ L) (hX : ∀ i ∈ X, v i = 0) : v = 0 := by
  have h1 := lrank_add L X
  rw [lrank_univ] at h
  have : finrank K ↥(L ⊓ vanish K X) = 0 := by omega
  have hb := Submodule.finrank_eq_zero.1 this
  have : v ∈ L ⊓ vanish K X := ⟨hv, hX⟩
  rwa [hb] at this

/-- The unique dual vector at `c`, supported off `S` apart from `c`. -/
theorem dual_vector (L : Submodule K (σ → K)) (S T : Finset σ) (c : σ)
    (h1 : lrank L (S ∪ T) = lrank L univ) (h2 : lrank L (S ∪ T.erase c) < lrank L univ) :
    ∃ v ∈ L, v c = 1 ∧ ∀ i ∈ S ∪ T.erase c, v i = 0 := by
  obtain ⟨v, hv, h0, hz⟩ := exists_vanish L _ h2
  have hvc : v c ≠ 0 := by
    intro h
    refine h0 (eq_zero_of_full L _ h1 v hv fun i hi => ?_)
    by_cases hic : i = c
    · rw [hic, h]
    · refine hz i ?_
      simp only [mem_union, mem_erase] at hi ⊢; tauto
  refine ⟨(v c)⁻¹ • v, L.smul_mem _ hv, by simp [hvc], fun i hi => by simp [hz i hi]⟩

end FiniteMath.SymmCount
