module

public import Review.CliqueCountProof.CliquePadding
public import Review.CubeSectionProof.Sparsity

@[expose] public section
/-!
# A graph interval gives an interval of linear section sizes

Keep all k input coordinates. Use k² output slots, one per ordered pair.
A nonedge gets an endpoint sum, and a forbidden vertex gets a doubled
coordinate in its diagonal slot. Unused slots are zero. This gives a
single ambient dimension for the entire interval.
-/
noncomputable section
namespace CliqueCounts
open Finset Module CubeSections
open scoped Classical

variable {k : ℕ}

def attained (k y : ℕ) : Prop :=
  ∃ W : Submodule ℝ (Fin (k+k^2) → ℝ), finrank ℝ W = k ∧
    y = {x : Fin (k+k^2) → ℝ | x ∈ W ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard

theorem attained.mem {y : ℕ} (h : attained k y) : y ∈ linearSizes k := by
  obtain ⟨W,hW,h⟩ := h
  exact ⟨_,W,hW,h⟩

private def forbid (G : SimpleGraph (Fin k)) (U : Finset (Fin k)) (i j : Fin k) :=
  (i = j ∧ i ∉ U) ∨ (i ≠ j ∧ ¬G.Adj i j)

private lemma acceptable {G : SimpleGraph (Fin k)} {U S : Finset (Fin k)} :
    S ∈ restricted G U ↔ ∀ i ∈ S, ∀ j ∈ S, ¬forbid G U i j := by
  rw [restricted, mem_filter, mem_cliques]
  constructor
  · rintro ⟨hs,hu⟩ i hi j hj (⟨_,h⟩ | ⟨hne,h⟩)
    · exact h (hu hi)
    · exact h (hs hi hj hne)
  · intro h
    refine ⟨?_,fun i hi => by_contra fun h' => h i hi i hi (.inl ⟨rfl,h'⟩)⟩
    intro i hi j hj hne
    exact by_contra fun he => h i hi j hj (.inr ⟨hne,he⟩)

theorem edge_sums (G : SimpleGraph (Fin k)) (U : Finset (Fin k)) :
    attained k #(restricted G U) := by
  let I := Fin k ⊕ Fin k × Fin k
  let e : I ≃ Fin (k+k^2) := Fintype.equivFinOfCardEq (by simp [I,pow_two])
  let p : Fin k → (Fin k → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  let f : I → (Fin k → ℝ) →ₗ[ℝ] ℝ := Sum.elim p fun ij =>
    if forbid G U ij.1 ij.2 then p ij.1 + p ij.2 else 0
  let T : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+k^2) → ℝ) := LinearMap.pi fun i => f (e.symm i)
  have input (x : Fin k → ℝ) (i) : T x (e (.inl i)) = x i := by
    simp [T, f, p]
  have output (x : Fin k → ℝ) (i j) : T x (e (.inr (i,j))) =
      if forbid G U i j then x i + x j else 0 := by
    simp only [T,LinearMap.pi_apply,Equiv.symm_apply_apply,f,Sum.elim_inr]
    split <;> rfl
  have inj : Function.Injective T := by
    intro x y h
    exact funext fun i => by rw [← input x i, ← input y i, h]
  refine ⟨T.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, finrank_pi,Fintype.card_fin]
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun s _ => T (vector s))
  · intro s hs
    refine ⟨⟨_,rfl⟩,fun i => ?_⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    rcases i with i|⟨i,j⟩
    · rw [input]
      by_cases hi : i ∈ s <;> simp [vector,hi]
    · rw [output]
      split
      next h =>
        by_cases hi : i ∈ s
        · have hj : j ∉ s := fun hj => acceptable.mp hs i hi j hj h
          simp [vector,hi,hj]
        · by_cases hj : j ∈ s <;> simp [vector,hi,hj]
      next => exact Or.inl rfl
  · exact fun _ _ _ _ h => vector_inj (inj h)
  · rintro y ⟨⟨x,rfl⟩,h⟩
    let s := univ.filter fun i => x i = 1
    have eq : vector s = x := by
      ext i
      have hb := h (e (.inl i))
      rw [input] at hb
      rcases hb with h|h <;> simp [vector,s,h]
    refine ⟨s,?_,congrArg T eq⟩
    apply acceptable.mpr
    intro i hi j hj hf
    have hb := h (e (.inr (i,j)))
    rw [output,ite_eq_left hf,(mem_filter.mp hi).2,(mem_filter.mp hj).2] at hb
    norm_num at hb

theorem clique_section (G : SimpleGraph (Fin k)) : attained k #(cliques G) := by
  simpa [restricted] using edge_sums G univ

theorem transfer_interval {M : ℕ}
    (graphs : ∀ y, k < y → y ≤ M → ∃ G : SimpleGraph (Fin k), #(cliques G) = y) :
    ∀ y, 1 ≤ y → y ≤ M → attained k y := by
  intro y hy hM
  rcases lt_or_ge k y with h|h
  · obtain ⟨G,rfl⟩ := graphs y h hM
    exact clique_section G
  · obtain ⟨U,_,hu⟩ := exists_subset_card_eq
      (show y-1 ≤ #(univ : Finset (Fin k)) by simp; omega)
    have hr := edge_sums ⊥ U
    rwa [bottom_count,hu,Nat.sub_add_cancel hy] at hr

end CliqueCounts
