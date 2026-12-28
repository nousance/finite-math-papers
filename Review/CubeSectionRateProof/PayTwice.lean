module

public import Review.CubeSectionRateProof.Expose

@[expose] public section
/-! # Paying for shifts and coefficients together -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false

variable {ι J P : Type*} [Fintype ι]

lemma Full.subset {a : J → ι → ℚ} {T S : Finset J} {D : Finset ι} (h : Full a T D) (hS : S ⊆ T) :
    Full a S D := by
  intro c hc t ht
  have := h (fun t => if t ∈ S then c t else 0) (fun i hi => by
    refine Eq.trans ?_ (hc i hi)
    rw [← sum_subset hS (fun t _ hts => by simp [hts])]
    exact sum_congr rfl fun t ht => by simp [ht]) t (hS ht)
  simpa [ht] using this

/-- The chosen tests alone. -/
lemma chosen_count (e : P → ι) (β : P → ℚ) (lam : P → ι → ℚ) (T : Finset P) (H : Finset ι)
    (hf : Full lam T H) :
    (∑ x ∈ H.powerset, #((T.image e).powerset.filter fun y => ∀ p ∈ T,
      (if e p ∈ y then 1 else 0) + (β p + ∑ i ∈ x, lam p i) = 0 ∨
      (if e p ∈ y then 1 else 0) + (β p + ∑ i ∈ x, lam p i) = 1)) * 2^#T ≤ 3^#T * 2^#H := by
  have h1 : ∀ x, #((T.image e).powerset.filter fun y => ∀ p ∈ T,
      (if e p ∈ y then 1 else 0) + (β p + ∑ i ∈ x, lam p i) = 0 ∨
      (if e p ∈ y then 1 else 0) + (β p + ∑ i ∈ x, lam p i) = 1) ≤
      ∑ S ∈ T.powerset, if ∀ p ∈ S, ∑ i ∈ x, lam p i = - β p then 1 else 0 := by
    intro x
    let Z := T.filter fun p => ∑ i ∈ x, lam p i = - β p
    have h2 : ∑ S ∈ T.powerset, (if ∀ p ∈ S, ∑ i ∈ x, lam p i = - β p then 1 else 0) =
        #Z.powerset := by
      rw [← sum_filter, ← card_eq_sum_ones]
      congr 1
      ext S
      simp only [mem_filter, mem_powerset, Z]
      constructor
      · rintro ⟨h, h'⟩ p hp
        exact mem_filter.mpr ⟨h hp, h' p hp⟩
      · intro h
        exact ⟨fun p hp => (mem_filter.mp (h hp)).1, fun p hp => (mem_filter.mp (h hp)).2⟩
    rw [h2]
    refine card_le_card_of_injOn (fun y => Z.filter fun p => e p ∈ y) ?_ ?_
    · intro y _
      exact mem_powerset.mpr (filter_subset _ _)
    · intro y hy z hz hyz
      dsimp only at hyz
      obtain ⟨hy, hy'⟩ := mem_filter.mp hy
      obtain ⟨hz, hz'⟩ := mem_filter.mp hz
      have key : ∀ p ∈ T, (e p ∈ y ↔ e p ∈ z) := by
        intro p hp
        by_cases hpZ : p ∈ Z
        · have := congrArg (p ∈ ·) hyz
          simpa [hpZ] using this
        · have hne : ∑ i ∈ x, lam p i ≠ - β p := fun h => hpZ (mem_filter.mpr ⟨hp, h⟩)
          have h3 := hy' p hp
          have h4 := hz' p hp
          by_cases h5 : e p ∈ y <;> by_cases h6 : e p ∈ z <;> simp only [h5, h6, ite_true, ite_false] at h3 h4 ⊢
          all_goals
            exfalso
            rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
              exact hne (by linarith)
      ext i
      constructor
      · intro hi
        obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_powerset.mp hy hi)
        exact (key p hp).mp hi
      · intro hi
        obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_powerset.mp hz hi)
        exact (key p hp).mpr hi
  calc _ ≤ (∑ x ∈ H.powerset, ∑ S ∈ T.powerset,
        if ∀ p ∈ S, ∑ i ∈ x, lam p i = - β p then 1 else 0) * 2^#T :=
        Nat.mul_le_mul_right _ (sum_le_sum fun x _ => h1 x)
    _ = ∑ S ∈ T.powerset, #(H.powerset.filter fun x => ∀ p ∈ S, ∑ i ∈ x, lam p i = - β p) * 2^#T := by
        rw [sum_comm, sum_mul]
        exact sum_congr rfl fun S _ => by rw [card_filter]
    _ ≤ ∑ S ∈ T.powerset, 2^#H * (1^#S * 2^(#T - #S)) := by
        refine sum_le_sum fun S hS => ?_
        have hS' := mem_powerset.mp hS
        have h3 := cube_codim lam S (fun p => - β p) (hf.subset hS')
        rw [← Nat.add_sub_cancel' (card_le_card hS'), pow_add, ← mul_assoc, one_pow, one_mul]
        rw [Nat.add_sub_cancel' (card_le_card hS')]
        exact Nat.mul_le_mul_right _ h3
    _ = _ := by rw [← mul_sum, sum_pow_mul_eq_add_pow, mul_comm]

/-- The largest number of subsets with the same sum. -/
def maxHits {κ G : Type*} [Fintype κ] [AddCommGroup G] (w : κ → G) : ℕ :=
  univ.sup fun x : Finset κ => #(univ.filter fun y : Finset κ => ∑ i ∈ y, w i = ∑ i ∈ x, w i)

lemma hits_le_max {κ G : Type*} [Fintype κ] [AddCommGroup G] (w : κ → G) (z : G) :
    #(univ.filter fun y : Finset κ => ∑ i ∈ y, w i = z) ≤ maxHits w := by
  by_cases h : ∃ x : Finset κ, ∑ i ∈ x, w i = z
  · obtain ⟨x, rfl⟩ := h
    exact le_sup (f := fun x : Finset κ =>
      #(univ.filter fun y : Finset κ => ∑ i ∈ y, w i = ∑ i ∈ x, w i)) (mem_univ x)
  · rw [card_eq_zero.mpr]
    · exact Nat.zero_le _
    · exact filter_eq_empty_iff.mpr fun x _ hx => h ⟨x, hx⟩

end CubeRate
