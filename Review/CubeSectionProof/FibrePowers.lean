module

public import Review.CubeSectionProof.Exposure

@[expose] public section
/-!
# Fibres of unary tests and sparse sums

The binary weight is not needed for the qualitative theorem. It suffices
to cover all counts by polynomially many sums of powers of two.
-/

noncomputable section
namespace CubeSections
open Finset
open scoped Classical

variable {ι J : Type*}

/-- When offsets change only in rows with zero residual coefficients,
any two nonempty solution sets coincide. -/
lemma same_solutions {s : Finset ι} {a : J → ι → ℝ} {b c : J → ℝ}
    (h : ∀ j, b j = c j ∨ ∀ i ∈ s, a j i = 0)
    (hb : (solutions s a b).Nonempty) (hc : (solutions s a c).Nonempty) :
    solutions s a b = solutions s a c := by
  obtain ⟨x,hx⟩ := hb
  obtain ⟨y,hy⟩ := hc
  obtain ⟨hx,px⟩ := mem_solutions.mp hx
  obtain ⟨hy,py⟩ := mem_solutions.mp hy
  ext z
  simp only [mem_solutions]
  refine and_congr_right fun hz => forall_congr' fun j => ?_
  rcases h j with he|hn
  · rw [he]
  · have eq : ∀ u ⊆ s, ∑ i ∈ u, a j i = 0 :=
      fun u hu => sum_eq_zero fun i hi => hn i (hu hi)
    have h₁ := px j
    have h₂ := py j
    rw [eq x hx] at h₁
    rw [eq y hy] at h₂
    rw [eq z hz]
    exact iff_of_true h₁ h₂

lemma unary_count [DecidableEq ι] (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ)
    (hs : ∀ j, #(support s (a j)) ≤ 1) :
    #(solutions s a b) = 0 ∨ ∃ e ≤ #s, #(solutions s a b) = 2^e := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    have h := solutions_le (∅ : Finset ι) a b
    simp only [card_empty, pow_zero] at h
    by_cases he : #(solutions ∅ a b) = 0
    · exact .inl he
    · exact .inr ⟨0,Nat.zero_le _,by rw [pow_zero]; omega⟩
  | @insert i s hi ih =>
    have hu : ∀ j, #(support s (a j)) ≤ 1 := by
      intro j
      apply le_trans _ (hs j)
      apply card_le_card
      exact filter_subset_filter _ (subset_insert i s)
    have hp : ({i} : Finset ι).powerset = {∅,{i}} := by
      ext x
      simp only [mem_powerset,mem_insert,mem_singleton]
      by_cases hk : i ∈ x
      · exact ⟨fun ht => Or.inr (Subset.antisymm ht (singleton_subset_iff.mpr hk)),
          fun h => by rcases h with rfl|rfl <;> simp⟩
      · constructor
        · intro ht
          left
          apply eq_empty_of_forall_notMem
          intro j hj
          have : j = i := mem_singleton.mp (ht hj)
          exact hk (this ▸ hj)
        · intro h
          rcases h with rfl|rfl <;> simp
    let c := shift a b {i}
    have he : shift a b ∅ = b := by ext; simp [shift]
    rw [split_count (singleton_subset_iff.mpr (mem_insert_self i s)), hp,
      sum_pair (by simp), he, sdiff_singleton_eq_erase, erase_insert hi, card_insert_of_notMem hi]
    change #(solutions s a b) + #(solutions s a c) = 0 ∨
      ∃ e ≤ #s + 1, #(solutions s a b) + #(solutions s a c) = 2^e
    rcases ih b hu with h0|⟨m,hm,h₁⟩ <;> rcases ih c hu with hz|⟨n,hn,h₂⟩
    · exact Or.inl (by rw [hz,h0,zero_add])
    · exact Or.inr ⟨n,by omega,by rw [h0,zero_add,h₂]⟩
    · exact Or.inr ⟨m,by omega,by rw [hz,add_zero,h₁]⟩
    have hbc : ∀ j, b j = c j ∨ ∀ l ∈ s, a j l = 0 := by
      intro j
      by_cases hh : a j i = 0
      · left; simp [c,shift,hh]
      right
      intro l hl
      by_contra hh'
      have eq := card_le_one.mp (hs j) i (mem_support.mpr ⟨mem_insert_self _ _,hh⟩)
        l (mem_support.mpr ⟨mem_insert_of_mem hl,hh'⟩)
      exact hi (eq ▸ hl)
    have ht := same_solutions hbc
      (card_pos.mp (by rw [h₁]; positivity)) (card_pos.mp (by rw [h₂]; positivity))
    refine Or.inr ⟨m+1,by omega,?_⟩
    rw [← ht, h₁, pow_succ, mul_two]

/-- Possible values of one empty or nonempty fibre. -/
def powers (k : ℕ) : Finset ℕ :=
  insert 0 ((range (k+1)).image fun n => 2^n)

/-- Sums of exactly l choices, with padding by zero permitted. -/
def sums (k : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | l+1 => (powers k ×ˢ sums k l).image fun z => z.1+z.2

theorem card_sums (k l : ℕ) : #(sums k l) ≤ (k+2)^l := by
  induction l with
  | zero => simp [sums]
  | succ l ih =>
    have h : #(powers k) ≤ k+2 := by
      unfold powers
      apply le_trans (card_insert_le _ _)
      have ht := card_image_le (s := range (k+1)) (f := fun n => (2:ℕ)^n)
      rw [card_range] at ht
      omega
    rw [sums,pow_succ']
    apply le_trans card_image_le
    rw [card_product]
    exact Nat.mul_le_mul h ih

lemma sum_mem_sums {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ s, f x ∈ powers k) : ∑ x ∈ s, f x ∈ sums k #s := by
  induction s using Finset.induction_on with
  | empty => simp [sums]
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx,sums]
    exact mem_image.mpr ⟨(f x,∑ y ∈ s, f y), mem_product.mpr
      ⟨h x (mem_insert_self _ _), ih (fun y hy => h y (mem_insert_of_mem hy))⟩, rfl⟩


lemma sums_mono (k : ℕ) : Monotone (sums k) := by
  apply monotone_nat_of_le_succ
  intro l n hn
  rw [sums]
  exact mem_image.mpr ⟨(0,n),mem_product.mpr ⟨mem_insert_self _ _,hn⟩,zero_add _⟩

def length (M : ℕ) := 2^headLimit M

/-- A polynomial-sized list covers all high-density answer sizes. -/
theorem sparse_sums [DecidableEq ι] {M : ℕ} {s : Finset ι} (a : J → ι → ℝ) (b : J → ℝ)
    (hd : 2^#s ≤ M * #(solutions s a b)) :
    #(solutions s a b) ∈ sums #s (length M) := by
  obtain ⟨c,hc,hn,hu⟩ := bounded_head a s b hd
  rw [split_count hc]
  apply sums_mono #s (show #c.powerset ≤ length M by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) hn)
  apply sum_mem_sums
  intro x _
  rcases unary_count (s \ c) a (shift a b x) hu with h|⟨e,he,het⟩
  · rw [h]
    exact mem_insert_self _ _
  rw [het]
  have hle := he.trans (card_le_card (show s \ c ⊆ s from sdiff_subset))
  exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_range.mpr (by omega),rfl⟩)

end CubeSections
