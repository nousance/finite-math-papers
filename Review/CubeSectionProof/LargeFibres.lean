module

public import Review.CubeSectionProof.UnarySignals

@[expose] public section
/-!
# Large fibres and their exceptional bits

Use all nonempty fibres with at most r forced bits as the good set Z.
Setting aside all their forced bits costs at most r·2^h positions,
where h is the number of exposed coordinates.
-/
noncomputable section
namespace CubeSections.Unary
open Finset
open scoped Classical

variable {ι J : Type*} [DecidableEq ι] {s X : Finset ι} {a : J → ι → ℝ} {b : J → ℝ}
  {d r : ℕ}

def large (X s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) (r : ℕ) :=
  (feasible X s a b).filter fun x => #(forced s a (shift a b x)) ≤ r

lemma large_sub : large X s a b r ⊆ X.powerset :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma exceptions_sub {Z : Finset (Finset ι)} : exceptions Z s a b ⊆ s := by
  intro i hi
  obtain ⟨x,_,h⟩ := mem_biUnion.mp hi
  exact forced_sub _ _ _ h

lemma exceptions_bound : #(exceptions (large X s a b r) s a b) ≤ 2^#X * r := by
  have hn : #(large X s a b r) ≤ 2^#X := by rw [← card_powerset]; exact card_le_card large_sub
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ hn)
  exact sum_le_card_nsmul _ _ r (fun _ h => (mem_filter.mp h).2)

lemma small (hu : Single s a) {x : Finset ι} (hx : x ∈ X.powerset)
    (hn : x ∉ large X s a b r) : 2^r * #(solutions s a (shift a b x)) ≤ 2^#s := by
  by_cases h : (solutions s a (shift a b x)).Nonempty
  · have hl : r < #(forced s a (shift a b x)) :=
      lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h⟩,he⟩))
    rw [size hu h,← pow_add]
    have := count_free s a (shift a b x)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
  exact Nat.zero_le _

/-- A natural-number form of the density condition, with no divisions. -/
def Dense (d r k n : ℕ) := 2^k * (2^r+2^(d+1)) < 2^(d+1)*(2^r*n)

theorem many_large (hu : Single s a)
    (hd : Dense d r (#X + #s) (∑ x ∈ X.powerset, #(solutions s a (shift a b x)))) :
    2^#X < #(large X s a b r)*2^(d+1) := by
  let Z := large X s a b r
  let f := fun x => #(solutions s a (shift a b x))
  have le (x) (hx : x ∈ X.powerset) :
      2^r * f x ≤ 2^#s + (if x ∈ Z then 2^r*2^#s else 0) := by
    by_cases h : x ∈ Z
    · rw [ite_eq_left h]
      exact (Nat.mul_le_mul_left _ (solutions_le ..)).trans (Nat.le_add_left _ _)
    rw [ite_eq_right h,add_zero]
    exact small hu hx h
  have hsub : X.powerset.filter (· ∈ Z) = Z := by
    ext x
    exact mem_filter.trans ⟨And.right,fun hx => ⟨large_sub hx,hx⟩⟩
  have hb := sum_le_sum le
  rw [← mul_sum,sum_add_distrib,← sum_filter,hsub,sum_const,sum_const,card_powerset,
    smul_eq_mul,smul_eq_mul] at hb
  by_contra! hc
  change #Z*2^(d+1) ≤ 2^#X at hc
  apply hd.not_ge
  rw [pow_add]
  apply (Nat.mul_le_mul_left (2^(d+1)) hb).trans
  calc
    _ = (2^#X * 2^#s)*2^(d+1) + (#Z*2^(d+1))*(2^#s*2^r) := by ring
    _ ≤ (2^#X * 2^#s)*2^(d+1) + 2^#X*(2^#s*2^r) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
    _ = _ := by ring

theorem free_class {Z : Finset (Finset ι)} (hne : Z.Nonempty) (hs : Z ⊆ feasible X s a b) :
    0 ∈ (feasible X s a b).image (loss s (exceptions Z s a b) a b) := by
  obtain ⟨x,hx⟩ := hne
  refine mem_image.mpr ⟨x,hs hx,?_⟩
  have sub : forced s a (shift a b x) ⊆ exceptions Z s a b :=
    fun _ h => mem_biUnion.mpr ⟨_,hx,h⟩
  rw [loss,sdiff_eq_empty_iff_subset.mpr sub,card_empty]

end CubeSections.Unary
