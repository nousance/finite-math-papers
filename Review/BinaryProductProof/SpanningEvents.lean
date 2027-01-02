module

public import Review.BinaryProductProof.SpanningInversion
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section

/-! # Counts of sign matrices by conditions on the observed types -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

variable {r m n a b : ℕ}

/-- Sign matrices of rank `r` with `a, b` observed types. -/
theorem border_rank (hr : 1 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    {X : Fin m → Fin n → ℝ | (∀ x y, IsSign (X x y)) ∧ types X = a ∧ types (turned X) = b ∧
      Module.finrank ℝ (columns X) = r}.ncard =
      2^(m+n-1) * basics (r-1) (a-1) (b-1) * Nat.stirlingSecond m a * Nat.stirlingSecond n b := by
  let N := 2^(m-1) + 2^(a-1)
  rw [ncard_fibres (signs_finite m n) (fun X h => h.1) (fun X => #(available (columns X))) (range (N+1))
    fun X _ => mem_range.mpr (Nat.lt_succ_of_le ((available_le hm (columns X)).trans (Nat.le_add_right _ _)))]
  have each : ∀ q, {X : Fin m → Fin n → ℝ | ((∀ x y, IsSign (X x y)) ∧ types X = a ∧
      types (turned X) = b ∧ Module.finrank ℝ (columns X) = r) ∧ #(available (columns X)) = q}.ncard =
      2^(m+n-1) * J (r-1) a b q * Nat.stirlingSecond m a * Nat.stirlingSecond n b := by
    intro q
    rw [← border hr hm hn ha hb]
    congr 1
    ext X
    have c := cap_available hm X
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, by rw [c, h5]⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, by omega⟩
  rw [sum_congr rfl fun q _ => each q, basics_eq (r-1) (b-1) (N := N) (Nat.le_add_left _ _),
    Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, ← sum_mul, ← sum_mul, ← mul_sum]

/-- Matrices with more than `r` types on each side and a condition on the smaller number. -/
def observedKinds (r m n : ℕ) (p : ℕ → Prop) : Set (Fin m → Fin n → ℝ) :=
  {X | (∀ x y, IsSign (X x y)) ∧ Module.finrank ℝ (columns X) = r ∧ r < types X ∧ r < types (turned X) ∧
    p (min (types X) (types (turned X)))}

theorem observed_eq (hr : 1 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n) (p : ℕ → Prop) {K : ℕ}
    (hK : ∀ i j, K ≤ i+1 ∨ K ≤ j+1 → basics (r-1) i j = 0) :
    (observedKinds r m n p).ncard = 2^(m+n-1) * ∑ a ∈ range K, ∑ b ∈ range K,
      (if r < a ∧ r < b ∧ p (min a b) then basics (r-1) (a-1) (b-1) else 0) *
        Nat.stirlingSecond m a * Nat.stirlingSecond n b := by
  have one := ncard_fibres (p := fun X : Fin m → Fin n → ℝ => X ∈ observedKinds r m n p)
    (signs_finite m n) (fun X h => h.1) (fun X => types X) (range (m+1))
    fun X _ => mem_range.mpr (Nat.lt_succ_of_le (types_le X))
  have two : ∀ a, {X : Fin m → Fin n → ℝ | X ∈ observedKinds r m n p ∧ types X = a}.ncard =
      ∑ b ∈ range (n+1), 2^(m+n-1) * ((if r < a ∧ r < b ∧ p (min a b) then
        basics (r-1) (a-1) (b-1) else 0) * Nat.stirlingSecond m a * Nat.stirlingSecond n b) := by
    intro a
    rw [ncard_fibres (p := fun X : Fin m → Fin n → ℝ => X ∈ observedKinds r m n p ∧ types X = a)
      (signs_finite m n) (fun X h => h.1.1) (fun X => types (turned X)) (range (n+1))
      fun X _ => mem_range.mpr (Nat.lt_succ_of_le (types_le (turned X)))]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : r < a ∧ r < b ∧ p (min a b)
    · rw [ite_eq_left h, ← mul_assoc, ← mul_assoc, ← border_rank hr hm hn (by omega) (by omega)]
      congr 1
      ext X
      constructor
      · rintro ⟨⟨⟨h1, h2, -⟩, h3⟩, h4⟩; exact ⟨h1, h3, h4, h2⟩
      · rintro ⟨h1, h3, h4, h2⟩
        exact ⟨⟨⟨h1, h2, by rw [h3]; exact h.1, by rw [h4]; exact h.2.1, by rw [h3, h4]; exact h.2.2⟩, h3⟩, h4⟩
    · have none : {X : Fin m → Fin n → ℝ | (X ∈ observedKinds r m n p ∧ types X = a) ∧
          types (turned X) = b} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro X ⟨⟨⟨-, -, h1, h2, h3⟩, h4⟩, h5⟩
        rw [h4] at h1 h3
        rw [h5] at h2 h3
        exact h ⟨h1, h2, h3⟩
      rw [ite_eq_right h, zero_mul, zero_mul, mul_zero, none, Set.ncard_empty]
  change {X | X ∈ observedKinds r m n p}.ncard = _
  rw [one, sum_congr rfl fun a _ => two a]
  simp only [← mul_sum]
  congr 1
  let f : ℕ → ℕ → ℕ := fun a b => (if r < a ∧ r < b ∧ p (min a b) then basics (r-1) (a-1) (b-1) else 0) *
    Nat.stirlingSecond m a * Nat.stirlingSecond n b
  have zero : ∀ a b, m < a ∨ n < b ∨ K ≤ a ∨ K ≤ b → f a b = 0 := by
    intro a b h
    simp only [f]
    rcases h with h | h | h
    · rw [Nat.stirlingSecond_eq_zero_of_lt h, mul_zero, zero_mul]
    · rw [Nat.stirlingSecond_eq_zero_of_lt h, mul_zero]
    · split
      · rw [hK _ _ (by omega), zero_mul, zero_mul]
      · rw [zero_mul, zero_mul]
  have grow : ∀ s t N : ℕ, s ≤ N → t ≤ N → (∀ a b, s ≤ a ∨ t ≤ b → f a b = 0) →
      ∑ a ∈ range s, ∑ b ∈ range t, f a b = ∑ a ∈ range N, ∑ b ∈ range N, f a b := by
    intro s t N hs ht z
    rw [sum_subset (range_subset_range.mpr hs) fun a _ ha => sum_eq_zero fun b _ =>
      z a b (Or.inl (by simpa using ha))]
    refine sum_congr rfl fun a _ => ?_
    exact sum_subset (range_subset_range.mpr ht) fun b _ hb => z a b (Or.inr (by simpa using hb))
  let N := m + n + 1 + K
  exact (grow (m+1) (n+1) N (by simp only [N]; omega) (by simp only [N]; omega)
    fun a b h => zero a b (by omega)).trans
      (grow K K N (by simp only [N]; omega) (by simp only [N]; omega) fun a b h => zero a b (by omega)).symm

/-- The surjection numbers as differences of powers. -/
theorem onto_diff (m a : ℕ) : (onto m a : ℤ) = (fwdDiff (1 : ℕ))^[a] (fun x => (x : ℤ)^m) 0 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have h1 := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun x => (x : ℤ)^m) a 0
    have h2 : ((a^m : ℕ) : ℤ) = _ := congrArg Nat.cast (pow_eq_sum_onto m a)
    push_cast at h2
    simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h1
    rw [h2, sum_range_succ, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
      sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)]] at h1
    exact add_left_cancel h1

end SignProjection.Spanning
