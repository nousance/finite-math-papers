module

public import Review.BinaryProductProof.SpanningWhitney
public import Review.BinaryProductProof.SpanningMajority

@[expose] public section

/-! # The identities in the form of the statement file -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical Nat

variable {r m n a b d q : ℕ}

theorem basics_symmetric (d i j : ℕ) : basics d i j = basics d j i := by
  refine Set.ncard_congr (fun M _ => M.transpose) ?_ (fun _ _ _ _ e => Matrix.transpose_injective e) ?_
  · rintro M ⟨⟨h1, h2, h3, h4, h5⟩, h⟩
    exact ⟨⟨fun x y => h1 y x, h3, h2, h5, h4⟩, by rw [Matrix.rank_transpose, h]⟩
  · rintro M ⟨⟨h1, h2, h3, h4, h5⟩, h⟩
    exact ⟨M.transpose, ⟨⟨fun x y => h1 y x, h3, h2, h5, h4⟩, by rw [Matrix.rank_transpose, h]⟩, rfl⟩

theorem refinement_symmetric (d i j : ℕ) :
    basics d i j = basics d j i ∧ basics d i j = ∑ q ∈ Icc (j+1) (2^i), J d (i+1) (j+1) q ∧
      ∀ q, J d (i+1) (j+1) q ≠ 0 → j+1 ≤ q ∧ q ≤ 2^i :=
  ⟨basics_symmetric d i j, (refinement d i j).1, (refinement d i j).2⟩

/-- Pairs of opposite sign vectors in a subspace. -/
theorem pairs_available (hm : 1 ≤ m) (V : Submodule ℝ (Space m)) :
    {T : Set (Space m) | ∃ v, (∀ x, IsSign (v x)) ∧ v ∈ V ∧ T = {v, -v}}.ncard = #(available V) := by
  have hS := half_proj hm
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun v _ => {v, -v}) ?_ ?_ ?_
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hv)
    exact ⟨v, (mem_half.mp h1).1, h2, rfl⟩
  · intro v w hv hw e
    have hv := (mem_filter.mp (mem_coe.mp hv)).1
    have hw := (mem_filter.mp (mem_coe.mp hw)).1
    have h := (pick_iff hS (Or.inl hw)).mp e
    rwa [show pick (half m) v = v from ite_eq_left hv, show pick (half m) w = w from ite_eq_left hw] at h
  · rintro T ⟨v, sg, hv, rfl⟩
    have mem := (half_or hm).mpr sg
    refine ⟨pick (half m) v, mem_coe.mpr (mem_filter.mpr ⟨pick_mem mem, ?_⟩), ?_⟩
    · rcases pick_eq (S := half m) v with h | h <;> rw [h]
      · exact hv
      · exact Submodule.neg_mem _ hv
    · exact (pick_iff hS mem).mpr (ite_eq_left (pick_mem mem))

theorem border_capacity (hr : 1 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    {X : Matrix (Fin m) (Fin n) ℝ | (∀ x y, IsSign (X x y)) ∧ X.rank = r ∧
        {T : Set (Space m) | ∃ v, (∀ x, IsSign (v x)) ∧ v ∈ Submodule.span ℝ (Set.range X.col) ∧
          T = {v, -v}}.ncard = q ∧ types X = a ∧ types (turned X) = b}.ncard =
      2^(m+n-1) * J (r-1) a b q * Nat.stirlingSecond m a * Nat.stirlingSecond n b := by
  rw [← border hr hm hn ha hb]
  congr 1
  ext X
  have c := cap_available hm X
  have p := pairs_available hm (Submodule.span ℝ (Set.range X.col))
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h4, h5, h2, ?_⟩
    rw [c, ← h3, p]; rfl
  · rintro ⟨h1, h4, h5, h2, h3⟩
    refine ⟨h1, h2, ?_, h4, h5⟩
    rw [p]
    have : 2 * #(available (columns X)) = 2 * q := by rw [← c, h3]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

theorem inversion_range {k : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : b ≤ k) :
    ((∑ q ∈ Icc k (2^(a-1)), (q-b).choose (k-b) * J (r-1) a b q : ℕ) : ℚ) =
      (a ! * b ! : ℚ) / (2^(r-1) * r !) * ∑ P ∈ (half r).powersetCard k with Spans P,
        (number b (P : Set (Space r)) * number a (tests P) : ℚ) / number r (tests P) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← inversion hr ha hb e, Nat.add_sub_cancel_left]
  congr 1
  refine sum_subset (fun q hq => ?_) fun q _ hq => ?_
  · rw [mem_Icc] at hq; rw [mem_range]; omega
  · rename_i hq'
    rw [mem_range] at hq'
    rw [mem_Icc] at hq
    by_cases z : J (r-1) a b q = 0
    · rw [z, mul_zero]
    · have low := ((refinement (r-1) (a-1) (b-1)).2 q (by rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb])).1
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

theorem mobius_function (n : ℕ) : {V : Submodule ℝ (Fin n → ℝ) | Flat V}.Finite ∧
    ∃ μ, Mobius (n := n) μ ∧ ∀ ν, Mobius ν → ∀ V, Flat V → ν V = μ V := by
  obtain ⟨μ, h⟩ := exists_mobius n
  exact ⟨flat_finite n, μ, h, fun ν hν V hV => by rw [mobius_eq hν _ V rfl hV, mobius_eq h _ V rfl hV]⟩

theorem sum_from_one (f : ℕ → ℚ) (N : ℕ) : ∑ i ∈ range N, f (i+1) = ∑ a ∈ Icc 1 N, f a := by
  rw [← sum_image (f := f) (g := fun i => i+1) fun x _ y _ h => Nat.succ_injective h]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_image, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩; have := mem_range.mp hi; omega
  · rintro ⟨h1, h2⟩; exact ⟨x-1, mem_range.mpr (by omega), by omega⟩

theorem first_stratum {μ : Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : Mobius μ) (hq : 1 ≤ q) :
    ((∑ᶠ V ∈ flats n d q, |μ V| : ℤ) : ℚ) =
      ∑ a ∈ Icc 1 (n+1), ∑ b ∈ Icc 1 (2^n),
        Nat.stirlingSecond (n+1) a * ((-1)^(b+(d+1)) * (J d a b q : ℚ) / (b-1)!) := by
  rw [first_kind hμ hq, ← sum_from_one]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_from_one]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel, show j+1+(d+1) = j+d+2 by omega, pow_add _ (j+d) 2]
  norm_num

theorem second_stratum (hq : 1 ≤ q) : ((flats n d q).ncard : ℚ) =
    ∑ a ∈ Icc 1 (n+1), Nat.stirlingSecond (n+1) a * ((J d a q q : ℚ) / (q-1)!) := by
  rw [second_kind hq, ← sum_from_one]

/-- The flats of rank `d` by the number of hyperplanes. -/
def ranked (n d : ℕ) : Finset (Submodule ℝ (Fin n → ℝ)) := (flatSet n).filter fun V => finrank ℝ V = d

theorem ranked_coe (n d : ℕ) : {V : Submodule ℝ (Fin n → ℝ) | Flat V ∧ finrank ℝ V = d} = (ranked n d : Set _) := by
  ext V
  rw [mem_coe, ranked, mem_filter, mem_flatSet]
  rfl

theorem ranked_strata (n d : ℕ) {M : Type} [AddCommMonoid M] (f : Submodule ℝ (Fin n → ℝ) → M) :
    ∑ V ∈ ranked n d, f V = ∑ q ∈ Icc 1 (2^n), ∑ V ∈ flatsOf n d q, f V := by
  rw [← sum_fiberwise_of_maps_to (g := fun V => #(inside V) + 1) (t := Icc 1 (2^n))]
  · refine sum_congr rfl fun q _ => sum_congr ?_ fun _ _ => rfl
    rw [ranked, flatsOf, filter_filter]
  · intro V _
    have h1 := card_le_card (filter_subset (fun v => v ∈ V) (normalSet n))
    have h2 := normalSet_card n
    change #(inside V) ≤ _ at h1
    exact mem_Icc.mpr ⟨by omega, by omega⟩

theorem first_total (d : ℕ) {μ : Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : Mobius μ) :
    ((∑ᶠ V ∈ {V | Flat V ∧ finrank ℝ V = d}, |μ V| : ℤ) : ℚ) =
      ∑ a ∈ Icc 1 (n+1), ∑ b ∈ Icc 1 (2^n), ∑ q ∈ Icc 1 (2^n),
        Nat.stirlingSecond (n+1) a * ((-1)^(b+(d+1)) * (J d a b q : ℚ) / (b-1)!) := by
  rw [ranked_coe, finsum_mem_coe_finset, ranked_strata, Int.cast_sum]
  have each : ∀ q ∈ Icc 1 (2^n), ((∑ V ∈ flatsOf n d q, |μ V| : ℤ) : ℚ) =
      ∑ a ∈ Icc 1 (n+1), ∑ b ∈ Icc 1 (2^n),
        Nat.stirlingSecond (n+1) a * ((-1)^(b+(d+1)) * (J d a b q : ℚ) / (b-1)!) := fun q hq => by
    rw [← finsum_mem_coe_finset, ← flats_coe (mem_Icc.mp hq).1]
    exact first_stratum hμ (mem_Icc.mp hq).1
  rw [sum_congr rfl each, sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

theorem second_total (n d : ℕ) :
    ({V : Submodule ℝ (Fin n → ℝ) | Flat V ∧ finrank ℝ V = d}.ncard : ℚ) =
      ∑ a ∈ Icc 1 (n+1), ∑ q ∈ Icc 1 (2^n),
        Nat.stirlingSecond (n+1) a * ((J d a q q : ℚ) / (q-1)!) := by
  rw [ranked_coe, Set.ncard_coe_finset, card_eq_sum_ones, ranked_strata, Nat.cast_sum, sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [← second_stratum (mem_Icc.mp hq).1, flats_coe (mem_Icc.mp hq).1, Set.ncard_coe_finset,
    card_eq_sum_ones]

end SignProjection.Spanning
