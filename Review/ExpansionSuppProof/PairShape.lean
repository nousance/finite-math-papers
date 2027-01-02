module

public import Review.ExpansionSuppProof.PairSpace
public import Review.ExpansionSuppProof.StrictLift

@[expose] public section

/-! # Equal pair sums form reduced listed spaces, each found once -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Function Core Correction
open scoped Classical

variable {m l : ℕ} {f g : Fin m → Fin m} {b c : Fin m → Bool}

theorem count_pairSpace (hf : Matching f) (hm : m = 2 * l) (hl : 0 < l) :
    finrank ℝ (pairSpace f b) = l + 1 ∧ (accepted (pairSpace f b)).card = 2 ^ l + 2 := by
  obtain ⟨l', hm', e, he⟩ := matching_list hf
  obtain rfl : l' = l := by omega
  exact ⟨finrank_pairSpace e he hl, accepted_pairSpace e he hl⟩

theorem strict_pairSpace (hf : Matching f) (hm : m = 2 * l) (hl : 0 < l) :
    pairSpace f b ∈ strict m (l - 1) := by
  obtain ⟨h1, h2⟩ := count_pairSpace (b := b) hf hm hl
  have hc : 2 ^ finrank ℝ (pairSpace f b) < 2 * (accepted (pairSpace f b)).card := by
    rw [h1, h2, pow_succ]
    omega
  exact strict_iff_count.mpr ⟨span_eq_of_strict hc, by omega, hc⟩

/-- A word with all pair sums equal to one, twisted on the pair of i. -/
theorem half_word (hf : Matching f) (i : Fin m) : ∃ x ∈ pairSpace f b, x i ≠ 0 ∧ x (f i) = 0 := by
  let x : Fin m → ℝ := fun q => if q = i then sign (b i) else if q = f i then 0 else sign (b q) / 2
  have hs (q : Fin m) : sign (b q) * sign (b q) = 1 := Core.sign_mul_self (b q)
  have h (q : Fin m) : sign (b q) * x q + sign (b (f q)) * x (f q) = 1 := by
    by_cases h1 : q = i
    · subst h1
      simp only [x, ite_true, (hf q).2, ite_false, mul_zero, add_zero, hs]
    by_cases h2 : q = f i
    · subst h2
      simp only [x, (hf i).1, (hf i).2, ite_true, ite_false, mul_zero, zero_add, hs]
    have h3 : f q ≠ i := fun h => h2 (by rw [← h, (hf q).1])
    have h4 : f q ≠ f i := fun h => h1 (by rw [← (hf q).1, h, (hf i).1])
    simp only [x, h1, h2, h3, h4, ite_false]
    linear_combination (hs q + hs (f q)) / 2
  refine ⟨x, mem_pairSpace.mpr fun p q => by rw [h, h], ?_, ?_⟩
  · simp only [x, ite_true]
    exact sign_ne_zero _
  · simp only [x, (hf i).2, ite_true, ite_false]

/-- A signed difference on one pair. -/
theorem pair_word (hf : Matching f) (i : Fin m) :
    (Pi.single i (sign (b i)) - Pi.single (f i) (sign (b (f i))) : Fin m → ℝ) ∈ pairSpace f b := by
  have hs (q : Fin m) : sign (b q) * sign (b q) = 1 := Core.sign_mul_self (b q)
  have h (q : Fin m) : sign (b q) * (Pi.single i (sign (b i)) -
      Pi.single (f i) (sign (b (f i))) : Fin m → ℝ) q +
      sign (b (f q)) * (Pi.single i (sign (b i)) -
        Pi.single (f i) (sign (b (f i))) : Fin m → ℝ) (f q) = 0 := by
    by_cases h1 : q = i
    · subst h1
      simp [(hf q).2, (hf q).2.symm, hs]
    by_cases h2 : q = f i
    · subst h2
      simp [(hf i).1, (hf i).2, (hf i).2.symm, hs]
    have h3 : f q ≠ i := fun h => h2 (by rw [← h, (hf q).1])
    have h4 : f q ≠ f i := fun h => h1 (by rw [← (hf q).1, h, (hf i).1])
    simp [h1, h2, h3, h4]
  exact mem_pairSpace.mpr fun p q => by rw [h, h]

theorem third (hm : 2 * 2 ≤ m) (i : Fin m) : ∃ j, j ≠ i ∧ j ≠ f i := by
  by_contra! h
  have hs : (univ : Finset (Fin m)) ⊆ {i, f i} := fun j _ => by
    by_cases hj : j = i
    · simp [hj]
    · simp [h j hj]
  have := (card_le_card hs).trans card_le_two
  simp at this
  omega

theorem reduced_pairSpace (hf : Matching f) (hm : 4 ≤ m) : Reduced (pairSpace f b) := by
  have key (i j : Fin m) (hij : i ≠ j) : ∃ x ∈ pairSpace f b, x i ≠ 0 ∧ x j = 0 := by
    by_cases hj : j = f i
    · obtain ⟨x, hx, h1, h2⟩ := half_word (b := b) hf i
      exact ⟨x, hx, h1, hj ▸ h2⟩
    · refine ⟨_, pair_word hf i, ?_, ?_⟩
      · simp [(hf i).2.symm, sign_ne_zero]
      · simp [hij.symm, hj]
  constructor
  · intro i
    rw [mem_active]
    intro h
    obtain ⟨j, h1, h2⟩ := third (f := f) (by omega) i
    have h3 : f j ≠ i := fun h => h2 (by rw [← h, (hf j).1])
    have := mem_pairSpace.mp h i j
    simp [(hf i).2, h1, h3, sign_ne_zero] at this
  · rintro i j ⟨o, ho⟩
    by_contra hij
    obtain ⟨x, hx, h1, h2⟩ := key i j hij
    exact h1 (by rw [ho x hx, h2, mul_zero])

theorem signs_mem_pairSpace : signs b ∈ pairSpace f b := by
  have hs (q : Fin m) : sign (b q) * sign (b q) = 1 := Core.sign_mul_self (b q)
  exact mem_pairSpace.mpr fun i j => by simp only [signs, comp_apply, hs]

/-- For three or more pairs, the matching can be read from the space. -/
theorem matching_unique (hf : Matching f) (hg : Matching g) (hm : 6 ≤ m)
    (h : pairSpace f b = pairSpace g c) : f = g := by
  funext i
  by_contra hne
  have hv := pair_word (b := b) hf i
  rw [h] at hv
  obtain ⟨q, hq⟩ : ∃ q, q ∉ ({i, g i, f i, g (f i)} : Finset (Fin m)) := by
    by_contra! h'
    have := (card_le_card (fun q _ => h' q : univ ⊆ _)).trans card_le_four
    simp at this
    omega
  simp only [mem_insert, mem_singleton, not_or] at hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have h5 : g q ≠ i := fun h => h2 (by rw [← h, (hg q).1])
  have h6 : g q ≠ f i := fun h => h4 (by rw [← h, (hg q).1])
  have := mem_pairSpace.mp hv i q
  simp [(hf i).2.symm, (hg i).2, h1, h3, h5, h6, Ne.symm hne,
    sign_ne_zero] at this

theorem orientation_unique (hf : Matching f) (hm : 4 ≤ m) (h : pairSpace f b = pairSpace f c)
    (i j : Fin m) : sign (b i) * sign (c i) = sign (b j) * sign (c j) := by
  have h1 := mem_pairSpace.mp (h ▸ signs_mem_pairSpace (f := f) (b := c) : signs c ∈ pairSpace f b)
  have h2 (q : Fin m) : sign (b q) * sign (c q) = sign (b (f q)) * sign (c (f q)) := by
    have hv := pair_word (b := b) hf q
    rw [h] at hv
    obtain ⟨p, h3, h4⟩ := third (f := f) (by omega) q
    have h5 : f p ≠ q := fun h => h4 (by rw [← h, (hf p).1])
    have h6 : f p ≠ f q := fun h => h3 (by rw [← (hf p).1, h, (hf q).1])
    have := mem_pairSpace.mp hv q p
    simp [(hf q).2, (hf q).2.symm, h3, h4, h5, h6] at this
    linear_combination this
  have h3 := h1 i j
  simp only [signs, comp_apply, ← h2] at h3
  linarith

/-- The matchings of an even set, counted as fixed-point-free involutions. -/
theorem card_matching (l : ℕ) :
    (univ.filter fun f : Fin (2 * l) → Fin (2 * l) => Matching f).card =
      (2 * l).factorial / (2 ^ l * l.factorial) := by
  have h := Equiv.Perm.card_of_cycleType (Fin (2 * l)) (Multiset.replicate l 2)
  have hs : (Multiset.replicate l 2).sum = 2 * l := by simp [mul_comm]
  have hp : ∏ n ∈ (Multiset.replicate l 2).toFinset,
      ((Multiset.replicate l 2).count n).factorial = l.factorial := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · rw [Multiset.toFinset_replicate, ite_eq_right hl.ne', prod_singleton,
        Multiset.count_replicate_self]
  rw [ite_eq_left ⟨by rw [hs, Fintype.card_fin], fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩,
    hs, hp, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero, one_mul,
    Multiset.prod_replicate] at h
  rw [← h]
  symm
  apply card_bij (fun (σ : Equiv.Perm (Fin (2 * l))) _ => (σ : Fin (2 * l) → Fin (2 * l)))
  · intro σ hσ
    have hc := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    have h2 : σ ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr fun a ha => by
      rw [hc] at ha
      exact Multiset.eq_of_mem_replicate ha
    refine ⟨by simpa [pow_two] using congrArg (fun τ : Equiv.Perm (Fin (2 * l)) => τ i) h2, ?_⟩
    have h3 := Equiv.Perm.sum_cycleType σ
    rw [hc, hs] at h3
    have h4 : σ.supportFinset = univ := eq_univ_of_card _ (by rw [← h3, Fintype.card_fin])
    have h5 : i ∈ σ.supportFinset := h4 ▸ mem_univ i
    simpa using h5
  · intro σ _ τ _ hst
    exact Equiv.ext (congrFun hst)
  · intro f hf
    have hm := (mem_filter.mp hf).2
    let σ : Equiv.Perm (Fin (2 * l)) := ⟨f, f, fun i => (hm i).1, fun i => (hm i).1⟩
    refine ⟨σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have h2 : σ ^ 2 = 1 := Equiv.ext fun i => by
      simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      exact (hm i).1
    have h3 := Equiv.Perm.cycleType_of_pow_prime_eq_one h2
    have h4 := Equiv.Perm.sum_cycleType σ
    have h5 : σ.supportFinset = univ := eq_univ_of_forall fun i => by
      have h6 : σ i ≠ i := (hm i).2
      simpa using h6
    rw [h5, card_univ, Fintype.card_fin, h3, Multiset.sum_replicate, smul_eq_mul] at h4
    rw [h3]
    congr 1
    omega

/-- Number of different spaces of equal signed sums on l pairs. -/
theorem card_pairSpaces (hl : 3 ≤ l) :
    (((univ.filter fun f : Fin (2 * l) → Fin (2 * l) => Matching f) ×ˢ
      (univ : Finset (Fin (2 * l) → Bool))).image (fun p => pairSpace p.1 p.2)).card =
      (2 * l).factorial / (2 ^ l * l.factorial) * 2 ^ (2 * l - 1) := by
  let o : Fin (2 * l) := ⟨0, by omega⟩
  let B := univ.filter fun b : Fin (2 * l) → Bool => b o = true
  have hB : B.card = 2 ^ (2 * l - 1) := by
    have h1 : B = Fintype.piFinset fun i => if i = o then {true} else univ := by
      ext b
      simp only [B, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i
        split
        · rename_i hi
          simp [hi, h]
        · exact mem_univ _
      · intro h
        simpa using h o
    rw [h1, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ o), ite_eq_left rfl,
      card_singleton, one_mul, prod_congr rfl (g := fun _ => 2), prod_const,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    intro i hi
    rw [ite_eq_right (ne_of_mem_erase hi)]
    rfl
  have himage : ((univ.filter fun f : Fin (2 * l) → Fin (2 * l) => Matching f) ×ˢ
      (univ : Finset (Fin (2 * l) → Bool))).image (fun p => pairSpace p.1 p.2) =
      ((univ.filter fun f : Fin (2 * l) → Fin (2 * l) => Matching f) ×ˢ B).image
        (fun p => pairSpace p.1 p.2) := by
    apply Subset.antisymm
    · intro V hV
      obtain ⟨⟨f, b⟩, hp, rfl⟩ := mem_image.mp hV
      have hf := (mem_product.mp hp).1
      refine mem_image.mpr ⟨(f, fun i => b o == b i), mem_product.mpr
        ⟨hf, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩, ?_⟩
      ext x
      simp only [mem_pairSpace, ← sign_match, mul_assoc, ← mul_add]
      exact forall_congr' fun i => forall_congr' fun j =>
        mul_right_inj' (sign_ne_zero _)
    · exact image_mono _ (product_subset_product_right (subset_univ _))
  rw [himage, card_image_of_injOn, card_product, card_matching, hB]
  rintro ⟨f, b⟩ hp ⟨g, c⟩ hq h
  obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
  obtain ⟨h3, h4⟩ := mem_product.mp (mem_coe.mp hq)
  have hf := (mem_filter.mp h1).2
  obtain rfl : f = g := matching_unique hf (mem_filter.mp h3).2 (by omega) h
  refine Prod.ext rfl (funext fun i => ?_)
  have h5 : sign (b i) * sign (c i) = sign (b o) * sign (c o) :=
    orientation_unique hf (by omega) h i o
  have h6 : b o = true := (mem_filter.mp h2).2
  have h7 : c o = true := (mem_filter.mp h4).2
  rw [h6, h7, sign_match, sign_match] at h5
  have := FiniteMath.Review.ExpansionGeometry.sign_injective h5
  change b i = c i
  revert this
  cases b i <;> cases c i <;> decide

end FiniteMath.Boundary.Expansion.Supp
end
