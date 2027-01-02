module

public import Review.BinaryProductProof.SpanningBorder

@[expose] public section

/-! # The formula for a large row side at every rank -/

noncomputable section
namespace SignProjection.Spanning

open Finset Polynomial
open scoped Classical Nat Polynomial.Bivariate

variable {r a : ℕ}

/-! ## Finiteness -/

theorem tests_univ (P : Finset (Space r)) :
    tests P = testsOf fun k : Fin #P => (P.equivFin.symm k).val := by
  ext f
  refine and_congr Iff.rfl ⟨fun h k => h _ (P.equivFin.symm k).property, fun h x hx => ?_⟩
  simpa using h (P.equivFin ⟨x, hx⟩)

theorem full_univ {P : Finset (Space r)} (h : Spans P) :
    Full fun k : Fin #P => (P.equivFin.symm k).val := by
  have e : Set.range (fun k : Fin #P => (P.equivFin.symm k).val) = (P : Set (Space r)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact (P.equivFin.symm k).property
    · intro hx; exact ⟨P.equivFin ⟨x, hx⟩, by simp⟩
  unfold Full
  rw [e]
  exact h

theorem tests_finite {P : Finset (Space r)} (h : Spans P) : (tests P).Finite := by
  rw [tests_univ]; exact testsOf_finite (full_univ h)

theorem mem_axes {f : Space r} : f ∈ axes r ↔ ∃ i, Pi.single i 1 = f := by simp [axes]

theorem axes_card (r : ℕ) : #(axes r) = r := by
  rw [axes, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j e
  by_contra ne
  have h : (Pi.single i 1 : Space r) i = (Pi.single j 1 : Space r) i := congrFun e i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne ne] at h
  norm_num at h

theorem axes_spans (r : ℕ) : Spans (axes r) := by
  have h : Full (fun k => Pi.single k 1 : Fin r → Space r) :=
    coordinates_full (LinearEquiv.refl _ _) fun w k => by rw [single_one_dotProduct]; rfl
  unfold Spans axes
  rw [coe_image, coe_univ, Set.image_univ]
  exact h

theorem axes_tests {P : Finset (Space r)} (sub : P ⊆ half r) : (axes r : Set (Space r)) ⊆ tests P := by
  intro f hf
  obtain ⟨i, rfl⟩ := mem_axes.mp (mem_coe.mp hf)
  refine ⟨⟨i, by simp, fun j hj => Pi.single_eq_of_ne hj.ne _⟩, fun x hx => ?_⟩
  rw [single_one_dotProduct]
  exact (mem_half.mp (sub hx)).1 i

theorem number_pos_of_axes {T : Finset (Space r)} (h : axes r ⊆ T) :
    0 < number r (T : Set (Space r)) := by
  rw [number_finset, card_pos]
  exact ⟨axes r, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h, axes_card r⟩, axes_spans r⟩⟩

theorem tests_finite_pos {P : Finset (Space r)} (sub : P ⊆ half r) (h : Spans P) :
    (tests P).Finite ∧ 0 < number r (tests P) := by
  refine ⟨tests_finite h, ?_⟩
  have fin := tests_finite h
  rw [← fin.coe_toFinset]
  refine number_pos_of_axes fun f hf => fin.mem_toFinset.mpr (axes_tests sub (mem_coe.mpr hf))

/-- The compatible forms other than the coordinates. -/
def extra (P : Finset (Space r)) : Finset (Space r) :=
  if h : (tests P).Finite then h.toFinset \ axes r else ∅

theorem mem_extra {P : Finset (Space r)} (h : Spans P) {f : Space r} :
    f ∈ extra P ↔ (Normal f ∧ f ∉ axes r) ∧ ∀ x ∈ P, IsSign (f ⬝ᵥ x) := by
  rw [extra, dite_eq_left (tests_finite h), mem_sdiff, Set.Finite.mem_toFinset, tests]
  change ((Normal f ∧ _) ∧ _) ↔ _
  tauto

theorem tests_eq {P : Finset (Space r)} (sub : P ⊆ half r) (h : Spans P) :
    tests P = (axes r ∪ extra P : Set (Space r)) := by
  ext f
  by_cases hf : f ∈ axes r
  · simp only [Set.mem_union, mem_coe, hf, true_or, iff_true]
    exact axes_tests sub (mem_coe.mpr hf)
  · simp only [Set.mem_union, mem_coe, hf, false_or, mem_extra h, not_false_eq_true, and_true]
    rfl

theorem extra_disjoint (P : Finset (Space r)) : Disjoint (axes r) (extra P) := by
  rw [extra]
  split
  · exact disjoint_sdiff
  · exact disjoint_empty_right _

theorem tests_ncard {P : Finset (Space r)} (sub : P ⊆ half r) (h : Spans P) :
    (tests P).ncard = r + #(extra P) := by
  rw [tests_eq sub h, ← coe_union, Set.ncard_coe_finset, card_union_of_disjoint (extra_disjoint P),
    axes_card]

theorem families_iff {F : Finset (Space r)} : F ∈ families r ↔
    (∀ f ∈ F, Normal f ∧ f ∉ axes r) ∧ Spans (domain F) := Iff.rfl

theorem families_finite (r : ℕ) : (families r).Finite := by
  refine Set.Finite.subset (finite_toSet ((half r).powerset.biUnion fun D => (extra D).powerset))
    fun F hF => ?_
  rw [mem_coe, mem_biUnion]
  refine ⟨domain F, mem_powerset.mpr (filter_subset _ _), mem_powerset.mpr fun f hf => ?_⟩
  exact (mem_extra hF.2).mpr ⟨hF.1 f hf, fun x hx => (mem_filter.mp hx).2 f hf⟩

theorem sets_finite (F : Set (Space r)) (normal : ∀ f ∈ F, Normal f)
    (h : Submodule.span ℝ {x | x ∈ half r ∧ ∀ f ∈ F, IsSign (f ⬝ᵥ x)} = ⊤) : F.Finite := by
  let D := (half r).filter fun x => ∀ f ∈ F, IsSign (f ⬝ᵥ x)
  have sp : Spans D := by
    unfold Spans
    rw [← h]
    congr 1
    ext x
    simp [D]
  exact (tests_finite sp).subset fun f hf => ⟨normal f hf, fun x hx => (mem_filter.mp hx).2 f hf⟩

/-! ## Inversion over subsets -/

theorem subset_inversion {α : Type*} {M : Type*} [CommRing M] (h : Finset α → M) (E : Finset α) :
    ∑ F ∈ E.powerset, ∑ T ∈ F.powerset, (-1)^(#F - #T) * h T = h E := by
  have swap : ∑ F ∈ E.powerset, ∑ T ∈ F.powerset, (-1)^(#F - #T) * h T =
      ∑ T ∈ E.powerset, ∑ F ∈ E.powerset with T ⊆ F, (-1)^(#F - #T) * h T := by
    refine sum_comm' fun F T => ?_
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
  rw [swap, sum_eq_single E]
  · rw [show E.powerset.filter (fun F => E ⊆ F) = {E} by
      ext F
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun h => h.1.antisymm h.2, fun h => h ▸ ⟨subset_rfl, subset_rfl⟩⟩]
    simp
  · intro T hT ne
    have sub := mem_powerset.mp hT
    rw [← sum_mul]
    have : ∑ F ∈ E.powerset with T ⊆ F, (-1 : M)^(#F - #T) = 0 := by
      have e : ∑ F ∈ E.powerset with T ⊆ F, (-1 : M)^(#F - #T) =
          ∑ G ∈ (E \ T).powerset, (-1 : M)^#G := by
        refine sum_nbij' (fun F => F \ T) (fun G => G ∪ T) ?_ ?_ ?_ ?_ ?_
        · intro F hF
          exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hF).1) subset_rfl)
        · intro G hG
          exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
            ((mem_powerset.mp hG).trans sdiff_subset) sub), subset_union_right⟩
        · intro F hF
          exact sdiff_union_of_subset (mem_filter.mp hF).2
        · intro G hG
          have d : Disjoint G T := disjoint_of_subset_left (mem_powerset.mp hG) sdiff_disjoint
          rw [union_sdiff_right, sdiff_eq_self_of_disjoint d]
        · intro F hF
          rw [card_sdiff_of_subset (mem_filter.mp hF).2]
      rw [e]
      have ne' : (E \ T).Nonempty := by
        rw [sdiff_nonempty]
        exact fun h => ne (sub.antisymm h)
      have := sum_powerset_neg_one_pow_card_of_nonempty ne'
      exact_mod_cast congrArg (Int.cast : ℤ → M) this
    rw [this, zero_mul]
  · exact fun h => (h (mem_powerset.mpr subset_rfl)).elim

/-- The normalized spanning polynomial. -/
def weight (T : Finset (Space r)) : ℚ[X][Y] := Y^#T * C (C ((spanning T).eval 0)⁻¹ * spanning T)

theorem sum_Delta (E : Finset (Space r)) : ∑ F ∈ E.powerset, Delta F = weight E :=
  subset_inversion weight E

theorem spanning_coeff (T : Finset (Space r)) {u : ℕ} (hu : u ≤ #T) :
    (spanning T).coeff u = number (r+u) (axes r ∪ T : Set (Space r)) := by
  rw [spanning, Polynomial.finsetSum_coeff, sum_eq_single_of_mem u (mem_range.mpr (by omega))]
  · rw [coeff_monomial, Finsupp.single_eq_same]
  · intro v _ ne
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right ne.symm]

theorem weight_coeff (T : Finset (Space r)) {t u : ℕ} (hu : u ≤ t) :
    ((weight T).coeff t).coeff u = if #T = t then
      (number (r+u) (axes r ∪ T : Set (Space r)) : ℚ) / number r (axes r ∪ T : Set (Space r)) else 0 := by
  rw [weight, coeff_mul_C, coeff_X_pow]
  by_cases h : #T = t
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, coeff_C_mul, spanning_coeff T hu, ← coeff_zero_eq_eval_zero,
      spanning_coeff T (Nat.zero_le _), Nat.add_zero, inv_mul_eq_div]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul, coeff_zero]

/-! ## The formula -/

theorem formula_sum {t u : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hu : u ≤ t)
    (𝓕 : Finset (Finset (Space r))) (sub : ∀ F ∈ 𝓕, F ∈ families r)
    (large : ∀ F ∈ families r, 15*2^(r-1) ≤ 32*#(domain F) → F ∈ 𝓕) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      ((∑ F ∈ 𝓕,
        (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) • Delta F).coeff t).coeff u := by
  have pos : 0 < 2^(r-1) := by positivity
  have count : ∀ F : Finset (Space r), (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) =
      #{P ∈ (domain F).powersetCard a | Spans P} := by
    intro F
    rw [← spanning_subsets hr ha F]
    push_cast
    ring
  have key : ∑ F ∈ 𝓕, (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) • Delta F =
      ∑ P ∈ (half r).powersetCard a with Spans P, weight (extra P) := by
    have e : ∀ F ∈ 𝓕, (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) • Delta F =
        ∑ P ∈ (domain F).powersetCard a with Spans P, Delta F := by
      intro F _
      rw [count, sum_const, Nat.cast_smul_eq_nsmul]
    rw [sum_congr rfl e, sum_congr rfl fun P (_ : P ∈ _) => (sum_Delta (extra P)).symm]
    refine sum_comm' fun F P => ?_
    simp only [mem_filter, mem_powersetCard, mem_powerset]
    constructor
    · rintro ⟨hF, ⟨inside, card⟩, sp⟩
      refine ⟨fun f hf => (mem_extra sp).mpr ⟨(sub F hF).1 f hf, fun x hx =>
        (mem_filter.mp (inside hx)).2 f hf⟩, ⟨fun x hx => (mem_filter.mp (inside hx)).1, card⟩, sp⟩
    · rintro ⟨hF, ⟨inside, card⟩, sp⟩
      have inD : P ⊆ domain F := fun x hx =>
        mem_filter.mpr ⟨inside hx, fun f hf => ((mem_extra sp).mp (hF hf)).2 x hx⟩
      refine ⟨large F ⟨fun f hf => ((mem_extra sp).mp (hF hf)).1, ?_⟩ ?_, ⟨inD, card⟩, sp⟩
      · have := Submodule.span_mono (R := ℝ) (coe_subset.mpr inD)
        rw [show Submodule.span ℝ (P : Set (Space r)) = ⊤ from sp, top_le_iff] at this
        exact this
      · have := card_le_card inD
        omega
  rw [key, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, bases (by omega) (by omega) (by omega)]
  have e : ∑ P ∈ (half r).powersetCard a with Spans P ∧ (tests P).ncard = r+t,
      (number (r+u) (tests P) : ℚ) / number r (tests P) =
      ∑ P ∈ (half r).powersetCard a with Spans P, ((weight (extra P)).coeff t).coeff u := by
    rw [← filter_filter, sum_filter]
    refine sum_congr rfl fun P hP => ?_
    obtain ⟨hP, sp⟩ := mem_filter.mp hP
    have inside := (mem_powersetCard.mp hP).1
    rw [weight_coeff _ hu, tests_ncard inside sp, tests_eq inside sp]
    simp only [Nat.add_left_cancel_iff]
  rw [e]
  have f1 : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have f2 : (a ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
  have f3 : ((r+u)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem formula {t u : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hu : u ≤ t) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      ((∑ᶠ F ∈ families r,
        (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) • Delta F).coeff t).coeff u := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (families_finite r)]
  exact formula_sum hr ha hu _ (fun F h => (families_finite r).mem_toFinset.mp h)
    fun F h _ => (families_finite r).mem_toFinset.mpr h

theorem formula_large {t u : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hu : u ≤ t) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      ((∑ᶠ F ∈ {F ∈ families r | 15*2^(r-1) ≤ 32*(domain F).card},
        (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) • Delta F).coeff t).coeff u := by
  have fin : {F ∈ families r | 15*2^(r-1) ≤ 32*(domain F).card}.Finite :=
    (families_finite r).subset fun _ h => h.1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  exact formula_sum hr ha hu _ (fun F h => (fin.mem_toFinset.mp h).1)
    fun F h l => fin.mem_toFinset.mpr ⟨h, l⟩

end SignProjection.Spanning
