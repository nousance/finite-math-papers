module

public import Review.ExpansionSuppProof.CoreTable

@[expose] public section

/-! # Every listed space, by its core and its copies -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Core Correction Place Lift
open scoped Classical

variable {m d k r s : ℕ} {V : Space m}

instance : Inhabited Row := ⟨Row.empty⟩

/-- Number of classes which the core uses. -/
def usedClasses (V : Space m) : ℕ := (active (forget (system (signing V rfl)) V)).card

theorem mem_layerAt_iff : V ∈ layerAt m d k s ↔
    V ∈ strict m d ∧ numClasses V = k ∧ usedClasses V = s := by
  rw [mem_layerAt]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩

/-- A listed space lies in one row of the table, and its mass is that of the row. -/
theorem listed_row (hV : V ∈ strict m d) : ∃ R : Row, R.rank ≤ d ∧
    numClasses V + d = m + R.rank ∧ usedClasses V = R.size ∧ 2 ^ d * fair V = R.mass := by
  obtain ⟨hd, -⟩ := strict_iff.mp hV
  have hk := dim_le_numClasses V
  have hm := numClasses_le V
  obtain ⟨r, hr⟩ : ∃ r, numClasses V + d = m + r := ⟨numClasses V + d - m, by omega⟩
  let U := forget (system (signing V rfl)) V
  have hU : U ∈ free (numClasses V) r := forget_free hr hV rfl
  have hcard : (active U).card = usedClasses V := rfl
  have hcore : shrink hcard U ∈ cores (usedClasses V) r :=
    (readFree ⟨U, mem_freeAt.mpr ⟨hU, hcard⟩⟩).property
  obtain ⟨R, h1, rfl, h3⟩ := core_row hcore
  refine ⟨R, by omega, hr, h1.symm, ?_⟩
  rw [← h3, fair_shrink hcard U le_rfl]
  have h4 := strict_iff.mp (mem_free.mp hU).1
  rw [fair_count hd, fair_count h4.1]
  have h5 := dim_forget (system (signing V rfl)) V (le_system V rfl)
  have h6 := card_forget (system (signing V rfl)) V (le_system V rfl)
  change finrank ℝ U = _ at h5
  change (accepted U).card = _ at h6
  rw [h5, h6]

theorem row_unique {R Q : Row} (h1 : numClasses V + d = m + R.rank)
    (h2 : usedClasses V = R.size) (h3 : numClasses V + d = m + Q.rank)
    (h4 : usedClasses V = Q.size) : R = Q :=
  Row.ext_rank_size (by omega) (h2.symm.trans h4)

/-- The one-side count of a row. -/
theorem card_row (R : Row) (hr : R.rank ≤ d) (hd : d ≤ m) :
    ((strict m d).filter fun V => numClasses V + d = m + R.rank ∧
      usedClasses V = R.size).card =
      Nat.stirlingSecond m (m - d + R.rank) * 2 ^ (d - R.rank) *
        (m - d + R.rank).choose R.size * R.number := by
  have he : (m - d + R.rank) + d = m + R.rank := by omega
  have h : (strict m d).filter (fun V => numClasses V + d = m + R.rank ∧
      usedClasses V = R.size) = layerAt m d (m - d + R.rank) R.size := by
    ext V
    rw [mem_filter, mem_layerAt_iff]
    exact and_congr_right fun _ => and_congr_left' (by omega)
  rw [h, card_layerAt he, card_cores, show m - (m - d + R.rank) = d - R.rank by omega]
  ring

/-- The rows which occur at deficiency d. -/
def rows (d : ℕ) : Finset Row :=
  ({.empty, .circuit 0, .circuit 1, .circuit 2, .apart, .meeting} ∪
    (range d).image Row.pairs).filter fun R => R.rank ≤ d

theorem mem_rows {R : Row} : R ∈ rows d ↔ R.rank ≤ d := by
  rw [rows, mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  cases R with
  | circuit i => fin_cases i <;> simp
  | pairs t =>
    refine mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ?_))
    change t + 2 ≤ d at h
    omega
  | _ => simp

/-- A sum over listed spaces is a sum over rows. -/
theorem sum_rows (hd : d ≤ m) (g : ℝ → ℝ) : ∑ V ∈ strict m d, g (fair V) =
    ∑ R ∈ rows d, (Nat.stirlingSecond m (m - d + R.rank) * 2 ^ (d - R.rank) *
      (m - d + R.rank).choose R.size * R.number : ℕ) * g (R.mass / 2 ^ d) := by
  have hrow (V) (hV : V ∈ strict m d) := listed_row hV
  choose! ρ h1 h2 h3 h4 using hrow
  rw [← sum_fiberwise_of_maps_to (t := rows d) (g := ρ) fun V hV => mem_rows.mpr (h1 V hV)]
  refine sum_congr rfl fun R hR => ?_
  rw [← card_row R (mem_rows.mp hR) hd]
  have he : (strict m d).filter (fun V => ρ V = R) = (strict m d).filter
      fun V => numClasses V + d = m + R.rank ∧ usedClasses V = R.size := by
    refine filter_congr fun V hV => ⟨?_, fun h => ?_⟩
    · rintro rfl
      exact ⟨h2 V hV, h3 V hV⟩
    · exact row_unique (h2 V hV) (h3 V hV) h.1 h.2
  rw [← he, sum_congr rfl (g := fun _ => g (R.mass / 2 ^ d)), sum_const, nsmul_eq_mul]
  intro V hV
  obtain ⟨hV', rfl⟩ := mem_filter.mp hV
  rw [← h4 V hV', mul_div_cancel_left₀ _ (by positivity)]

theorem strict_active_split (hV : V ∈ strict m d) :
    (active V).card ≤ usedClasses V + 2 * (m - numClasses V) ∧
      usedClasses V + 2 * (m - numClasses V) ≤ 2 * d + 6 := by
  obtain ⟨R, h1, h2, h3, -⟩ := listed_row hV
  have h := card_active_le (system (signing V rfl)) (forget (system (signing V rfl)) V)
  rw [liftSpace_forget _ _ (le_system V rfl)] at h
  refine ⟨h, ?_⟩
  have h4 := R.size_le
  have h5 := numClasses_le V
  omega

theorem strict_active_le (hV : V ∈ strict m d) : (active V).card ≤ 2 * d + 6 :=
  (strict_active_split hV).1.trans (strict_active_split hV).2

/-- Two equal coordinates. -/
def twin : Space 2 := circuitSpace ![true, false]

theorem twin_spec : finrank ℝ twin + 1 = 2 ∧ fair twin = 1 / 2 ∧ active twin = univ := by
  have h2 : (accepted twin).card = (2 * 1).choose 1 := accepted_circuitSpace 1 ![true, false]
  refine ⟨finrank_circuitSpace (by omega), by rw [fair, h2]; norm_num [Nat.choose], ?_⟩
  refine eq_univ_of_forall fun i => ?_
  rw [mem_active, twin, mem_circuitSpace]
  simp [Pi.single_apply, sign_ne_zero]

/-- Adding a disjoint pair of copies keeps the normalized mass. -/
theorem add_pair {a : ℕ} {U : Space a} (hU : U ∈ strict a r) :
    ∃ W ∈ strict (a + 2) (r + 1), 2 ^ (r + 1) * fair W = 2 ^ r * fair U ∧
      (active U = univ → active W = univ) := by
  obtain ⟨hd, hf⟩ := strict_iff.mp hU
  obtain ⟨t1, t2, t3⟩ := twin_spec
  have hfair : fair (join finSumFinEquiv U twin) = fair U * (1 / 2) := by rw [fair_join, t2]
  refine ⟨join finSumFinEquiv U twin, strict_iff.mpr ⟨by rw [dim_join]; omega, ?_⟩, ?_, ?_⟩
  · rw [hfair]
    unfold cutoff at hf ⊢
    rw [pow_succ]
    linarith
  · rw [hfair, pow_succ]
    ring
  · intro ha
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j => rw [active_inl, ha]; exact mem_univ _
    | inr j => rw [active_inr, t3]; exact mem_univ _

theorem add_pairs {a : ℕ} {U : Space a} (hU : U ∈ strict a r) (i : ℕ) :
    ∃ W ∈ strict (a + 2 * i) (r + i), 2 ^ (r + i) * fair W = 2 ^ r * fair U ∧
      (active U = univ → active W = univ) := by
  induction i with
  | zero => exact ⟨U, hU, rfl, id⟩
  | succ i ih =>
    obtain ⟨W, h1, h2, h3⟩ := ih
    obtain ⟨X, h4, h5, h6⟩ := add_pair h1
    exact ⟨X, h4, h5.trans h2, fun h => h6 (h3 h)⟩

theorem Row.number_pos (R : Row) : 0 < R.number := by
  cases R with
  | pairs t =>
    refine Nat.mul_pos (Nat.div_pos ?_ (by positivity)) (by positivity)
    exact Nat.two_pow_mul_factorial_le_factorial_two_mul _
  | circuit h => exact Nat.pow_pos (by decide)
  | _ => simp [Row.number]

/-- Each row of rank at most d occurs at deficiency d, on any large enough set. -/
theorem row_occurs (R : Row) (hr : R.rank ≤ d) (hm : R.size + 2 * (d - R.rank) ≤ m) :
    ∃ V ∈ strict m d, 2 ^ d * fair V = R.mass ∧
      (active V).card = R.size + 2 * (d - R.rank) := by
  obtain ⟨U, hU⟩ : (cores R.size R.rank).Nonempty := by
    rw [← card_pos, card_cores]
    exact R.number_pos
  obtain ⟨hst, hred⟩ := (mem_cores_strict U).mp hU
  obtain ⟨W, h1, h2, h3⟩ := add_pairs hst (d - R.rank)
  rw [show R.rank + (d - R.rank) = d by omega] at h1 h2
  obtain ⟨I, -, hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
    (n := R.size + 2 * (d - R.rank)) (by rwa [card_univ, Fintype.card_fin])
  refine ⟨inflate hI W, (strict_inflate hI W).mpr h1, ?_, ?_⟩
  · obtain ⟨Q, h4, h5, h6⟩ := core_row hU
    rw [fair_inflate, h2, h6, Row.ext_rank_size h5 h4]
  · rw [(active_inflate hI W).mpr (h3 (eq_univ_of_forall hred.1)), hI]

/-- One circuit on eight labels with d - 1 disjoint pairs. -/
theorem eight_attains (hd : 1 ≤ d) (hm : 2 * d + 6 ≤ m) : ∃ V ∈ strict m d,
    2 ^ d * fair V = 35 / 64 ∧ (active V).card = 2 * d + 6 ∧ usedClasses V = 8 ∧
      numClasses V + d = m + 1 := by
  have hr : (Row.circuit 2).rank ≤ d := hd
  have hs : (Row.circuit 2).size + 2 * (d - (Row.circuit 2).rank) = 2 * d + 6 := by
    change 2 * (2 + 2) + 2 * (d - 1) = _
    omega
  obtain ⟨V, h1, h2, h3⟩ := row_occurs (m := m) (.circuit 2) hr (by omega)
  have hmass : (Row.circuit 2).mass = 35 / 64 := by
    change (((2 * (2 + 2)).choose (2 + 2) : ℕ) : ℝ) / 2 ^ (2 * (2 + 2) - 1) = 35 / 64
    rw [show Nat.choose (2 * (2 + 2)) (2 + 2) = 70 by decide]
    norm_num
  rw [hmass] at h2
  rw [hs] at h3
  refine ⟨V, h1, h2, h3, ?_⟩
  obtain ⟨R, r1, r2, r3, r4⟩ := listed_row h1
  obtain ⟨u1, u2⟩ := strict_active_split h1
  have hz := R.size_le
  have hn := numClasses_le V
  rw [h3] at u1
  have he : R.size = 2 * R.rank + 6 := by omega
  cases R with
  | circuit h =>
    simp only [Row.size, Row.rank] at he r2 r3
    exact ⟨by omega, r2⟩
  | _ => simp only [Row.size, Row.rank] at he; omega

end FiniteMath.Boundary.Expansion.Supp
end
