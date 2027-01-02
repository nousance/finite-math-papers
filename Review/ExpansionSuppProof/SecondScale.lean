module

public import Review.ExpansionSuppProof.SecondSpaces
public import Review.ExpansionSuppProof.JointWindow
public import Review.ExpansionSuppProof.Coefficients

@[expose] public section

/-! # The second scale 3/16 for square matrices of defect two -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.Second

open Module Finset Filter Topology Real Core Correction Window Lift
open scoped Classical

variable {m s : ℕ}

/-- The mass 3/4 occurs in defect two only for a four-circuit with one copy. -/
theorem three_row {V : Core.Space m} (hV : V ∈ strict m 2) :
    (2:ℝ)^2 * fair V = 3/4 ↔ numClasses V + 2 = m + 1 ∧ usedClasses V = 4 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := mass_values
  obtain ⟨R, h1, h2, h3, h4⟩ := listed_row hV
  have h := mem_rows.mpr h1
  rw [rows_two] at h
  simp only [mem_insert, mem_singleton] at h
  constructor
  · intro h5
    rw [h4] at h5
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [a1] at h5
    · exact ⟨h2, h3⟩
    · norm_num [a3] at h5
    · norm_num [a4] at h5
    · norm_num [a5] at h5
    · norm_num [a6] at h5
    · norm_num [a7] at h5
  · rintro ⟨h5, h6⟩
    have : R = .circuit 0 := row_unique h2 h3 h5 h6
    rw [h4, this, a2]

theorem level_support (hV : Nonempty (level s 2 (3/4))) : s = 5 ∨ s = 6 := by
  obtain ⟨V, hV⟩ := hV
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hV
  obtain ⟨h4, h5⟩ := (three_row h1).mp h3
  have h6 := (strict_active_split h1).1
  have h7 : usedClasses V ≤ numClasses V :=
    (card_le_univ (Expansion.active (forget (system (signing V rfl)) V))).trans_eq
      (Fintype.card_fin _)
  rw [h2, card_univ, Fintype.card_fin] at h6
  omega

theorem level_empty (h5 : s ≠ 5) (h6 : s ≠ 6) : level s 2 (3/4) = ∅ := by
  by_contra h
  have := level_support (nonempty_iff_ne_empty.mpr h).to_subtype
  omega

theorem card_three (hm : 2 ≤ m) : ((strict m 2).filter fun V => (2:ℝ)^2 * fair V = 3/4).card =
    Nat.stirlingSecond m (m - 1) * 2 * (m - 1).choose 4 * 8 := by
  have h := card_row (m := m) (.circuit 0) (show 1 ≤ 2 by norm_num) hm
  have h1 : (strict m 2).filter (fun V => numClasses V + 2 = m + (Row.circuit 0).rank ∧
      usedClasses V = (Row.circuit 0).size) =
      (strict m 2).filter fun V => (2:ℝ)^2 * fair V = 3/4 :=
    filter_congr fun V hV => (three_row hV).symm
  rw [h1] at h
  rw [h, show m - 2 + (Row.circuit 0).rank = m - 1 by change m - 2 + 1 = m - 1; omega]
  rfl

theorem card_split : (((strict m 2).filter fun V => (2:ℝ)^2 * fair V = 3/4).card : ℝ) =
    m.choose 5 * (level 5 2 (3/4)).card + m.choose 6 * (level 6 2 (3/4)).card := by
  have h := sum_equal (m := m) (d := 2) (ρ := 0) (δ := 0) (β := 3/4) 0
  have hp {a : ℕ} (F : Finset (Core.Space a)) : ∑ V ∈ F, power 0 0 0 V = F.card := by
    simp [power]
  simp only [hp] at h
  rw [h, sum_eq_add_of_mem 5 6 (by decide) (by decide) (by decide)]
  intro s _ hs
  rw [level_empty hs.1 hs.2, card_empty, Nat.cast_zero, mul_zero]

theorem card_level : (level 5 2 (3/4)).card = 160 ∧ (level 6 2 (3/4)).card = 240 := by
  have h5 := card_split (m := 5)
  have h6 := card_split (m := 6)
  rw [card_three (by norm_num), show Nat.stirlingSecond 5 (5-1) = 10 by decide] at h5
  rw [card_three (by norm_num), show Nat.stirlingSecond 6 (6-1) = 15 by decide] at h6
  norm_num [Nat.choose] at h5 h6
  have h7 : ((level 5 2 (3/4)).card : ℝ) = 160 := by linarith
  have h8 : ((level 6 2 (3/4)).card : ℝ) = 240 := by linarith
  exact ⟨by exact_mod_cast h7, by exact_mod_cast h8⟩

theorem mem_valid {z : Code s} : z ∈ valid s ↔ Valid z := by simp [valid, Valid]

theorem level_eq (hs : s = 5 ∨ s = 6) : level s 2 (3/4) = (valid s).image space := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro V hV
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hV
    exact space_level hs (mem_valid.mp hz)
  · rw [card_image_of_injOn fun z hz z' hz' h =>
      space_injective hs (mem_valid.mp hz) (mem_valid.mp hz') h]
    rcases hs with rfl | rfl
    · rw [card_level.1, card_valid.1]
    · rw [card_level.2, card_valid.2]

theorem level_sum (hs : s = 5 ∨ s = 6) (S : Finset ℤ)
    (hS : ∀ z ∈ valid s, value s z.1.1 z.1.2 z.2.1 z.2.2 ∈ S) (t : ℝ) :
    ∑ U ∈ level s 2 (3/4), exp (tiltV U * t) =
      ∑ v ∈ S, (tally s v : ℝ) * exp (2 * v / number s * t) := by
  rw [level_eq hs, sum_image fun z hz z' hz' h =>
    space_injective hs (mem_valid.mp hz) (mem_valid.mp hz') h, ← sum_fiberwise_of_maps_to hS]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_tally, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr (by congr) fun z hz => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hz
  rw [tilt_space hs (mem_valid.mp h1), h2]

theorem level_five (t : ℝ) : ∑ U ∈ level 5 2 (3/4), exp (tiltV U * t) =
    10 * (3 * exp (-8*t) + 6 * exp (-(8*t/3)) + 3 * exp (8*t/3) + 4 * exp (8*t)) := by
  obtain ⟨h1, h2, h3, h4⟩ := tally_five
  rw [level_sum (Or.inl rfl) _ (mem_range_of range_five), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton, h1, h2, h3, h4, number, ite_eq_left rfl]
  push_cast
  ring_nf

theorem level_six (t : ℝ) : ∑ U ∈ level 6 2 (3/4), exp (tiltV U * t) =
    15 * ((exp (4*t) + exp (-4*t)) * (exp (-8*t) + 4 + 3 * exp (8*t/3))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tally_six
  rw [level_sum (Or.inr rfl) _ (mem_range_of range_six), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h2, h3, h4, h5, number,
    ite_eq_right (by norm_num)]
  have e1 : exp (4*t) * exp (-8*t) = exp (-4*t) := by rw [← exp_add]; ring_nf
  have e2 : exp (-4*t) * exp (-8*t) = exp (-12*t) := by rw [← exp_add]; ring_nf
  have e3 : exp (4*t) * exp (8*t/3) = exp (20*t/3) := by rw [← exp_add]; ring_nf
  have e4 : exp (-4*t) * exp (8*t/3) = exp (-4*t/3) := by rw [← exp_add]; ring_nf
  have a1 : 2 * ((-72:ℤ):ℝ) / ((12:ℤ):ℝ) * t = -12*t := by push_cast; ring
  have a2 : 2 * ((-24:ℤ):ℝ) / ((12:ℤ):ℝ) * t = -4*t := by push_cast; ring
  have a3 : 2 * ((-8:ℤ):ℝ) / ((12:ℤ):ℝ) * t = -4*t/3 := by push_cast; ring
  have a4 : 2 * ((24:ℤ):ℝ) / ((12:ℤ):ℝ) * t = 4*t := by push_cast; ring
  have a5 : 2 * ((40:ℤ):ℝ) / ((12:ℤ):ℝ) * t = 20*t/3 := by push_cast; ring
  rw [a1, a2, a3, a4, a5]
  push_cast
  linear_combination (-15) * e1 - 15 * e2 - 45 * e3 - 45 * e4

/-- The sum over the planes of leading mass, with both sides counted. -/
theorem above_leading (n : ℕ) : S.above n 2 (3/4) = {H : S.Plane n | finrank ℝ H = 2 ∧ S.beta H = 1} := by
  ext H
  refine and_congr_right fun hd => ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩
  have hH : H ∈ S.listed n 2 := ⟨hd, by linarith⟩
  have h1 := S.beta_listed (S.mem_planes.mpr hH)
  rcases two_masses (S.mem_listed.mp hH) with h2 | h2 | h2 | h2 | h2 <;> rw [h1] at h ⊢
  · exact h2
  all_goals
    rw [h2] at h
    norm_num at h

theorem second {ρ δ : ℕ → ℝ} {y t : ℝ} (h : Joint ρ δ y t) (point : Bool) :
    Tendsto (fun n : ℕ => (S.pr (ρ n) (δ n) (S.target point 2 n n) -
      2 * ∑ᶠ H ∈ {H : S.Plane n | finrank ℝ H = 2 ∧ S.beta H = 1}, S.mass (ρ n) (δ n) H ^ n) /
        (3/16)^n) atTop
      (𝓝 (exp (-y)^6 / 24 * ((exp (4*t) + exp (-4*t)) * (exp (-8*t) + 4 + 3 * exp (8*t/3))) +
        exp (-y)^5 / 6 * (3 * exp (-8*t) + 6 * exp (-(8*t/3)) + 3 * exp (8*t/3) +
          4 * exp (8*t)))) := by
  have h1 := S.retained (d := 2) (j := 0) (by norm_num) (by norm_num) h point
    (by norm_num : (1/2:ℝ) < 3/4)
  have h2 : ∑ s ∈ range (2*2+7), exp (-y)^s / s.factorial * ∑ U ∈ level s 2 (3/4), exp (tiltV U * t) =
      exp (-y)^5 / 120 * ∑ U ∈ level 5 2 (3/4), exp (tiltV U * t) +
        exp (-y)^6 / 720 * ∑ U ∈ level 6 2 (3/4), exp (tiltV U * t) := by
    rw [sum_eq_add_of_mem 5 6 (by decide) (by decide) (by decide)]
    · norm_num [Nat.factorial]
    · intro s _ hs
      rw [level_empty hs.1 hs.2, sum_empty, mul_zero]
  rw [h2, level_five, level_six] at h1
  have h3 : (3/4:ℝ) / 2^2 = 3/16 := by norm_num
  simp only [h3, ite_true, Nat.sub_zero, above_leading] at h1
  convert h1 using 2
  ring

end FiniteMath.Boundary.Expansion.Supp.Second
end
