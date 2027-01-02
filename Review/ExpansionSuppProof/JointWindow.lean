module

public import Review.ExpansionSuppProof.Copies

@[expose] public section

/-! # The window limits over planes of relations, and the number of witnesses -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

open Module Finset Filter Topology Real Core Correction Window
open scoped Classical

variable {m n d j s : ℕ}

/-- The coordinates used by some relation. -/
def usedBy (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

def signOf (b : Bool) : ℝ := if b then 1 else -1

def solutions (H : Plane m) : Finset (Fin m → Bool) :=
  univ.filter fun y => Satisfies H fun i => signOf (y i)

def tilt (H : Plane m) : ℝ :=
  2 * ((∑ y ∈ solutions H, ((∑ i ∈ usedBy H, signOf (y i))^2 - (usedBy H).card)) /
    (solutions H).card)

theorem usedBy_eq (H : Plane m) : usedBy H = Expansion.active (perp H) := (active_perp H).symm

theorem solutions_eq (H : Plane m) : solutions H = accepted (perp H) := by
  ext y
  rw [solutions, mem_filter, and_iff_right (mem_univ _), mem_accepted, mem_perp]
  rfl

theorem tilt_eq (H : Plane m) : tilt H = tiltV (perp H) := by
  rw [tilt, tiltV, solutions_eq, usedBy_eq]
  rfl

theorem oriented_plane {H : Plane m} (hH : H ∈ listed m d) {ρ δ : ℕ → ℝ} {y t : ℝ}
    (h : Joint ρ δ y t) :
    Tendsto (fun n : ℕ => (n:ℝ)^(usedBy H).card * (mass (ρ n) (δ n) H / mass 0 0 H)^n) atTop
      (𝓝 (exp (-y) ^ (usedBy H).card * exp (tilt H * t))) := by
  have h1 := oriented (mem_listed.mp hH) h
  rw [← usedBy_eq, ← tilt_eq] at h1
  rw [fair_eq H]
  simpa only [mass_eq _ _ H] using h1

/-- Planes of a given normalized mass on s labels which use every label. -/
def levelOf (s d : ℕ) (β : ℝ) : Set (Plane s) :=
  {H | finrank ℝ H = d ∧ usedBy H = univ ∧ beta H = β}

theorem levelOf_eq {β : ℝ} (hβ : 1/2 < β) : levelOf s d β =
    ((planes s d).filter fun H => usedBy H = univ ∧ beta H = β : Finset (Plane s)) := by
  ext H
  rw [mem_coe, mem_filter, mem_planes]
  exact ⟨fun h => ⟨⟨h.1, by rw [h.2.2]; exact hβ⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem sum_levelOf {β : ℝ} (hβ : 1/2 < β) (f : Core.Space s → ℝ) :
    ∑ᶠ H ∈ levelOf s d β, f (perp H) = ∑ U ∈ level s d β, f U := by
  rw [levelOf_eq hβ, finsum_mem_coe_finset, level, sum_filter, sum_filter, ← sum_planes]
  exact sum_congr rfl fun H hH => if_congr (by rw [usedBy_eq, beta_listed hH]) rfl rfl

theorem level_empty {β : ℝ} (hs : 2*d+7 ≤ s) : level s d β = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun V hV => ?_
  obtain ⟨h1, h2, -⟩ := mem_filter.mp hV
  have h3 := strict_active_le h1
  rw [h2, card_univ, Fintype.card_fin] at h3
  omega

theorem level_finite {β : ℝ} (hβ : 1/2 < β) :
    (∀ s, (levelOf s d β).Finite) ∧ ∀ s, (levelOf s d β).Nonempty → s ≤ 2*d+6 := by
  refine ⟨fun s => by rw [levelOf_eq hβ]; exact finite_toSet _, ?_⟩
  rintro s ⟨H, hH⟩
  have h1 : H ∈ listed s d := ⟨hH.1, by rw [hH.2.2]; exact hβ⟩
  have h2 := strict_active_le (mem_listed.mp h1)
  rwa [← usedBy_eq, hH.2.1, card_univ, Fintype.card_fin] at h2

theorem retained_plane (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} {y t : ℝ} (h : Joint ρ δ y t)
    (point : Bool) {β : ℝ} (hβ : 1/2 < β) :
    Tendsto (fun n : ℕ => (pr (ρ n) (δ n) (target point d (n-j) n) -
      (if j = 0 then 2 else 1) * ∑ᶠ H ∈ above (n-j) d β, mass (ρ n) (δ n) H ^ n) / (β / 2^d)^n)
      atTop (𝓝 ((if j = 0 then 2 else 1) * ∑ᶠ s : ℕ, exp (-y)^s / s.factorial *
        ∑ᶠ H ∈ levelOf s d β, exp (tilt H * t))) := by
  have h1 := retained hd hj h point hβ
  have h2 : ∑ᶠ s : ℕ, exp (-y)^s / s.factorial * ∑ᶠ H ∈ levelOf s d β, exp (tilt H * t) =
      ∑ s ∈ range (2*d+7), exp (-y)^s / s.factorial * ∑ U ∈ level s d β, exp (tiltV U * t) := by
    simp_rw [tilt_eq]
    simp_rw [sum_levelOf hβ fun U => exp (tiltV U * t)]
    refine finsum_eq_sum_of_support_subset _ fun s hs => ?_
    by_contra hn
    refine hs ?_
    have hn : 2*d+7 ≤ s := by
      by_contra h
      exact hn (mem_coe.mpr (mem_range.mpr (by omega)))
    change _ * _ = (0:ℝ)
    rw [level_empty hn, sum_empty, mul_zero]
  rwa [h2]

/-! ## The number of witnesses given the rank -/

/-- The expected distance between the rank indicator and the number of witnesses. -/
def deviation (d j n : ℕ) (ρ δ : ℝ) : ℝ := ∑ x : Draw (n-j) n, law ρ δ x *
  |(if x ∈ target false d (n-j) n then (1:ℝ) else 0) - number (full d (n-j) n) x|

theorem deviation_eq {ρ δ : ℝ} : deviation d j n ρ δ = missed false d j n ρ δ +
    ∑ x : Draw (n-j) n, law ρ δ x * ((number (full d (n-j) n) x - 1 : ℕ) : ℝ) := by
  have h1 : missed false d j n ρ δ = ∑ x : Draw (n-j) n, law ρ δ x *
      (if x ∈ target false d (n-j) n ∩ (union (full d (n-j) n))ᶜ then 1 else 0) := by
    rw [missed, pr]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_ite, mul_one, mul_zero]
    congr
  rw [h1, deviation, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_add]
  congr 1
  have hz := number_zero (list d (n-j) n) x
  rw [coe_list] at hz
  by_cases hu : x ∈ union (full d (n-j) n)
  · have hr : x ∈ target false d (n-j) n := rank_of_union hu
    have hN : 1 ≤ number (full d (n-j) n) x := by
      by_contra h
      exact hz.mp (by omega) hu
    have hN' : (1:ℝ) ≤ number (full d (n-j) n) x := by exact_mod_cast hN
    rw [ite_eq_left hr, ite_eq_right fun h => h.2 hu, zero_add, Nat.cast_sub hN, Nat.cast_one,
      abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [hz.mpr hu]
    by_cases ht : x ∈ target false d (n-j) n
    · rw [ite_eq_left ht, ite_eq_left (show x ∈ target false d (n-j) n ∩
        (union (full d (n-j) n))ᶜ from ⟨ht, hu⟩)]
      norm_num
    · rw [ite_eq_right ht, ite_eq_right fun h => ht h.1]
      norm_num

theorem deviation_number {ρ δ : ℝ} : deviation d j n ρ δ =
    pr ρ δ {x | x ∈ target false d (n-j) n ∧ number (full d (n-j) n) x = 0} +
    ∑ x : Draw (n-j) n, law ρ δ x * ((number (full d (n-j) n) x - 1 : ℕ) : ℝ) := by
  rw [deviation_eq, missed]
  congr 2
  ext x
  have hz := number_zero (list d (n-j) n) x
  rw [coe_list] at hz
  exact and_congr_right fun _ => hz.symm

/-- The rank event with no witness or with several. -/
def several (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  pr ρ δ {x | x ∈ target false d (n-j) n ∧ number (full d (n-j) n) x ≠ 1}

theorem several_bounds {ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) :
    missed false d j n ρ δ ≤ several d j n ρ δ ∧ several d j n ρ δ ≤ deviation d j n ρ δ ∧
      deviation d j n ρ δ ≤ missed false d j n ρ δ + overlap d j n ρ δ := by
  have hl := law_nonneg (m := n-j) (n := n) h0 h1 hδ
  refine ⟨?_, ?_, ?_⟩
  · refine sum_le_sum fun x _ => ?_
    by_cases h : x ∈ target false d (n-j) n ∩ (union (full d (n-j) n))ᶜ
    · have hz := number_zero (list d (n-j) n) x
      rw [coe_list] at hz
      have h2 : x ∈ {x | x ∈ target false d (n-j) n ∧ number (full d (n-j) n) x ≠ 1} :=
        ⟨h.1, by rw [hz.mpr h.2]; decide⟩
      rw [ite_eq_left h, ite_eq_left h2]
    · rw [ite_eq_right h]
      split
      · exact hl x
      · exact le_rfl
  · refine sum_le_sum fun x _ => ?_
    by_cases h : x ∈ {x | x ∈ target false d (n-j) n ∧ number (full d (n-j) n) x ≠ 1}
    · rw [ite_eq_left h, ite_eq_left h.1]
      refine le_mul_of_one_le_right (hl x) ?_
      have h2 := h.2
      generalize number (full d (n-j) n) x = N at h2
      rcases Nat.lt_or_ge N 1 with h3 | h3
      · obtain rfl : N = 0 := by omega
        norm_num
      · have : (2:ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
    · rw [ite_eq_right h]
      exact mul_nonneg (hl x) (abs_nonneg _)
  · rw [deviation_eq]
    have h3 : ∑ x : Draw (n-j) n, law ρ δ x * ((number (full d (n-j) n) x - 1 : ℕ) : ℝ) ≤
        overlap d j n ρ δ := by
      rw [overlap]
      refine le_add_of_nonneg_of_le (sum_nonneg fun x _ => ?_) (sum_le_sum fun x _ => ?_)
      · split
        · exact hl x
        · exact le_rfl
      · refine mul_le_mul_of_nonneg_left ?_ (hl x)
        generalize number (full d (n-j) n) x = N
        have : N - 1 ≤ N.choose 2 := by
          rcases Nat.lt_or_ge N 2 with h | h
          · omega
          · rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num), mul_comm]
            exact Nat.mul_le_mul_right _ h
        exact_mod_cast this
    linarith

theorem conditional (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) :
    Rate (fun n => deviation d j n (ρ n) (δ n)) ((1/2)^(d+1)) ∧
    Rate (fun n => several d j n (ρ n) (δ n) / pr (ρ n) (δ n) (target false d (n-j) n)) (1/2) := by
  obtain ⟨hpos, hZ, hrate, -, -⟩ := sign hd hj R false
  have key {f : ℕ → ℝ} (h1 : ∀ n, missed false d j n (ρ n) (δ n) ≤ f n)
      (h2 : ∀ n, f n ≤ missed false d j n (ρ n) (δ n) + overlap d j n (ρ n) (δ n)) :
      Rate f ((1/2)^(d+1)) := by
    have h3 : Tendsto (fun n => 1 + overlap d j n (ρ n) (δ n) / missed false d j n (ρ n) (δ n))
        atTop (𝓝 1) := by simpa using hZ.const_add 1
    refine Rate.of_ratio hrate hpos
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_)
    · filter_upwards [hpos] with n hn
      rw [le_div_iff₀ hn, one_mul]
      exact h1 n
    · filter_upwards [hpos] with n hn
      rw [div_le_iff₀ hn, add_mul, one_mul, div_mul_cancel₀ _ hn.ne']
      exact h2 n
  have hb (n) := several_bounds (d := d) (j := j) (n := n) (R.prob n).1 (R.prob n).2.1 (R.prob n).2.2
  refine ⟨key (fun n => (hb n).1.trans (hb n).2.1) fun n => (hb n).2.2, ?_⟩
  obtain ⟨hp', hF⟩ := target_rate hd hj R false
  have h1 := (key (fun n => (hb n).1) fun n => (hb n).2.1.trans (hb n).2.2).div hF (by positivity)
  have h2 : (1/2:ℝ)^(d+1) / (1/2^d) = 1/2 := by
    rw [pow_succ, one_div_pow]
    field_simp
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hpos, hp'] with n h3 h4
  exact (Real.div_rpow (h3.le.trans (hb n).1) h4.le _).symm

end FiniteMath.Boundary.Expansion.Supp.S
end
