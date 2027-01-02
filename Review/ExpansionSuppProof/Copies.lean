module

public import Review.ExpansionSuppProof.Retained
public import Review.ExpansionSuppProof.ProfileSum

@[expose] public section

/-! # The leading limit as a sum over block profiles -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

open Module Finset Filter Topology Real Core Correction Window Partition
open scoped Classical

variable {m n d j s : ℕ}

theorem level_top (s d : ℕ) : level s d 1 = fullFamily s d := by
  ext V
  rw [level, fullFamily, mem_filter, mem_filter, family, mem_filter, mem_strict,
    Correction.mem_sign_pool]
  have key (h : finrank ℝ V + d = s) :
      2^d * fair V = 1 ↔ (accepted V).card = 2^finrank ℝ V := by
    have hp : (2:ℝ)^s = 2^finrank ℝ V * 2^d := by rw [← pow_add, h]
    rw [fair, ← mul_div_assoc, div_eq_one_iff_eq (by positivity), hp, mul_comm,
      mul_left_inj' (by positivity)]
    norm_cast
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h4, h5⟩
    exact ⟨⟨h1, h2, (key h2).mp h5⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have h5 := (key h2).mpr h3
    refine ⟨⟨h1, h2, ?_⟩, h4, h5⟩
    have h6 : fair V = (1/2)^d := by
      rw [one_div_pow, eq_div_iff (by positivity), mul_comm, h5]
    rw [h6, cutoff, pow_succ]
    have : (0:ℝ) < (1/2)^d := by positivity
    linarith

/-- The sum over the copy systems with d equations, by profile. -/
theorem profile_sum (d : ℕ) (q t : ℝ) :
    ∑ s ∈ range (2*d+7), q^s / s.factorial * ∑ U ∈ level s d 1, exp (tiltV U * t) =
      ∑ a ∈ profiles d, q^(∑ i : Fin d, (i.val+2) * a i) *
        ∏ i : Fin d, (block (i.val+2) t ^ a i / ((i.val+2).factorial ^ a i * (a i).factorial)) := by
  rw [show 2*d+7 = d + (d+7) by ring, sum_range_add, sum_eq_zero (s := range d), zero_add]
  · have hm : ∀ a ∈ profiles d, ∑ i, a i ∈ range (d+7) := by
      intro a ha
      have h1 := mem_profiles.mp ha
      have h2 : ∑ i, a i ≤ ∑ i : Fin d, (i.val+1) * a i :=
        sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      rw [mem_range]
      omega
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun k _ => ?_
    have h1 : ∑ U ∈ level (d+k) d 1, exp (tiltV U * t) =
        raw (d+k) k (fun l => block l t) / k.factorial := by
      rw [← family_sum (add_comm k d) t, level_top, mul_div_cancel_left₀ _ (by positivity)]
      exact sum_congr rfl fun U _ => by rw [tilt_sigma]
    have h2 := raw_coeff (fun l => block l t) d k (d+k) (by omega)
    rw [add_comm d k, coeff_profiles] at h2
    rw [h1, add_comm d k, div_mul_div_comm, mul_comm (((k+d).factorial : ℕ) : ℝ), ← div_mul_div_comm,
      h2, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ (by positivity), mul_sum]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨h3, h4⟩ := mem_filter.mp ha
    have h3 := mem_profiles.mp h3
    have h5 : ∑ i : Fin d, (i.val+2) * a i = k + d := by
      have : ∑ i : Fin d, (i.val+2) * a i = ∑ i : Fin d, (i.val+1) * a i + ∑ i, a i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      omega
    rw [h5]
    congr 1
    exact prod_congr rfl fun i _ => by rw [div_pow, div_div]
  · intro s hs
    rw [level_top, fullFamily, family_empty (mem_range.mp hs), filter_empty, sum_empty, mul_zero]

/-- Theorem C over the finite sums of the statement. -/
theorem copies_limit (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} {y t : ℝ} (h : Joint ρ δ y t)
    (point : Bool) :
    Tendsto (fun n : ℕ => (2:ℝ)^(d*n) * pr (ρ n) (δ n) (target point d (n-j) n)) atTop
      (𝓝 ((if j = 0 then 2 else 1) * ∑ a ∈ profiles d, exp (-y)^(∑ i : Fin d, (i.val+2) * a i) *
        ∏ i : Fin d, (block (i.val+2) t ^ a i /
          ((i.val+2).factorial ^ a i * (a i).factorial)))) := by
  have h1 := retained hd hj h point (by norm_num : (1/2:ℝ) < 1)
  rw [profile_sum] at h1
  refine h1.congr fun n => ?_
  have he : above (n-j) d 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro H ⟨h2, h3⟩
    exact absurd h3 (not_lt.mpr (norm_le_one (m := n-j) (n := n) (d := d) (w := .inl H)
      ⟨h2, by linarith⟩))
  rw [he, finsum_mem_empty, mul_zero, sub_zero, one_div_pow, ← pow_mul, div_div_eq_mul_div,
    div_one, mul_comm]

theorem profiles_two : profiles 2 = {![2, 0], ![0, 1]} := by
  ext a
  rw [mem_profiles, mem_insert, mem_singleton, Fin.sum_univ_two]
  constructor
  · intro h
    change (0+1) * a 0 + (1+1) * a 1 = 2 at h
    have h1 : a 1 = 0 ∨ a 1 = 1 := by omega
    rcases h1 with h1 | h1
    · left
      ext i
      fin_cases i
      · change a 0 = 2
        omega
      · exact h1
    · right
      ext i
      fin_cases i
      · change a 0 = 0
        omega
      · exact h1
  · rintro (rfl | rfl) <;> rfl

theorem block_two (t : ℝ) : block 2 t = 2 * cosh (4*t) := by
  rw [block, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide), cosh_eq]
  norm_num
  ring_nf

theorem block_three (t : ℝ) : block 3 t = exp (12*t) + 3 * exp (-4*t) := by
  rw [block, show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, sum_insert (by decide),
    sum_pair (by decide)]
  norm_num
  ring_nf

theorem square_two (q t : ℝ) : 2 * ∑ a ∈ profiles 2, q^(∑ i : Fin 2, (i.val+2) * a i) *
    ∏ i : Fin 2, (block (i.val+2) t ^ a i / ((i.val+2).factorial ^ a i * (a i).factorial)) =
    q^4 * cosh (4*t)^2 + q^3/3 * (exp (12*t) + 3 * exp (-4*t)) := by
  rw [profiles_two, sum_pair (by decide)]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two]
  change 2 * (q^4 * (block 2 t^2 / ((Nat.factorial 2 : ℕ)^2 * (Nat.factorial 2 : ℕ)) *
      (block 3 t^0 / ((Nat.factorial 3 : ℕ)^0 * (Nat.factorial 0 : ℕ)))) +
    q^3 * (block 2 t^0 / ((Nat.factorial 2 : ℕ)^0 * (Nat.factorial 0 : ℕ)) *
      (block 3 t^1 / ((Nat.factorial 3 : ℕ)^1 * (Nat.factorial 1 : ℕ))))) = _
  rw [block_two, block_three]
  norm_num [Nat.factorial]
  ring

end FiniteMath.Boundary.Expansion.Supp.S
end
