module

public import Review.Tikhomirov.Rogozin.Indep

@[expose] public section

/-!
# Lazy signs: second and fourth moments, and a Paley–Zygmund bound

A *lazy state* is an element of `Option Bool`: `none` (idle, weight `1 - q`) or
`some b` (active with the fair bit `b`, weight `q / 2` each). Its sign `eps` is
`0`, `+1` (for `some false`) or `-1` (for `some true`); `oneg` flips the bit of
an active state. For independent lazy states `ω i` and real coefficients `c i`,
the sum `D = ∑ c_i eps(ω_i)` has

* `E D² = q ∑ c_i²` (`sum_lp_dsum_sq`),
* `E D⁴ ≤ 3 (q ∑ c_i²)² + q τ ∑ c_i²` if `c_i² ≤ τ` (`sum_lp_dsum_pow_four_le`),

and therefore `P(|D| ≥ t) ≥ 1/6` whenever `c_i² ≤ t²` and `q ∑ c_i² ≥ 4 t²`
(`sum_lp_ind_ge`). The moments are computed one coordinate at a time, with the
symmetry `oneg` of that coordinate and `sum_pw_mul_of_indep`.
-/

namespace Tikhomirov.Rogozin

open Finset

/-! ## One lazy state -/

/-- Weight of a lazy state with parameter `q`. -/
noncomputable def lw (q : ℝ) : Option Bool → ℝ
  | none => 1 - q
  | some _ => q / 2

/-- Sign of a lazy state. -/
def eps : Option Bool → ℝ
  | none => 0
  | some false => 1
  | some true => -1

/-- Flip the bit of an active state. -/
def oneg : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

theorem oneg_oneg (o : Option Bool) : oneg (oneg o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem lw_oneg (q : ℝ) (o : Option Bool) : lw q (oneg o) = lw q o := by
  cases o with
  | none => rfl
  | some b => rfl

theorem eps_oneg (o : Option Bool) : eps (oneg o) = -eps o := by
  cases o with
  | none => simp [oneg, eps]
  | some b => cases b <;> simp [oneg, eps]

theorem lw_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (o : Option Bool) : 0 ≤ lw q o := by
  cases o with
  | none => show 0 ≤ 1 - q; linarith
  | some b => show 0 ≤ q / 2; linarith

theorem sum_lw (q : ℝ) : ∑ o, lw q o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  show 1 - q + (q / 2 + q / 2) = 1
  ring

theorem sum_lw_eps_sq (q : ℝ) : ∑ o, lw q o * eps o ^ 2 = q := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  show (1 - q) * (0 : ℝ) ^ 2 + (q / 2 * (-1 : ℝ) ^ 2 + q / 2 * (1 : ℝ) ^ 2) = q
  ring

theorem sum_lw_eps_pow_four (q : ℝ) : ∑ o, lw q o * eps o ^ 4 = q := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  show (1 - q) * (0 : ℝ) ^ 4 + (q / 2 * (-1 : ℝ) ^ 4 + q / 2 * (1 : ℝ) ^ 4) = q
  ring

/-! ## Independent lazy states -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of a vector of independent lazy states with parameter `q`. -/
noncomputable def lp (q : ℝ) (ω : ι → Option Bool) : ℝ := pw (fun _ => lw q) ω

omit [DecidableEq ι] in
theorem lp_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ω : ι → Option Bool) : 0 ≤ lp q ω :=
  pw_nonneg (fun _ o => lw_nonneg hq0 hq1 o) ω

theorem sum_lp (q : ℝ) : ∑ ω : ι → Option Bool, lp q ω = 1 :=
  sum_pw (w := fun _ => lw q) fun _ => sum_lw q

theorem sum_lp_coord (q : ℝ) (j : ι) (h : Option Bool → ℝ) :
    ∑ ω : ι → Option Bool, lp q ω * h (ω j) = ∑ o, lw q o * h o :=
  sum_pw_coord (w := fun _ => lw q) (fun _ => sum_lw q) j h

/-- Flipping the active bits of the coordinates in `P` preserves the law. -/
theorem sum_lp_flip (q : ℝ) (P : ι → Prop) [DecidablePred P] (F : (ι → Option Bool) → ℝ) :
    ∑ ω : ι → Option Bool, lp q ω * F (fun i => if P i then oneg (ω i) else ω i)
      = ∑ ω : ι → Option Bool, lp q ω * F ω :=
  sum_pw_comp_invol (fun _ => lw q) (fun i o => if P i then oneg o else o)
    (fun i x => by
      show (if P i then oneg (if P i then oneg x else x) else (if P i then oneg x else x)) = x
      split_ifs
      · exact oneg_oneg x
      · rfl)
    (fun i x => by
      show lw q (if P i then oneg x else x) = lw q x
      split_ifs
      · exact lw_oneg q x
      · rfl) F

theorem sum_lp_indep (q : ℝ) (S : Finset ι) (f g : (ι → Option Bool) → ℝ)
    (hf : ∀ ω ω' : ι → Option Bool, (∀ i ∈ S, ω i = ω' i) → f ω = f ω')
    (hg : ∀ ω ω' : ι → Option Bool, (∀ i, i ∉ S → ω i = ω' i) → g ω = g ω') :
    ∑ ω : ι → Option Bool, lp q ω * (f ω * g ω)
      = (∑ ω : ι → Option Bool, lp q ω * f ω) * ∑ ω : ι → Option Bool, lp q ω * g ω :=
  sum_pw_mul_of_indep (w := fun _ => lw q) (fun _ => sum_lw q) S f g hf hg

/-! ## Moments of a sum of lazy signs -/

/-- The sum `∑_{i ∈ S} c_i eps(ω_i)`. -/
def dsum (c : ι → ℝ) (S : Finset ι) (ω : ι → Option Bool) : ℝ := ∑ i ∈ S, c i * eps (ω i)

omit [Fintype ι] in
theorem dsum_insert (c : ι → ℝ) {S : Finset ι} {j : ι} (hj : j ∉ S) (ω : ι → Option Bool) :
    dsum c (insert j S) ω = c j * eps (ω j) + dsum c S ω :=
  Finset.sum_insert hj

/-- The law of `c_j eps(ω_j) + D_S` is symmetric in the sign of the first term. -/
theorem sum_lp_flip_one (q : ℝ) (c : ι → ℝ) {S : Finset ι} {j : ι} (hj : j ∉ S) (n : ℕ) :
    ∑ ω : ι → Option Bool, lp q ω * (-(c j * eps (ω j)) + dsum c S ω) ^ n
      = ∑ ω : ι → Option Bool, lp q ω * (c j * eps (ω j) + dsum c S ω) ^ n := by
  have h := sum_lp_flip q (fun i => i = j) (fun ω => (c j * eps (ω j) + dsum c S ω) ^ n)
  refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) h
  have e1 : eps (if j = j then oneg (ω j) else ω j) = -eps (ω j) := by
    rw [ite_eq_left rfl, eps_oneg]
  have e2 : dsum c S (fun i => if i = j then oneg (ω i) else ω i) = dsum c S ω :=
    Finset.sum_congr rfl fun i hi => by
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      show c i * eps (if i = j then oneg (ω i) else ω i) = c i * eps (ω i)
      rw [ite_eq_right hij]
  show lp q ω * (-(c j * eps (ω j)) + dsum c S ω) ^ n
    = lp q ω * (c j * eps (if j = j then oneg (ω j) else ω j)
        + dsum c S (fun i => if i = j then oneg (ω i) else ω i)) ^ n
  rw [e1, e2]
  ring

/-- `E D_S² = q ∑_{i ∈ S} c_i²`. -/
theorem sum_lp_dsum_sq (q : ℝ) (c : ι → ℝ) (S : Finset ι) :
    ∑ ω : ι → Option Bool, lp q ω * dsum c S ω ^ 2 = q * ∑ i ∈ S, c i ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ ω : ι → Option Bool, lp q ω * dsum c ∅ ω ^ 2 = 0 := fun ω => by
      show lp q ω * (∑ i ∈ (∅ : Finset ι), c i * eps (ω i)) ^ 2 = 0
      rw [Finset.sum_empty]
      ring
    rw [Finset.sum_congr rfl (fun ω _ => h0 ω), Finset.sum_const_zero, Finset.sum_empty,
      mul_zero]
  | insert j S hj ih =>
    have h2 := sum_lp_flip_one q c hj 2
    have hmarg : ∑ ω : ι → Option Bool, lp q ω * eps (ω j) ^ 2 = q :=
      (sum_lp_coord q j (fun o => eps o ^ 2)).trans (sum_lw_eps_sq q)
    have hsum : ∑ ω : ι → Option Bool, lp q ω * (c j * eps (ω j) + dsum c S ω) ^ 2
        + ∑ ω : ι → Option Bool, lp q ω * (-(c j * eps (ω j)) + dsum c S ω) ^ 2
        = 2 * ∑ ω : ι → Option Bool, lp q ω * dsum c S ω ^ 2
          + 2 * c j ^ 2 * ∑ ω : ι → Option Bool, lp q ω * eps (ω j) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [h2, ih, hmarg] at hsum
    have hgoal : ∑ ω : ι → Option Bool, lp q ω * dsum c (insert j S) ω ^ 2
        = ∑ ω : ι → Option Bool, lp q ω * (c j * eps (ω j) + dsum c S ω) ^ 2 :=
      Finset.sum_congr rfl fun ω _ => by rw [dsum_insert c hj ω]
    rw [hgoal, Finset.sum_insert hj]
    linarith

/-- `E D_S⁴ ≤ 3 (q ∑ c_i²)² + q τ ∑ c_i²` when `c_i² ≤ τ` on `S`. -/
theorem sum_lp_dsum_pow_four_le {q : ℝ} (hq0 : 0 ≤ q) (c : ι → ℝ) {τ : ℝ} (S : Finset ι)
    (hc : ∀ i ∈ S, c i ^ 2 ≤ τ) :
    ∑ ω : ι → Option Bool, lp q ω * dsum c S ω ^ 4
      ≤ 3 * (q * ∑ i ∈ S, c i ^ 2) ^ 2 + q * τ * ∑ i ∈ S, c i ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ ω : ι → Option Bool, lp q ω * dsum c ∅ ω ^ 4 = 0 := fun ω => by
      show lp q ω * (∑ i ∈ (∅ : Finset ι), c i * eps (ω i)) ^ 4 = 0
      rw [Finset.sum_empty]
      ring
    rw [Finset.sum_congr rfl (fun ω _ => h0 ω), Finset.sum_const_zero, Finset.sum_empty]
    simp
  | insert j S hj ih =>
    have ih' := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    have hcj := hc j (Finset.mem_insert_self j S)
    have h4 := sum_lp_flip_one q c hj 4
    have hm2 : ∑ ω : ι → Option Bool, lp q ω * eps (ω j) ^ 2 = q :=
      (sum_lp_coord q j (fun o => eps o ^ 2)).trans (sum_lw_eps_sq q)
    have hm4 : ∑ ω : ι → Option Bool, lp q ω * eps (ω j) ^ 4 = q :=
      (sum_lp_coord q j (fun o => eps o ^ 4)).trans (sum_lw_eps_pow_four q)
    have hind : ∑ ω : ι → Option Bool, lp q ω * (eps (ω j) ^ 2 * dsum c S ω ^ 2)
        = (∑ ω : ι → Option Bool, lp q ω * eps (ω j) ^ 2)
          * ∑ ω : ι → Option Bool, lp q ω * dsum c S ω ^ 2 := by
      refine sum_lp_indep q {j} (fun ω => eps (ω j) ^ 2) (fun ω => dsum c S ω ^ 2) ?_ ?_
      · intro ω ω' h
        show eps (ω j) ^ 2 = eps (ω' j) ^ 2
        rw [h j (Finset.mem_singleton_self j)]
      · intro ω ω' h
        have hd : dsum c S ω = dsum c S ω' :=
          Finset.sum_congr rfl fun i hi => by
            have hij : i ∉ ({j} : Finset ι) := fun h' =>
              hj (Finset.mem_singleton.mp h' ▸ hi)
            rw [h i hij]
        show dsum c S ω ^ 2 = dsum c S ω' ^ 2
        rw [hd]
    rw [hm2, sum_lp_dsum_sq] at hind
    have hsum : ∑ ω : ι → Option Bool, lp q ω * (c j * eps (ω j) + dsum c S ω) ^ 4
        + ∑ ω : ι → Option Bool, lp q ω * (-(c j * eps (ω j)) + dsum c S ω) ^ 4
        = 2 * ∑ ω : ι → Option Bool, lp q ω * dsum c S ω ^ 4
          + 12 * c j ^ 2 * ∑ ω : ι → Option Bool, lp q ω * (eps (ω j) ^ 2 * dsum c S ω ^ 2)
          + 2 * c j ^ 4 * ∑ ω : ι → Option Bool, lp q ω * eps (ω j) ^ 4 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [h4, hind, hm4] at hsum
    have hgoal : ∑ ω : ι → Option Bool, lp q ω * dsum c (insert j S) ω ^ 4
        = ∑ ω : ι → Option Bool, lp q ω * (c j * eps (ω j) + dsum c S ω) ^ 4 :=
      Finset.sum_congr rfl fun ω _ => by rw [dsum_insert c hj ω]
    rw [hgoal, Finset.sum_insert hj]
    have hx1 : 0 ≤ q * c j ^ 2 * (τ - c j ^ 2) :=
      mul_nonneg (mul_nonneg hq0 (sq_nonneg _)) (sub_nonneg.mpr hcj)
    have hx2 : 0 ≤ q ^ 2 * (c j ^ 2) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [hx1, hx2, ih', hsum]

/-! ## The Paley–Zygmund bound -/

/-- **A sum of lazy signs is large with probability at least `1/6`.** If
`c_i² ≤ t²` for all `i` and `q ∑ c_i² ≥ 4 t²`, then `P(|∑ c_i eps(ω_i)| ≥ t) ≥ 1/6`. -/
theorem sum_lp_ind_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (c : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (hc : ∀ i, c i ^ 2 ≤ t ^ 2) (hbig : 4 * t ^ 2 ≤ q * ∑ i, c i ^ 2) :
    1 / 6 ≤ ∑ ω : ι → Option Bool, lp q ω * (if t ≤ |dsum c univ ω| then 1 else 0) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = q * ∑ i, c i ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hbig
  have hupos : 0 < u := by nlinarith [sq_pos_of_pos ht]
  have hM2 : ∑ ω : ι → Option Bool, lp q ω * dsum c univ ω ^ 2 = u := by
    rw [hu]
    exact sum_lp_dsum_sq q c univ
  have hM4 : ∑ ω : ι → Option Bool, lp q ω * dsum c univ ω ^ 4 ≤ 3 * u ^ 2 + t ^ 2 * u := by
    have h := sum_lp_dsum_pow_four_le hq0.le c (τ := t ^ 2) univ (fun i _ => hc i)
    rw [← hu] at h
    have e : q * t ^ 2 * ∑ i, c i ^ 2 = t ^ 2 * u := by rw [hu]; ring
    rw [e] at h
    exact h
  have hpt : ∀ ω : ι → Option Bool, u * dsum c univ ω ^ 2
      ≤ u * t ^ 2 + 3 / 26 * dsum c univ ω ^ 4
        + 13 * u ^ 2 / 6 * (if t ≤ |dsum c univ ω| then 1 else 0) := by
    intro ω
    by_cases hG : t ≤ |dsum c univ ω|
    · rw [ite_eq_left hG]
      nlinarith [sq_nonneg (dsum c univ ω ^ 2 - 13 * u / 3), mul_nonneg hupos.le (sq_nonneg t)]
    · rw [ite_eq_right hG]
      have hlt : |dsum c univ ω| ≤ t := (not_le.mp hG).le
      have hsq : dsum c univ ω ^ 2 ≤ t ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hlt 2
        rwa [sq_abs] at h
      nlinarith [mul_le_mul_of_nonneg_left hsq hupos.le, sq_nonneg (dsum c univ ω ^ 2)]
  have hsumle : ∑ ω : ι → Option Bool, lp q ω * (u * dsum c univ ω ^ 2)
      ≤ ∑ ω : ι → Option Bool, lp q ω * (u * t ^ 2 + 3 / 26 * dsum c univ ω ^ 4
        + 13 * u ^ 2 / 6 * (if t ≤ |dsum c univ ω| then 1 else 0)) :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (lp_nonneg hq0.le hq1 ω)
  have hL : ∑ ω : ι → Option Bool, lp q ω * (u * dsum c univ ω ^ 2)
      = u * ∑ ω : ι → Option Bool, lp q ω * dsum c univ ω ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hR : ∑ ω : ι → Option Bool, lp q ω * (u * t ^ 2 + 3 / 26 * dsum c univ ω ^ 4
        + 13 * u ^ 2 / 6 * (if t ≤ |dsum c univ ω| then 1 else 0))
      = u * t ^ 2 * ∑ ω : ι → Option Bool, lp q ω
        + 3 / 26 * ∑ ω : ι → Option Bool, lp q ω * dsum c univ ω ^ 4
        + 13 * u ^ 2 / 6
          * ∑ ω : ι → Option Bool, lp q ω * (if t ≤ |dsum c univ ω| then 1 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hL, hR, hM2, sum_lp, mul_one] at hsumle
  by_contra hP
  have hP' := not_le.mp hP
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hupos
  nlinarith [mul_lt_mul_of_pos_left hP' hu2, mul_le_mul_of_nonneg_left hbig hupos.le,
    hsumle, hM4]

end Tikhomirov.Rogozin
