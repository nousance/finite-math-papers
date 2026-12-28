module

public import Review.BlocksErrorProof.Small
public import Review.BlocksErrorProof.Read
public import Review.BlocksErrorProof.Subsample
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The bound at the first size, and a bound for every size -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)}

/-- A nonempty set of at most k points as a list of length k. -/
theorem exists_list {α : Type*} {t : Finset α} (ne : t.Nonempty) {k : ℕ} (hk : t.card ≤ k) :
    ∃ U : Fin k → α, (∀ j, U j ∈ t) ∧ ∀ p ∈ t, ∃ j, p = U j := by
  obtain ⟨p0, h0⟩ := ne
  let e := t.equivFin
  refine ⟨fun j => if h : j.1 < t.card then (e.symm ⟨j.1, h⟩).1 else p0, fun j => ?_, fun p hp => ?_⟩
  · dsimp only
    split_ifs
    · exact (e.symm _).2
    · exact h0
  · refine ⟨⟨(e ⟨p, hp⟩).1, lt_of_lt_of_le (e ⟨p, hp⟩).2 hk⟩, ?_⟩
    simp

/-- The types of a mixture, listed. -/
theorem atMost.points (hμ : isLaw μ) {h : ℕ} (a : atMost h μ) :
    ∃ t : Finset (ι → ℝ), t.Nonempty ∧ t.card ≤ h ∧ (∀ p ∈ t, p ∈ simplex ι) ∧ ∀ᵐ p ∂μ, p ∈ t := by
  obtain ⟨s, hs, ae⟩ := a
  have := hμ.1
  have ae' : ∀ᵐ p ∂μ, p ∈ s.filter (· ∈ simplex ι) := by
    filter_upwards [ae, hμ.2] with p h1 h2 using Finset.mem_filter.mpr ⟨h1, h2⟩
  refine ⟨s.filter (· ∈ simplex ι), ?_, (Finset.card_filter_le _ _).trans hs,
    fun p hp => (Finset.mem_filter.mp hp).2, ae'⟩
  obtain ⟨p, hp⟩ := ae'.exists
  exact ⟨p, hp⟩

theorem simplex_abs {p : ι → ℝ} (hp : p ∈ simplex ι) (i : ι) : |p i| ≤ 1 := by
  rw [abs_of_nonneg (hp.1 i)]; exact simplex_le_one hp i

/-- The quadratic form of the moments is not positive on polynomials that vanish at the
types of the first law. -/
theorem moment_rank (hμ : isLaw μ) (hν : isLaw ν) {h : ℕ} {U : Fin h → ι → ℝ}
    (hU : ∀ᵐ p ∂μ, ∃ j, p = U j) (S : Finset (ι → ℕ)) (v : (ι → ℕ) → ℝ)
    (zero : ∀ k, ∑ a ∈ S, v a * mon a (U k) = 0) :
    ∑ a ∈ S, ∑ d ∈ S, v a * v d * moment μ ν (a+d) ≤ 0 := by
  let P : (ι → ℝ) → ℝ := fun p => ∑ a ∈ S, v a * mon a p
  have e : gap μ ν (fun p => P p ^ 2) = ∑ a ∈ S, ∑ d ∈ S, v a * v d * moment μ ν (a+d) := by
    have : (fun p => P p ^ 2) = fun p => ∑ a ∈ S, ∑ d ∈ S, v a * v d * mon (a+d) p := by
      funext p
      simp only [P, sq]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
      rw [mon_add]; ring
    rw [this]
    refine (gap_sum hμ hν S (f := fun a p => ∑ d ∈ S, v a * v d * mon (a+d) p) fun a =>
      continuous_finsetSum _ fun d _ => continuous_const.mul (mon_continuous _)).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (gap_sum hμ hν S (f := fun d p => v a * v d * mon (a+d) p) fun d =>
      continuous_const.mul (mon_continuous _)).trans ?_
    exact Finset.sum_congr rfl fun d _ => gap_mul _ _
  rw [← e]
  unfold gap
  rw [integral_zero hU fun j => by simp only [P]; rw [zero j]; ring, zero_sub, neg_nonpos]
  exact integral_nonneg fun p => sq_nonneg _

/-- A largest weighted moment shows in some pooled report of its own degree. -/
theorem visible (hμ : isLaw μ) (hν : isLaw ν) {b h : ℕ} (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι)
    (hh : 2 * h < bound (Fintype.card ι) b) {U : Fin h → ι → ℝ} (hU : ∀ᵐ p ∂μ, ∃ j, p = U j)
    {g : ι → ℕ} (hg : moment μ ν g ≠ 0) {R θ : ℝ} (hθ : 0 < θ)
    (hR : 8 * ((∑ i, g i : ℕ) : ℝ) + 1 ≤ R)
    (top : ∀ a : ι → ℕ, ∑ i, a i ≤ 2 * ∑ i, g i →
      R ^ squares a * θ ^ (∑ i, a i) * |moment μ ν a| ≤
        R ^ squares g * θ ^ (∑ i, g i) * |moment μ ν g|) :
    2 / 3 * |moment μ ν g| ≤ worst pooled b (∑ i, g i) μ ν := by
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨B, hB, t, ht⟩ := tie (M := moment μ ν) R0 hθ (by linarith) hg
    (fun a ha => top a (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => ha i))
    (fun (k : Fin h) a => mon a (U k)) (fun v zero => moment_rank hμ hν hU _ v zero) hb hm hh
  exact (read_tie hμ hν ht rfl hθ hR fun a ha => top a (by omega)).trans
    (distance_le_worst pooled hB _)

/-- Exponents of degree at most N. -/
def upTo (ι : Type*) [Fintype ι] (N : ℕ) : Finset (ι → ℕ) :=
  (box fun _ : ι => N).filter fun a => ∑ i, a i ≤ N

theorem mem_upTo {N : ℕ} {a : ι → ℕ} : a ∈ upTo ι N ↔ ∑ i, a i ≤ N := by
  unfold upTo
  rw [Finset.mem_filter, mem_box]
  exact ⟨fun h => h.2, fun h => ⟨fun i => (le_total_degree a i).trans h, h⟩⟩

theorem squares_le_sq (a : ι → ℕ) : squares a ≤ (∑ i, a i) * ∑ i, a i := by
  unfold squares
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact Nat.mul_le_mul_left _ (le_total_degree a i)

theorem total_le {n : ℕ} {K : ℝ} (h : ∀ a : ι → ℕ, ∑ i, a i = n → |moment μ ν a| ≤ K) :
    total μ ν n ≤ (Fintype.card ι : ℝ) ^ n * K := by
  unfold total
  calc _ ≤ ∑ _x : Fin n → ι, K := Finset.sum_le_sum fun x _ => h _ (sum_count x)
    _ = _ := by simp

/-- The comparison at the first size, when the largest weighted moment has small degree. -/
theorem first_of (hμ : isLaw μ) (hν : isLaw ν) {b h r : ℕ} (hb : 2 ≤ b)
    (hm : b ≤ Fintype.card ι) (hh : 2 * h < bound (Fintype.card ι) b)
    {U : Fin h → ι → ℝ} (hU : ∀ᵐ p ∂μ, ∃ j, p = U j)
    (small : ∀ g : ι → ℕ, moment μ ν g ≠ 0 → ∑ i, g i ≤ 2 * r →
      (∀ a : ι → ℕ, ∑ i, a i ≤ 2 * r → weight r (8*r+1) a * |moment μ ν a| ≤
        weight r (8*r+1) g * |moment μ ν g|) → ∑ i, g i ≤ r) :
    distance kept ∅ r μ ν ≤ (Fintype.card ι : ℝ) ^ r * (8 * (r:ℝ) + 1) ^ (7*r^2) *
      worst pooled b r μ ν := by
  set R : ℝ := 8*r+1 with hR
  have R1 : 1 ≤ R := by rw [hR]; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have R0 : 0 < R := by linarith
  have W0 := worst_nonneg (μ := μ) (ν := ν) pooled b r
  have two := distance_kept hμ hν ∅ r
  obtain ⟨g, hg, top⟩ := Finset.exists_max_image (upTo ι (2*r))
    (fun a => weight r R a * |moment μ ν a|) ⟨0, mem_upTo.mpr (by simp)⟩
  rw [mem_upTo] at hg
  have top : ∀ a : ι → ℕ, ∑ i, a i ≤ 2 * r → weight r R a * |moment μ ν a| ≤
      weight r R g * |moment μ ν g| := fun a ha => top a (mem_upTo.mpr ha)
  have large : ∀ a : ι → ℕ, ∑ i, a i = r → |moment μ ν a| ≤
      R ^ (7*r^2) * (weight r R g * |moment μ ν g|) := by
    intro a ha
    have h1 := top a (by omega)
    unfold weight at h1 ⊢
    rw [ha, inv_pow, ← pow_mul, show 7*r*r = 7*r^2 by ring] at h1
    have h2 : (R ^ (7*r^2))⁻¹ * |moment μ ν a| ≤ R ^ squares a * (R ^ (7*r^2))⁻¹ * |moment μ ν a| := by
      gcongr
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ R1)
    have h3 := h2.trans h1
    rwa [inv_mul_le_iff₀ (by positivity)] at h3
  by_cases ne : moment μ ν g = 0
  · have := total_le (n := r) (K := 0) fun a ha => (large a ha).trans (by rw [ne]; simp)
    have : distance kept ∅ r μ ν ≤ 0 := by linarith
    exact this.trans (by positivity)
  have deg := small g ne hg top
  have see := visible hμ hν hb hm hh hU ne (R := R) (θ := (R ^ (7*r))⁻¹) (by positivity)
    (by rw [hR]; have : ((∑ i, g i : ℕ) : ℝ) ≤ r := by exact_mod_cast deg
        linarith) fun a ha => top a (by omega)
  have see := see.trans (worst_mono pooled_drops hμ hν b deg)
  have wg : weight r R g ≤ 1 := by
    unfold weight
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
    refine pow_le_pow_right₀ R1 ((squares_le_sq g).trans (Nat.mul_le_mul_right _ ?_))
    omega
  have M0 := abs_nonneg (moment μ ν g)
  have := total_le (μ := μ) (ν := ν) (n := r) (K := R ^ (7*r^2) * |moment μ ν g|) fun a ha =>
    (large a ha).trans (by gcongr; exact mul_le_of_le_one_left M0 wg)
  have e : (0:ℝ) ≤ (Fintype.card ι : ℝ) ^ r * R ^ (7*r^2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left see e, mul_nonneg e W0]

/-- Two mixtures at size 2h-1. -/
theorem first_mixtures (hμ : isLaw μ) (hν : isLaw ν) {b h : ℕ} (hb : 2 ≤ b)
    (hm : b ≤ Fintype.card ι) (h0 : 1 ≤ h) (hh : 2 * h < bound (Fintype.card ι) b)
    (aμ : atMost h μ) (aν : atMost h ν) :
    distance kept ∅ (2*h-1) μ ν ≤ (Fintype.card ι : ℝ) ^ (2*h-1) *
      (8 * ((2*h-1 : ℕ):ℝ) + 1) ^ (7*(2*h-1)^2) * worst pooled b (2*h-1) μ ν := by
  obtain ⟨s, ns, cs, ss, es⟩ := aμ.points hμ
  obtain ⟨t, nt, ct, st, et⟩ := aν.points hν
  obtain ⟨U, _, hU⟩ := exists_list ns cs
  obtain ⟨V, mV, hV⟩ := exists_list (t := s ∪ t) (ns.mono Finset.subset_union_left)
    (show _ ≤ 2*h-1+1 by have := Finset.card_union_le s t; omega)
  refine first_of hμ hν hb hm hh (es.mono hU) fun g ne deg top => ?_
  refine degree_finite hμ hν (by omega) le_rfl (U := V) (fun j i => ?_)
    (es.mono fun p hp => hV p (Finset.mem_union_left _ hp))
    (et.mono fun p hp => hV p (Finset.mem_union_right _ hp)) ne deg top
  rcases Finset.mem_union.mp (mV j) with k | k
  · exact simplex_abs (ss _ k) i
  · exact simplex_abs (st _ k) i

/-- A mixture and any law at size 2h. -/
theorem first_laws (hμ : isLaw μ) (hν : isLaw ν) {b h : ℕ} (hb : 2 ≤ b)
    (hm : b ≤ Fintype.card ι) (h0 : 1 ≤ h) (hh : 2 * h < bound (Fintype.card ι) b)
    (aμ : atMost h μ) :
    distance kept ∅ (2*h) μ ν ≤ (Fintype.card ι : ℝ) ^ (2*h) *
      (8 * ((2*h : ℕ):ℝ) + 1) ^ (7*(2*h)^2) * worst pooled b (2*h) μ ν := by
  obtain ⟨s, ns, cs, ss, es⟩ := aμ.points hμ
  obtain ⟨U, mU, hU⟩ := exists_list ns cs
  exact first_of hμ hν hb hm hh (es.mono hU) fun g ne deg top =>
    degree_law hμ hν h0 rfl le_rfl (fun j i => simplex_abs (ss _ (mU j)) i) (es.mono hU) ne deg top

/-- A bound with a fractional power at every size. -/
theorem every_size (hμ : isLaw μ) (hν : isLaw ν) {b h n : ℕ} (hb : 2 ≤ b)
    (hm : b ≤ Fintype.card ι) (hn : 1 ≤ n) (hh : 2 * h < bound (Fintype.card ι) b)
    (aμ : atMost h μ) :
    distance kept ∅ n μ ν ≤ (Fintype.card ι : ℝ) ^ n / 2 * (8 * (n:ℝ) + 1) ^ (4*n^2) *
      (3 * worst pooled b n μ ν / 2) ^ ((1:ℝ) / n) := by
  obtain ⟨s, ns, cs, _, es⟩ := aμ.points hμ
  obtain ⟨U, _, hU⟩ := exists_list ns cs
  set R : ℝ := 8*n+1 with hR
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have R1 : 1 < R := by rw [hR]; linarith
  have R0 : 0 < R := by linarith
  have W0 := worst_nonneg (μ := μ) (ν := ν) pooled b n
  have two := distance_kept hμ hν ∅ n
  obtain ⟨z, hz, most⟩ := Finset.exists_max_image (upTo ι n) (fun a => |moment μ ν a|)
    ⟨0, mem_upTo.mpr (by simp)⟩
  rw [mem_upTo] at hz
  set T := |moment μ ν z| with hT
  have total1 := total_le (μ := μ) (ν := ν) (n := n) (K := T) fun a ha =>
    most a (mem_upTo.mpr ha.le)
  suffices h : T ≤ R ^ (4*n^2) * (3 * worst pooled b n μ ν / 2) ^ ((1:ℝ) / n) by
    have : (0:ℝ) ≤ (Fintype.card ι : ℝ) ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h this]
  rcases (abs_nonneg (moment μ ν z)).eq_or_lt with T0 | T0
  · rw [← hT] at T0
    rw [← T0]; positivity
  rw [← hT] at T0
  have T1 : T ≤ 1 := abs_moment_le hμ hν z
  set θ : ℝ := T * (R ^ (4*n^2))⁻¹ with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := by
    rw [hθ]
    exact (mul_le_of_le_one_left (by positivity) T1).trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ R1.le))
  obtain ⟨g, hg, top⟩ := Finset.exists_max_image (upTo ι (2*n))
    (fun a => R ^ squares a * θ ^ (∑ i, a i) * |moment μ ν a|) ⟨0, mem_upTo.mpr (by simp)⟩
  rw [mem_upTo] at hg
  have top : ∀ a : ι → ℕ, ∑ i, a i ≤ 2 * n → R ^ squares a * θ ^ (∑ i, a i) * |moment μ ν a| ≤
      R ^ squares g * θ ^ (∑ i, g i) * |moment μ ν g| := fun a ha => top a (mem_upTo.mpr ha)
  -- the value at z
  have low : θ ^ n * T < R ^ squares g * θ ^ (∑ i, g i) * |moment μ ν g| := by
    refine lt_of_lt_of_le ?_ (top z (by omega))
    rw [← hT]
    have z1 : 1 ≤ squares z := by
      by_contra h
      have h0 : z = 0 := funext fun i => by
        have := (Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp (not_le.mp h))) i (mem_univ i)
        simpa using this
      rw [hT, h0, moment_zero hμ hν, abs_zero] at T0
      exact lt_irrefl _ T0
    have a1 : θ ^ n ≤ θ ^ (∑ i, z i) := pow_le_pow_of_le_one θ0.le θ1 hz
    have a2 : 1 < R ^ squares z := one_lt_pow₀ R1 (by omega)
    have a3 : 0 < θ ^ (∑ i, z i) := by positivity
    have : θ ^ n < R ^ squares z * θ ^ (∑ i, z i) := by nlinarith
    exact mul_lt_mul_of_pos_right this T0
  have ne : moment μ ν g ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at low
    exact absurd low (not_lt.mpr (by positivity))
  have M1 := abs_moment_le hμ hν g
  have M0 := abs_nonneg (moment μ ν g)
  have deg : ∑ i, g i ≤ n := by
    by_contra big
    have a1 : θ ^ (∑ i, g i) ≤ θ ^ (n+1) := pow_le_pow_of_le_one θ0.le θ1 (by omega)
    have a2 : R ^ squares g ≤ R ^ (4*n^2) := pow_le_pow_right₀ R1.le
      ((squares_le_sq g).trans (by nlinarith))
    have a3 : R ^ (4*n^2) * θ ^ (n+1) = θ ^ n * T := by
      have : R ^ (4*n^2) * θ = T := by rw [hθ]; field_simp
      calc _ = θ ^ n * (R ^ (4*n^2) * θ) := by rw [pow_succ θ n]; ring
        _ = _ := by rw [this]
    have : R ^ squares g * θ ^ (∑ i, g i) * |moment μ ν g| ≤ θ ^ n * T := by
      rw [← a3]
      calc _ ≤ R ^ squares g * θ ^ (∑ i, g i) := mul_le_of_le_one_right (by positivity) M1
        _ ≤ _ := by gcongr
    linarith
  have pos : 1 ≤ ∑ i, g i := by
    by_contra h
    have h0 : g = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp (not_le.mp h))) i (mem_univ i)
    rw [h0] at ne
    exact ne (moment_zero hμ hν)
  have see := visible hμ hν hb hm hh (es.mono hU) ne θ0
    (show 8 * ((∑ i, g i : ℕ) : ℝ) + 1 ≤ R by
      rw [hR]; have : ((∑ i, g i : ℕ) : ℝ) ≤ n := by exact_mod_cast deg
      linarith) fun a ha => top a (by omega)
  have see := see.trans (worst_mono pooled_drops hμ hν b deg)
  have high : R ^ squares g * θ ^ (∑ i, g i) ≤ T := by
    have a1 : θ ^ (∑ i, g i) = T ^ (∑ i, g i) * (R ^ (4*n^2 * ∑ i, g i))⁻¹ := by
      rw [hθ, mul_pow, inv_pow, ← pow_mul]
    have a2 : T ^ (∑ i, g i) ≤ T := pow_le_of_le_one T0.le T1 (by omega)
    have a3 : R ^ squares g * (R ^ (4*n^2 * ∑ i, g i))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      refine pow_le_pow_right₀ R1.le ((squares_le_sq g).trans (Nat.mul_le_mul_right _ ?_))
      nlinarith
    rw [a1]
    calc _ = (R ^ squares g * (R ^ (4*n^2 * ∑ i, g i))⁻¹) * T ^ (∑ i, g i) := by ring
      _ ≤ 1 * T := by gcongr
      _ = T := one_mul T
  have power : T ^ n ≤ (R ^ (4*n^2)) ^ n * (3 * worst pooled b n μ ν / 2) := by
    have a1 : θ ^ n * T ≤ T * |moment μ ν g| := low.le.trans (by gcongr)
    have a2 : θ ^ n ≤ |moment μ ν g| := le_of_mul_le_mul_left ((mul_comm _ _).trans_le a1) T0
    rw [hθ, mul_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at a2
    have : (0:ℝ) < (R ^ (4*n^2)) ^ n := by positivity
    nlinarith
  have root := Real.rpow_le_rpow (by positivity) power (show (0:ℝ) ≤ 1 / n by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.pow_rpow_inv_natCast T0.le
    (by omega), Real.pow_rpow_inv_natCast (by positivity) (by omega)] at root
  rw [one_div]; exact root

end ChangingBlocks
