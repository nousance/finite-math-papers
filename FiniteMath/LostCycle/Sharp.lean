module

public import FiniteMath.LostCycle.Upper
public import FiniteMath.LostLabels.Sharp

@[expose] public section

/-!
# Smaller groups are not enough

The vectors with entries (1 + cos(θ + 2πi/m))/m form a closed curve on which a shift by one
slot turns θ by 2π/m. A product of n < mh entries has no frequency above n. So it cancels
in the alternating sum over the 2mh points θ = πk/(mh). These are the shifts of 2h types.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostCycle

variable {m : ℕ} [NeZero m]
set_option linter.unusedSectionVars false

/-- The point with angle θ on the curve. -/
def circle (m : ℕ) (θ : ℝ) (i : ZMod m) : ℝ :=
  (1 + Real.cos (θ + 2 * Real.pi * i.val / m)) / m

/-- A shift by a slots is a turn by a times 2π/m. -/
theorem circle_shift (θ : ℝ) (i a : ZMod m) :
    circle m θ (i + a) = circle m (θ + 2 * Real.pi * a.val / m) i := by
  have hm := m_ne_zero (m := m)
  unfold circle
  congr 2
  have h : ((i.val + a.val : ℕ) : ℝ) = ((i + a).val : ℝ) + ((i.val + a.val) / m : ℕ) * m := by
    rw [ZMod.val_add]
    exact_mod_cast (Nat.mod_add_div' _ _).symm
  rw [← Real.cos_add_nat_mul_two_pi _ ((i.val + a.val) / m)]
  congr 1
  push_cast at h
  have h' : (i.val : ℝ) = ((i + a).val : ℝ) + ((i.val + a.val) / m : ℕ) * m - a.val := by linarith
  rw [h']
  field_simp
  ring

/-- Sums over the integers modulo m are sums over 0, …, m−1. -/
theorem sum_val (f : ℕ → ℝ) : ∑ i : ZMod m, f i.val = ∑ i ∈ range m, f i := by
  refine Finset.sum_nbij ZMod.val (fun i _ => Finset.mem_range.mpr (ZMod.val_lt i))
    ((ZMod.val_injective m).injOn) ?_ fun _ _ => rfl
  intro i hi
  exact ⟨(i : ZMod m), Finset.mem_coe.mpr (Finset.mem_univ _),
    ZMod.val_cast_of_lt (Finset.mem_range.mp hi)⟩

theorem circle_simplex (hm : 2 ≤ m) (θ : ℝ) : circle m θ ∈ simplex m := by
  have h0 := m_ne_zero (m := m)
  refine ⟨fun i => div_nonneg (by linarith [Real.neg_one_le_cos (θ + 2 * Real.pi * i.val / m)])
    (Nat.cast_nonneg m), ?_⟩
  unfold circle
  rw [sum_val (fun i => (1 + Real.cos (θ + 2 * Real.pi * i / m)) / m), ← Finset.sum_div,
    Finset.sum_add_distrib]
  have z := LostLabels.cos_sum_zero (b := m) (k := 1) (by omega)
    (fun h => by have := Nat.le_of_dvd one_pos h; omega) θ
  have e : ∑ i ∈ range m, Real.cos (θ + 2 * Real.pi * i / m) = 0 := by
    rw [← z]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  rw [e]
  simp [h0]

/-- Two points of the curve are the same type only when their angles differ by a multiple
of 2π/m. This needs three slots: with two the reflection θ ↦ −θ is lost. -/
theorem circle_same (hm : 3 ≤ m) {θ η : ℝ} (h : sameType (circle m θ) (circle m η)) :
    ∃ k : ℤ, m * θ = m * η + k * (2 * Real.pi) := by
  have h0 := m_ne_zero (m := m)
  obtain ⟨a, ha⟩ := h
  simp only [circle_shift] at ha
  obtain ⟨α, hα⟩ : ∃ α, α = θ + 2 * Real.pi * a.val / m := ⟨_, rfl⟩
  rw [← hα] at ha
  have c (i : ZMod m) : Real.cos (α + 2 * Real.pi * i.val / m) =
      Real.cos (η + 2 * Real.pi * i.val / m) := by
    have := ha i
    unfold circle at this
    have := (div_left_inj₀ h0).mp this
    linarith
  have c0 : Real.cos α = Real.cos η := by simpa using c 0
  have v1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  have c1 := c 1
  rw [v1, Real.cos_add, Real.cos_add, c0] at c1
  have s : 0 < Real.sin (2 * Real.pi * (1:ℕ) / m) := by
    have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.pi_pos]
  have s0 : Real.sin α = Real.sin η := by
    have : Real.sin α * Real.sin (2 * Real.pi * (1:ℕ) / m) =
        Real.sin η * Real.sin (2 * Real.pi * (1:ℕ) / m) := by linarith
    exact mul_right_cancel₀ s.ne' this
  obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub).mp (Real.Angle.cos_sin_inj c0 s0)
  refine ⟨m * k - a.val, ?_⟩
  have : θ = η + 2 * Real.pi * k - 2 * Real.pi * a.val / m := by linarith
  rw [this]
  push_cast
  field_simp
  ring

/-- An alternating sum over 2N equally spaced angles cancels all frequencies below N. -/
theorem alternating_waves {N n : ℕ} (hn : n < N) {f : ℝ → ℝ} (hf : f ∈ LostLabels.waves n) :
    ∑ j ∈ range (2 * N), (-1)^j * f (Real.pi * j / N) = 0 := by
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, φ, rfl⟩ := hf
    rw [← LostLabels.cos_sum_zero (b := 2 * N) (k := k + N) (by omega) (by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega) φ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : φ + j * (2 * Real.pi * ((k + N : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) =
        (k * (Real.pi * j / N) + φ) + j * Real.pi := by
      push_cast
      field_simp
      ring
    rw [e, Real.cos_add_nat_mul_pi]
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf, hg, add_zero]
  | smul t f _ hf =>
    have e (j : ℕ) : (-1)^j * (t • f) (Real.pi * j / N) = t * ((-1)^j * f (Real.pi * j / N)) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [e, ← Finset.mul_sum, hf, mul_zero]

/-- A product of n entries has no frequency above n. -/
theorem product_waves : ∀ {n : ℕ} (x : Fin n → ZMod m),
    (fun θ => ∏ j, circle m θ (x j)) ∈ LostLabels.waves n
  | 0, _ => by simpa using LostLabels.waves_one
  | n+1, x => by
    have h := LostLabels.waves_mul (product_waves (fun j : Fin n => x j.castSucc))
      (1 / m) (1 / m) (2 * Real.pi * (x (Fin.last n)).val / m)
    convert h using 2 with θ
    rw [Fin.prod_univ_castSucc]
    congr 1
    unfold circle
    ring

/-- Alternating signs on the 2h types cancel the average of every product of n < mh entries. -/
theorem alternating_average {n h : ℕ} (hn : n < m * h) (x : Fin n → ZMod m) :
    ∑ j ∈ range (2 * h), (-1)^j * average x (circle m (Real.pi * j / (m * h : ℕ))) = 0 := by
  have hm := m_ne_zero (m := m)
  have hh : (h:ℝ) ≠ 0 := by
    have : h ≠ 0 := by rintro rfl; simp at hn
    exact_mod_cast this
  let f (θ : ℝ) : ℝ := ∏ j, circle m θ (x j)
  have a (θ : ℝ) : average x (circle m θ) = ∑ a ∈ range m, f (θ + 2 * Real.pi * a / m) := by
    rw [← sum_val (fun a => f (θ + 2 * Real.pi * a / m))]
    unfold average
    exact Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun j _ => circle_shift _ _ _
  rw [← alternating_waves hn (product_waves x)]
  -- write the 2mh angles as 2h·a + j with j < 2h and a < m
  have split (g : ℕ → ℝ) (M : ℕ) : ∑ i ∈ range (2 * h * M), g i =
      ∑ a ∈ range M, ∑ j ∈ range (2 * h), g (2 * h * a + j) := by
    induction M with
    | zero => simp
    | succ M ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [show 2 * (m * h) = 2 * h * m by ring, split, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have s : ((-1:ℝ))^(2 * h * b + j) = (-1)^j := by
    rw [pow_add, mul_assoc, pow_mul]
    simp
  rw [s]
  change _ * f _ = _ * f _
  congr 2
  push_cast
  field_simp
  ring

/-- Below the size mh there are two mixtures of h types with equal weights, no type in
common and the same reports. -/
theorem collision (hm : 3 ≤ m) (n h : ℕ) (hn : n < m * h) :
    ∃ p q : Fin h → ZMod m → ℝ,
      (∀ i, p i ∈ simplex m) ∧ (∀ i, q i ∈ simplex m) ∧
      (∀ i j, sameType (p i) (p j) → i = j) ∧ (∀ i j, sameType (q i) (q j) → i = j) ∧
      (∀ i j, ¬ sameType (p i) (q j)) ∧
      ∀ k ≤ n, ∀ x : Fin k → ZMod m,
        ∑ i, 1 / (h : ℝ) * chance x (p i) = ∑ i, 1 / (h : ℝ) * chance x (q i) := by
  have h0 := m_ne_zero (m := m)
  have hh : (h:ℝ) ≠ 0 := by
    have : h ≠ 0 := by rintro rfl; simp at hn
    exact_mod_cast this
  let P (j : ℕ) : ZMod m → ℝ := circle m (Real.pi * j / (m * h : ℕ))
  have hP (j : ℕ) : P j ∈ simplex m := circle_simplex (by omega) _
  have d (i j : ℕ) (hi : i < 2 * h) (hj : j < 2 * h) (e : sameType (P i) (P j)) : i = j := by
    obtain ⟨k, hk⟩ := circle_same hm e
    have hk' : (i:ℝ) = j + 2 * h * k := by
      have hpi := Real.pi_ne_zero
      push_cast at hk
      field_simp at hk
      linarith
    have hz : (i:ℤ) = j + 2 * h * k := by exact_mod_cast hk'
    have k0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith [(by omega : k ≤ -1)]
      · nlinarith [(by omega : 1 ≤ k)]
    rw [k0] at hz
    omega
  refine ⟨fun i => P (2 * i), fun i => P (2 * i + 1), fun i => hP _, fun i => hP _,
    fun i j e => ?_, fun i j e => ?_, fun i j e => ?_, fun k hk x => ?_⟩
  · have := d _ _ (by omega) (by omega) e
    exact Fin.ext (by omega)
  · have := d _ _ (by omega) (by omega) e
    exact Fin.ext (by omega)
  · have := d _ _ (by omega) (by omega) e
    omega
  · have c := alternating_average (hk.trans_lt hn) x
    rw [two_mul, LostLabels.split_sum (fun j => average x (P j)) (Or.inl rfl)] at c
    simp only [chance_eq, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => average x (P (2 * i))) h,
      Fin.sum_univ_eq_sum_range (fun i => average x (P (2 * i + 1))) h, sub_eq_zero.mp c]

/-- For n < mh the two mixtures of the collision have the same reports and are different. -/
theorem size_needed (hm : 3 ≤ m) (n h : ℕ) (hh : 0 < h)
    (H : ∀ μ ν : Measure (ZMod m → ℝ), isMixture μ → isMixture ν → atMost h μ → atMost h ν →
      (∀ x : Fin n → ZMod m, report μ x = report ν x) → sameMixture μ ν) : m * h ≤ n := by
  by_contra! hn
  obtain ⟨p, q, hp, hq, _, _, d, e⟩ := collision hm n h hn
  have pos : ∀ _ : Fin h, 0 < 1 / (h:ℝ) := fun _ => by positivity
  have one : ∑ _ : Fin h, 1 / (h:ℝ) = 1 := by
    have : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    simp [this]
  let M (r : Fin h → ZMod m → ℝ) : Measure (ZMod m → ℝ) := LostLabels.mix (fun _ => 1 / (h:ℝ)) r
  have mM {r : Fin h → ZMod m → ℝ} (hr : ∀ i, r i ∈ simplex m) : isMixture (M r) :=
    LostLabels.mix_mixture pos one hr
  have aM (r : Fin h → ZMod m → ℝ) : atMost h (M r) :=
    ⟨univ.image r, Finset.card_image_le.trans (by simp), LostLabels.mix_ae _ r fun i =>
      ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i), sameType_refl _⟩⟩
  have rM (r : Fin h → ZMod m → ℝ) (x : Fin n → ZMod m) :
      report (M r) x = ∑ i, 1 / (h:ℝ) * chance x (r i) := by
    unfold report
    simp only [M, LostLabels.mix]
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (pos i).le, smul_eq_mul]
    · intro i _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have same := H (M p) (M q) (mM hp) (mM hq) (aM p) (aM q) fun x => by
    rw [rM, rM]
    exact e n le_rfl x
  have k := same {r | sameType (q ⟨0, hh⟩) r} (orbit_measurable _)
    fun a b hab ha => sameType_trans ha hab
  have z : M p {r | sameType (q ⟨0, hh⟩) r} = 0 := by
    have := LostLabels.mix_ae (fun _ => 1 / (h:ℝ)) p (Q := fun r => ¬ sameType (q ⟨0, hh⟩) r)
      fun i hi => d i _ (sameType_symm hi)
    rw [ae_iff] at this
    simpa only [not_not] using this
  rw [z] at k
  simp only [M, LostLabels.mix_apply] at k
  have k0 := (Finset.sum_eq_zero_iff.mp k.symm) ⟨0, hh⟩ (Finset.mem_univ _)
  have : q ⟨0, hh⟩ ∈ {r | sameType (q ⟨0, hh⟩) r} := sameType_refl _
  rw [Set.indicator_of_mem this, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at k0
  exact absurd (pos ⟨0, hh⟩) (not_lt.mpr k0)

theorem bounded_iff (hm : 4 ≤ m) (n h : ℕ) (hh : 0 < h) :
    (∀ μ ν : Measure (ZMod m → ℝ), isMixture μ → isMixture ν → atMost h μ → atMost h ν →
      (∀ x : Fin n → ZMod m, report μ x = report ν x) → sameMixture μ ν) ↔
    m * h ≤ n :=
  ⟨size_needed (by omega) n h hh, fun hn _ _ hμ hν aμ _ e =>
    any_upper (by rwa [max_eq_right hm]) hμ hν aμ e⟩

theorem any_iff (hm : 4 ≤ m) (n h : ℕ) (hh : 0 < h) :
    (∀ μ ν : Measure (ZMod m → ℝ), isMixture μ → isMixture ν → atMost h μ →
      (∀ x : Fin n → ZMod m, report μ x = report ν x) → sameMixture μ ν) ↔
    m * h ≤ n :=
  ⟨fun H => size_needed (by omega) n h hh fun μ ν hμ hν aμ _ e => H μ ν hμ hν aμ e,
    fun hn _ _ hμ hν aμ e => any_upper (by rwa [max_eq_right hm]) hμ hν aμ e⟩

end LostCycle
