module

public import Review.LostFitProof.Prob
public import Review.LostFitProof.Numbers

@[expose] public section

/-!
# The expected error of the fit
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostFit
open LostSample LostTypes LostRisk LostStable LostMove

section general
variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} [MeasurableSingletonClass (Types G)]
  {μ : Measure (Types G)} [IsProbabilityMeasure μ] {T : Finset (Types G)} {n : ℕ}

/-- Expected value for types and reports drawn together. -/
def mean (μ : Measure (Types G)) (T : Finset (Types G)) (n : ℕ) {N : ℕ}
    (F : (Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) → ℝ) : ℝ :=
  ∑ x, draws (joint μ T n) x * F x

omit [MeasurableSingletonClass (Types G)] [IsProbabilityMeasure μ]

theorem mean_mono {N : ℕ} {F F' : (Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) → ℝ}
    (h : ∀ x, F x ≤ F' x) : mean μ T n F ≤ mean μ T n F' :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (draws_nonneg (joint_nonneg μ T n) x)

theorem mean_add {N : ℕ} (F F' : (Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) → ℝ) :
    mean μ T n (fun x => F x + F' x) = mean μ T n F + mean μ T n F' := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul {N : ℕ} (a : ℝ) (F : (Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) → ℝ) :
    mean μ T n (fun x => a * F x) = a * mean μ T n F := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem mean_sum {N : ℕ} {I : Type*} (s : Finset I)
    (F : I → (Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) → ℝ) :
    mean μ T n (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, mean μ T n (F i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

variable [MeasurableSingletonClass (Types G)] [IsProbabilityMeasure μ]

theorem mean_const (hn : 1 ≤ n) (hμ : ∀ᵐ x ∂μ, x ∈ T) (N : ℕ) (a : ℝ) :
    mean μ T n (N := N) (fun _ => a) = a := by
  simp only [mean]
  rw [← Finset.sum_mul, draws_total (joint_total hn hμ), one_mul]

/-- Pointwise bounds for the error bound its mean. -/
theorem mean_error (hμ : ∀ᵐ x ∂μ, x ∈ T) {N : ℕ} (hN : 1 ≤ N)
    (q : (Fin N → Quotient (reportSetoid G n)) → Fin N → Types G)
    {Ψ : (Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) → ℝ} (Ψ0 : ∀ x, 0 ≤ Ψ x)
    (h : ∀ x, wasserstein G (equal (q (given x))) μ ≤ ENNReal.ofReal (Ψ x)) :
    ∑ d : Fin N → Quotient (reportSetoid G n),
      ENNReal.ofReal (∏ j, law μ n (d j)) * wasserstein G (equal (q d)) μ ≤
        ENNReal.ofReal (mean μ T n Ψ) := by
  have fin (d) : wasserstein G (equal (q d)) μ ≠ ⊤ := by
    have := equal_prob hN (q d)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wasserstein_atoms hμ
      (equal_mem (S := univ.image (q d)) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
      fun a _ b _ => typeDist_le_one a b)
  have L0 (d : Fin N → Quotient (reportSetoid G n)) : 0 ≤ ∏ j, law μ n (d j) :=
    Finset.prod_nonneg fun _ _ => report_nonneg _ _
  have e : ∑ d : Fin N → Quotient (reportSetoid G n),
      ENNReal.ofReal (∏ j, law μ n (d j)) * wasserstein G (equal (q d)) μ =
      ENNReal.ofReal (∑ d : Fin N → Quotient (reportSetoid G n),
        (∏ j, law μ n (d j)) * (wasserstein G (equal (q d)) μ).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun d _ => mul_nonneg (L0 d) ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun d _ => by
      rw [ENNReal.ofReal_mul (L0 d), ENNReal.ofReal_toReal (fin d)]
  rw [e, ← mean_given hμ]
  exact ENNReal.ofReal_le_ofReal (mean_mono fun x => ENNReal.toReal_le_of_le_ofReal (Ψ0 x) (h x))

/-- With one type the weights have no error. -/
theorem weights_one {N : ℕ} (hN : 1 ≤ N) (hμ : ∀ᵐ x ∂μ, x ∈ T) (cT : T.card ≤ 1) {p : Fin N → Types G}
    (hp : ∀ i, p i ∈ T) : ∑ s ∈ T, |(equal p).real {s} - μ.real {s}| = 0 := by
  have := equal_prob hN p
  have tot {ν : Measure (Types G)} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ T) (s) (hs : s ∈ T) :
      ν.real {s} = 1 := by
    have := LostPrinciple.integral_atoms hν 1
    have e : T = {s} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hs, fun x hx => Finset.card_le_one.mp cT x hx s hs⟩
    rw [e] at this
    simpa using this.symm
  exact Finset.sum_eq_zero fun s hs => by rw [tot (equal_mem hp) s hs, tot hμ s hs, sub_self, abs_zero]

end general

variable {ι κ : Type*} [Fintype ι]

/-- Mean and tail of the discrepancy, as proved in the lemma on frequencies. -/
def Controlled (G : Subgroup (Equiv.Perm ι)) (C₀ : ℝ) : Prop := ∀ (n N : ℕ), 1 ≤ n → 1 ≤ N →
    ∀ (μ : Measure (Types G)), IsProbabilityMeasure μ →
    ∑ d : Fin N → Quotient (reportSetoid G n),
      (∏ i, law μ n (d i)) * discrepancy _ n (frequency d) (law μ n) ≤ C₀ / √N ∧
    ∀ t : ℝ, 0 < t →
      ∑ d : Fin N → Quotient (reportSetoid G n),
        (∏ i, law μ n (d i)) * (if C₀/√N + t < discrepancy _ n (frequency d) (law μ n) then 1 else 0) ≤
          Real.exp (-2 * N * t^2)

/-- Bound for the probability of untypical observations, times N^3. -/
def rare (m h C₀ : ℝ) : ℝ :=
  2*m*(Nat.factorial 16 : ℝ) + Real.exp (9/8+3*C₀) + 2*h*Real.exp (9/8*h^2)

section
variable {G : Subgroup (Equiv.Perm ι)} [MeasurableSingletonClass (Types G)]

/-- How many kinds of untypical events occur. -/
def oddities {n N : ℕ} (hn : 1 ≤ n) (μ : Measure (Types G)) (T : Finset (Types G)) (h : ℕ)
    (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) : ℝ :=
  (∑ i, if 1/√n * (N:ℝ)^(1/8:ℝ) < typeDist G (seen G hn (given x i)) (types x i) then 1 else 0) +
  (if threshold N/2 < discrepancy _ n (frequency (given x)) (law μ n) then 1 else 0) +
  ∑ s ∈ T, if threshold N/(2*h) < |(equal (types x)).real {s} - μ.real {s}| then 1 else 0

theorem oddities_mean {C₀ : ℝ} (ctl : Controlled G C₀) {h : ℕ} (hh : 1 ≤ h) {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) {μ : Measure (Types G)} [IsProbabilityMeasure μ] {T : Finset (Types G)}
    (cT : T.card ≤ h) (hμ : ∀ᵐ x ∂μ, x ∈ T) :
    mean μ T n (oddities (N := N) hn μ T h) ≤ rare (Fintype.card ι) h C₀ / (N:ℝ)^3 := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have hN0 : (0:ℝ) < √N := Real.sqrt_pos.mpr N0
  have t0 := threshold_pos hN
  have l0 := log_nonneg hN
  have ρ0 : 0 < 1/√(n:ℝ) * (N:ℝ)^(1/8:ℝ) := by positivity
  unfold oddities
  rw [mean_add, mean_add, mean_sum]
  have a1 : ∑ i : Fin N, mean μ T n (fun x => if 1/√n * (N:ℝ)^(1/8:ℝ) <
      typeDist G (seen G hn (given x i)) (types x i) then 1 else 0) ≤
        2*Fintype.card ι*(Nat.factorial 16 : ℝ) / (N:ℝ)^3 := by
    refine (Finset.sum_le_sum fun i _ => places_far hn hμ i ρ0).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : -2*(n:ℝ)*(1/√(n:ℝ) * (N:ℝ)^(1/8:ℝ))^2 = -2*((N:ℝ)^(1/8:ℝ))^2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt n0.le]
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left (quarter hN) (by positivity : (0:ℝ) ≤ 2*Fintype.card ι)
    calc _ = 2*(Fintype.card ι:ℝ) * (N * Real.exp (-2*((N:ℝ)^(1/8:ℝ))^2)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have a2 : mean μ T n (N := N) (fun x => if threshold N/2 <
      discrepancy _ n (frequency (given x)) (law μ n) then 1 else 0) ≤ Real.exp (9/8+3*C₀) / (N:ℝ)^3 := by
    have g := gauss_tail hN C₀
    rcases le_or_gt (Real.log (2*N)) C₀ with le | lt
    · refine (mean_mono fun x => ?_).trans ((mean_const hn hμ N 1).le.trans (g.2 le))
      split_ifs <;> norm_num
    · have c := (ctl n N hn hN μ inferInstance).2 ((Real.log (2*N) - C₀)/√N) (div_pos (by linarith) hN0)
      have e1 : C₀/√N + (Real.log (2*N) - C₀)/√N = threshold N/2 := by
        rw [threshold]; field_simp; ring
      have e2 : -2*(N:ℝ)*((Real.log (2*N) - C₀)/√N)^2 = -2*(Real.log (2*N) - C₀)^2 := by
        rw [div_pow, Real.sq_sqrt N0.le]; field_simp
      rw [e1, e2, ← mean_given hμ] at c
      exact c.trans g.1
  have a3 : mean μ T n (N := N) (fun x => ∑ s ∈ T, if threshold N/(2*h) <
      |(equal (types x)).real {s} - μ.real {s}| then 1 else 0) ≤ 2*h*Real.exp (9/8*h^2) / (N:ℝ)^3 := by
    refine (weights_tail hn hμ hN (by positivity)).trans ?_
    have e : -2*(N:ℝ)*(threshold N/(2*h))^2 = -2*(Real.log (2*N)/h)^2 := by
      rw [threshold, div_pow, div_pow, mul_pow, div_pow, Real.sq_sqrt N0.le]; field_simp
    rw [e]
    have c : (T.card:ℝ) ≤ h := by exact_mod_cast cT
    calc _ ≤ (h:ℝ) * (2 * (Real.exp (9/8*h^2) / (N:ℝ)^3)) :=
          mul_le_mul c (by linarith [gauss_small hN h0]) (by positivity) h0.le
      _ = _ := by ring
  rw [rare, add_div, add_div]
  exact add_le_add (add_le_add a1 a2) a3

theorem typical {n N h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) (hN : 1 ≤ N) {μ : Measure (Types G)}
    [IsProbabilityMeasure μ] {T : Finset (Types G)} (cT : T.card ≤ h) (hμ : ∀ᵐ x ∂μ, x ∈ T)
    (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) :
    0 ≤ oddities hn μ T h x ∧
    misfit (given x) (types x) ≤ discrepancy _ n (frequency (given x)) (law μ n) +
      ∑ s ∈ T, |(equal (types x)).real {s} - μ.real {s}| ∧
    (1 ≤ oddities hn μ T h x ∨
      (∀ i, typeDist G (seen G hn (given x i)) (types x i) ≤ 1/√n * (N:ℝ)^(1/8:ℝ)) ∧
        misfit (given x) (types x) ≤ threshold N) := by
  have := equal_prob hN (types x)
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have t0 := threshold_pos hN
  have m : misfit (given x) (types x) ≤ discrepancy _ n (frequency (given x)) (law μ n) +
      ∑ s ∈ T, |(equal (types x)).real {s} - μ.real {s}| := by
    refine (disc_triangle hn _ _ (law μ n)).trans (add_le_add le_rfl ?_)
    rw [disc_comm]
    exact disc_weights hn (equal_mem fun i => (x i).1.2) hμ
  have n1 : ∀ i ∈ (univ : Finset (Fin N)), (0:ℝ) ≤ if 1/√n * (N:ℝ)^(1/8:ℝ) <
      typeDist G (seen G hn (given x i)) (types x i) then 1 else 0 := fun i _ => by split_ifs <;> norm_num
  have n2 : (0:ℝ) ≤ if threshold N/2 < discrepancy _ n (frequency (given x)) (law μ n) then 1 else 0 := by
    split_ifs <;> norm_num
  have n3 : ∀ s ∈ T, (0:ℝ) ≤ if threshold N/(2*h) < |(equal (types x)).real {s} - μ.real {s}|
      then 1 else 0 := fun i _ => by split_ifs <;> norm_num
  have s1 := Finset.sum_nonneg n1
  have s3 := Finset.sum_nonneg n3
  refine ⟨by unfold oddities; linarith, m, ?_⟩
  by_contra! H
  obtain ⟨lt, H⟩ := H
  unfold oddities at lt
  refine absurd (H fun i => ?_) (not_lt.mpr ?_)
  · by_contra! k
    have := Finset.single_le_sum n1 (Finset.mem_univ i)
    rw [ite_eq_left k] at this
    linarith
  · have b2 : discrepancy _ n (frequency (given x)) (law μ n) ≤ threshold N/2 := by
      by_contra! k
      rw [ite_eq_left k] at lt
      linarith
    have b3 : ∑ s ∈ T, |(equal (types x)).real {s} - μ.real {s}| ≤ threshold N/2 := by
      calc _ ≤ ∑ _s ∈ T, threshold N/(2*h) := by
            refine Finset.sum_le_sum fun s hs => ?_
            by_contra! k
            have := Finset.single_le_sum n3 hs
            rw [ite_eq_left k] at this
            linarith
        _ = T.card * (threshold N/(2*h)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ h * (threshold N/(2*h)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast cT) (by positivity)
        _ = _ := by field_simp
    linarith

end

end LostFit
