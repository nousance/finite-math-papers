module

public import Review.LostFitProof.Seen
public import Review.LostMoveProof.Final

@[expose] public section

/-!
# Fitting types close to the observed proportions
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostFit
open LostSample LostTypes LostRisk LostStable LostMove

/-- A choice that first makes V least and then J nearly least. -/
theorem exists_fit {Q : Type*} (Good : Q → Prop) (V : Q → ℕ) (J : Q → ℝ) (J0 : ∀ q, 0 ≤ J q) {q₀ : Q}
    (h₀ : Good q₀) (t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q, Good q ∧ ∀ p, Good p → J p ≤ t →
      V q ≤ V p ∧ J q ≤ t ∧ (V q = V p → J q ≤ J p + ε) := by
  by_cases H : ∃ k, ∃ p, Good p ∧ J p ≤ t ∧ V p = k
  · obtain ⟨p, gp, tp, vp⟩ := Nat.find_spec H
    set k := Nat.find H with hk
    let T : Set ℝ := {y | ∃ q, Good q ∧ J q ≤ t ∧ V q = k ∧ y = J q}
    have ne : T.Nonempty := ⟨_, p, gp, tp, vp, rfl⟩
    have bd : BddBelow T := ⟨0, by rintro _ ⟨q, _, _, _, rfl⟩; exact J0 q⟩
    obtain ⟨_, ⟨q, gq, tq, vq, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf T) hε)
    refine ⟨q, gq, fun p gp tp => ⟨?_, tq, fun e => ?_⟩⟩
    · rw [vq]
      exact Nat.find_min' H ⟨p, gp, tp, rfl⟩
    · have := csInf_le bd ⟨p, gp, tp, e.symm.trans vq, rfl⟩
      linarith
  · push Not at H
    exact ⟨q₀, h₀, fun p gp tp => absurd rfl (H (V p) p gp tp)⟩

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

theorem disc_triangle {n : ℕ} (hn : 1 ≤ n) (p q r : Quotient (reportSetoid G n) → ℝ) :
    discrepancy G n p q ≤ discrepancy G n p r + discrepancy G n r q := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ciSup_le fun j => ?_
  have h1 := LostSample.le_sup (fun j : Fin n => (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
    |∑ x, p x * above' G x (j.val+1) a - ∑ x, r x * above' G x (j.val+1) a|) j
  have h2 := LostSample.le_sup (fun j : Fin n => (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
    |∑ x, r x * above' G x (j.val+1) a - ∑ x, q x * above' G x (j.val+1) a|) j
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (ciSup_le fun a => ?_) (by positivity)
  refine (abs_sub_le _ (∑ x, r x * above' G x (j.val+1) a) _).trans (add_le_add ?_ ?_)
  · exact LostSample.le_sup (fun a : Fin (j.val+1) → ι → Fin (n+1) =>
      |∑ x, p x * above' G x (j.val+1) a - ∑ x, r x * above' G x (j.val+1) a|) a
  · exact LostSample.le_sup (fun a : Fin (j.val+1) → ι → Fin (n+1) =>
      |∑ x, r x * above' G x (j.val+1) a - ∑ x, q x * above' G x (j.val+1) a|) a

theorem law_atoms [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)} [IsProbabilityMeasure μ]
    {S : Finset (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S) (n : ℕ) (r : Quotient (reportSetoid G n)) :
    law μ n r = ∑ s ∈ S, μ.real {s} * chance G r.out s := by
  obtain ⟨f, _, e⟩ := chance_shown G r.out
  have := LostPrinciple.integral_atoms hμ f
  simp only [e] at this
  exact this

/-- The discrepancy is at most the distance of the weights. -/
theorem disc_weights [MeasurableSingletonClass (Types G)] {n : ℕ} (hn : 1 ≤ n) {μ ν : Measure (Types G)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Finset (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (hν : ∀ᵐ x ∂ν, x ∈ S) :
    discrepancy G n (law μ n) (law ν n) ≤ ∑ s ∈ S, |μ.real {s} - ν.real {s}| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have B0 : 0 ≤ ∑ s ∈ S, |μ.real {s} - ν.real {s}| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ciSup_le fun j => ?_
  have p1 : (1/2:ℝ)^(j.val+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have a : (⨆ a : Fin (j.val+1) → ι → Fin (n+1), |∑ x, law μ n x * above' G x (j.val+1) a -
      ∑ x, law ν n x * above' G x (j.val+1) a|) ≤ ∑ s ∈ S, |μ.real {s} - ν.real {s}| := by
    refine ciSup_le fun a => ?_
    have e : ∑ x, law μ n x * above' G x (j.val+1) a - ∑ x, law ν n x * above' G x (j.val+1) a =
        ∑ s ∈ S, (μ.real {s} - ν.real {s}) * ∑ x, chance G x.out s * above' G x (j.val+1) a := by
      simp only [law_atoms hμ, law_atoms hν, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
      simp only [mul_assoc]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (chance_nonneg _ _) (above_mem _ _ _).1)]
    refine (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (chance_nonneg _ _)
      (above_mem _ _ _).2).trans ?_
    rw [chance_total hn s]
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans (mul_le_of_le_one_left B0 p1)

/-- The law that gives equal weight to N types. -/
def equal {N : ℕ} (q : Fin N → Types G) : Measure (Types G) :=
  ∑ i, ENNReal.ofReal (1/N) • Measure.dirac (q i)

theorem equal_prob {N : ℕ} (hN : 1 ≤ N) (q : Fin N → Types G) : IsProbabilityMeasure (equal q) := by
  refine ⟨?_⟩
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [equal, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel N0, ENNReal.ofReal_one]

theorem equal_real [MeasurableSingletonClass (Types G)] {N : ℕ} (q : Fin N → Types G) (x : Types G) :
    (equal q).real {x} = frequency q x := by
  simp only [equal, Measure.real, sum_apply, smul_apply, smul_eq_mul, frequency]
  have e (i : Fin N) : ENNReal.ofReal (1/N) * Measure.dirac (q i) {x} =
      ENNReal.ofReal (if q i = x then 1/N else 0) := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases h : q i = x <;> simp [h]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> positivity, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one_div]

theorem equal_mem [MeasurableSingletonClass (Types G)] {N : ℕ} {q : Fin N → Types G}
    {S : Finset (Types G)} (h : ∀ i, q i ∈ S) : ∀ᵐ x ∂equal q, x ∈ S := by
  rw [ae_iff]
  change equal q ((S : Set (Types G))ᶜ) = 0
  simp only [equal, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.dirac_apply' _ (Finset.measurableSet S).compl, Set.indicator_of_notMem (by simpa using h i),
    mul_zero]

theorem frequency_mass {N : ℕ} (q : Fin N → Types G) (A : Finset (Types G)) :
    ∑ a ∈ A, frequency q a = ((univ.filter fun i => q i ∈ A).card : ℝ) / N := by
  simp only [frequency]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  rw [Finset.card_eq_sum_card_fiberwise (f := q) (t := A) (s := univ.filter fun i => q i ∈ A)
    fun i hi => by simpa using hi]
  refine Finset.sum_congr rfl fun a ha => congrArg _ ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ ha, h⟩, fun h => h.2⟩

/-- From mass differences across gaps to the Wasserstein distance, when both lists of types are close
to each other in every place. -/
theorem fit_close [MeasurableSingletonClass (Types G)] {n N E : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (E0 : 0 < E)
    {S : Finset (Types G)} {q p : Fin N → Types G} (hq : ∀ i, q i ∈ S) (hp : ∀ i, p i ∈ S)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (near : ∀ i, typeDist G (q i) (p i) ≤ 2*ρ)
    {μ : Measure (Types G)} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ S) {C D Z : ℝ} (C0 : 0 ≤ C)
    (D0 : 0 ≤ D) (Z0 : 0 ≤ Z)
    (mass : ∀ A ⊆ S, ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ a ∈ A, ∀ x ∈ S \ A, s ≤ short n a x) →
      |∑ a ∈ A, ((equal q).real {a} - (equal p).real {a})| ≤ C * D / s^E)
    (big : ∀ A ⊆ S, (∀ a ∈ A, ∀ x ∈ S \ A, 1 ≤ short n a x) →
      |∑ a ∈ A, ((equal q).real {a} - (equal p).real {a})| ≤ Z) :
    wasserstein G (equal q) μ ≤ ENNReal.ofReal (K S.card *
      (∑ s ∈ S, |(equal p).real {s} - μ.real {s}| + 2*ρ*Z + 1/√n * ((1+C) * D^(1/(E:ℝ))))) := by
  have := equal_prob hN q
  have := equal_prob hN p
  have n0 : (0:ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  set θ := D^(1/(E:ℝ)) with hθ
  have θ0 : 0 ≤ θ := Real.rpow_nonneg D0 _
  have θE : θ^E = D := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul D0, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  set B := ∑ s ∈ S, |(equal p).real {s} - μ.real {s}| with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Y0 : 0 ≤ 1/√n * ((1+C) * θ) := by positivity
  have R0 : 0 ≤ 2*ρ*Z := by positivity
  have tot {ν : Measure (Types G)} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ S) :
      ∑ x ∈ S, ν.real {x} = 1 := by
    have := LostPrinciple.integral_atoms hν 1
    simpa using this.symm
  obtain ⟨π, plan, cost⟩ := exists_plan typeDist_nonneg typeDist_self typeDist_comm typeDist_triangle S.card
    S rfl (fun x => (equal q).real {x}) (fun x => μ.real {x}) (B + 2*ρ*Z + 1/√n * ((1+C) * θ))
    (by positivity) (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    ((tot (equal_mem hq)).trans (tot hμ).symm) (by
      intro A hA ⟨a₀, ha₀⟩ ⟨x₀, hx₀⟩ s s0 cross
      have s1 : s ≤ 1 := (cross a₀ ha₀ x₀ hx₀).trans (typeDist_le_one _ _)
      have split : ∑ a ∈ A, ((equal q).real {a} - μ.real {a}) =
          ∑ a ∈ A, ((equal q).real {a} - (equal p).real {a}) +
          ∑ a ∈ A, ((equal p).real {a} - μ.real {a}) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [split]
      have b1 : |∑ a ∈ A, ((equal p).real {a} - μ.real {a})| ≤ B :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => abs_nonneg _)
      have b2 : s * |∑ a ∈ A, ((equal p).real {a} - μ.real {a})| ≤ B :=
        (mul_le_of_le_one_left (abs_nonneg _) s1).trans b1
      set W := |∑ a ∈ A, ((equal q).real {a} - (equal p).real {a})| with hW
      have main : s * W ≤ 2*ρ*Z + 1/√n * ((1+C) * θ) := by
        have q1 : ∑ a ∈ A, (equal q).real {a} ≤ 1 := by
          rw [← tot (equal_mem hq)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => measureReal_nonneg
        have p1 : ∑ a ∈ A, (equal p).real {a} ≤ 1 := by
          rw [← tot (equal_mem hp)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => measureReal_nonneg
        have q0 : 0 ≤ ∑ a ∈ A, (equal q).real {a} := Finset.sum_nonneg fun _ _ => measureReal_nonneg
        have p0 : 0 ≤ ∑ a ∈ A, (equal p).real {a} := Finset.sum_nonneg fun _ _ => measureReal_nonneg
        have W1 : W ≤ 1 := by
          rw [hW, Finset.sum_sub_distrib, abs_le]
          constructor <;> linarith
        have W0 : 0 ≤ W := abs_nonneg _
        by_cases far : 2*ρ < s
        · -- no place changes sides
          have : W = 0 := by
            rw [hW, Finset.sum_sub_distrib]
            simp only [equal_real]
            rw [frequency_mass, frequency_mass]
            have : (univ.filter fun i => q i ∈ A) = univ.filter fun i => p i ∈ A := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro h
                by_contra k
                have := cross _ h _ (Finset.mem_sdiff.mpr ⟨hp i, k⟩)
                linarith [near i]
              · intro h
                by_contra k
                have := cross _ h _ (Finset.mem_sdiff.mpr ⟨hq i, k⟩)
                rw [typeDist_comm] at this
                linarith [near i]
            rw [this, sub_self, abs_zero]
          rw [this, mul_zero]
          positivity
        push Not at far
        by_cases one : 1 ≤ √n * s
        · have := big A hA fun a ha x hx => le_min le_rfl
            (one.trans (mul_le_mul_of_nonneg_left (cross a ha x hx) n0.le))
          have := mul_le_mul far this W0 (by positivity)
          linarith
        push Not at one
        set σ := √n * s with hσ
        have es : s = 1/√n * σ := by rw [hσ]; field_simp
        have σ0 : 0 ≤ σ := by positivity
        suffices σ * W ≤ (1+C) * θ by
          rw [es, mul_assoc]
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1/√(n:ℝ))
          linarith
        rcases le_or_gt σ θ with le | lt
        · calc _ ≤ θ * 1 := mul_le_mul le W1 W0 θ0
            _ ≤ _ := by nlinarith [mul_nonneg C0 θ0]
        have sp : 0 < σ := θ0.trans_lt lt
        have b3 := mass A hA σ sp one.le fun a ha x hx => le_min one.le
          (mul_le_mul_of_nonneg_left (cross a ha x hx) n0.le)
        rw [← θE] at b3
        have b4 : σ * (θ^E/σ^E) ≤ θ := by
          obtain ⟨l, rfl⟩ : ∃ l, E = l+1 := ⟨E-1, by omega⟩
          rw [pow_succ, pow_succ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          have := pow_le_pow_left₀ θ0 lt.le l
          calc σ * (θ^l * θ) = θ^l * (σ*θ) := by ring
            _ ≤ σ^l * (σ*θ) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = _ := by ring
        calc _ ≤ σ * (C * θ^E / σ^E) := mul_le_mul_of_nonneg_left b3 σ0
          _ = C * (σ * (θ^E/σ^E)) := by ring
          _ ≤ C * θ := mul_le_mul_of_nonneg_left b4 C0
          _ ≤ _ := by linarith
      calc _ ≤ s * (W + |∑ a ∈ A, ((equal p).real {a} - μ.real {a})|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) s0
        _ ≤ _ := by rw [mul_add]; linarith)
  exact (wasserstein_le (equal_mem hq) hμ plan).trans (ENNReal.ofReal_le_ofReal cost)

end LostFit
