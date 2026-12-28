module

public import Review.LostBudgetProof.SmoothLaw

@[expose] public section

/-!
# Replacing the trials of observed reports, on average over the choices
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

omit [Fintype ι] in
/-- Results with equal counts differ by the order of the trials. -/
theorem same_counts {n : ℕ} {x y : Fin n → ι} (h : ∀ i, LostTypes.count x i = LostTypes.count y i) :
    ∃ π : Equiv.Perm (Fin n), ∀ j, x (π j) = y j := by
  have e (i : ι) : Nonempty ({j // y j = i} ≃ {j // x j = i}) := by
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h i).symm
  replace e := fun i => (e i).some
  refine ⟨(Equiv.sigmaFiberEquiv y).symm.trans ((Equiv.sigmaCongrRight fun i => e i).trans
    (Equiv.sigmaFiberEquiv x)), fun j => ?_⟩
  exact (e (y j) ⟨j, rfl⟩).2

/-- Chance that a trial with result i becomes i'. -/
def change (i i' : ι) : ℝ := (if i = i' then 1/2 else 0) + 1/(2*Fintype.card ι)

theorem change_nonneg (i i' : ι) : 0 ≤ change i i' := by
  unfold change; split_ifs <;> positivity

theorem change_rename (σ : Equiv.Perm ι) (i i' : ι) : change (σ i) (σ i') = change i i' := by
  simp [change]

theorem change_total (i : ι) : ∑ i', change i i' = 1 := by
  have m0 : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [change]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  norm_num

/-- Chance that the result x becomes one with report r. -/
def turned {n : ℕ} (x : Fin n → ι) (r : Quotient (reportSetoid G n)) : ℝ :=
  ∑ y : Fin n → ι with alike G r.out y, ∏ j, change (x j) (y j)

theorem turned_nonneg {n : ℕ} (x : Fin n → ι) (r : Quotient (reportSetoid G n)) : 0 ≤ turned x r :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => change_nonneg _ _

theorem class_iff {n : ℕ} (r : Quotient (reportSetoid G n)) (x : Fin n → ι) :
    Quotient.mk (reportSetoid G n) x = r ↔ alike G r.out x :=
  ⟨fun h => Quotient.exact (r.out_eq.trans h.symm), fun h => (Quotient.sound h).symm.trans r.out_eq⟩

theorem turned_total {n : ℕ} (x : Fin n → ι) : ∑ r : Quotient (reportSetoid G n), turned x r = 1 := by
  unfold turned
  simp only [← class_iff]
  rw [Finset.sum_fiberwise (s := univ) (g := fun x : Fin n → ι => Quotient.mk (reportSetoid G n) x)]
  have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset ι)) fun j i => change (x j) i
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [change_total]

theorem turned_alike {n : ℕ} {x x' : Fin n → ι} (h : alike G x x') (r : Quotient (reportSetoid G n)) :
    turned x r = turned x' r := by
  obtain ⟨σ, hσ, e⟩ := h
  obtain ⟨π, hπ⟩ := same_counts (x := x) (y := fun j => σ (x' j)) fun i => by
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [e, count_rename]
  have a : turned x' r = ∑ y : Fin n → ι with alike G r.out y, ∏ j, change (x (π j)) (y j) := by
    unfold turned
    rw [← sum_alike G r.out hσ fun y => ∏ j, change (x (π j)) (y j)]
    exact Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun j _ => by
      rw [hπ, change_rename]
  rw [a]
  unfold turned
  have al (ρ : Equiv.Perm (Fin n)) (y : Fin n → ι) (h : alike G r.out y) : alike G r.out (y ∘ ρ) := by
    obtain ⟨τ, hτ, k⟩ := h
    refine ⟨τ, hτ, fun i => (k i).trans ?_⟩
    simp only [LostTypes.count]
    refine Finset.card_bij' (fun j _ => ρ.symm j) (fun j _ => ρ j) ?_ ?_ ?_ ?_ <;> simp
  refine Finset.sum_nbij' (fun y => y ∘ π) (fun y => y ∘ π.symm) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact al π y hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact al π.symm y hy
  · intro y _; funext j; simp
  · intro y _; funext j; simp
  · intro y _
    exact (Equiv.prod_comp π fun j => change (x j) (y j)).symm

/-- Reports of a type after the replacement of the trials. -/
theorem turned_chance {n : ℕ} (t : Types G) (r' : Quotient (reportSetoid G n)) :
    ∑ r : Quotient (reportSetoid G n), chance G r.out t * turned r.out r' =
      chance G r'.out (smoothT G t) := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  have a : ∑ r : Quotient (reportSetoid G n), chance G r.out (typeOf G p) * turned r.out r' =
      ∑ x : Fin n → ι, (∏ j, p.1 (x j)) * turned x r' := by
    rw [← Finset.sum_fiberwise (s := univ) (g := fun x : Fin n → ι => Quotient.mk (reportSetoid G n) x)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [class_iff]
    change (∑ y : Fin n → ι with alike G r.out y, ∏ j, p.1 (y j)) * _ = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [turned_alike (Finset.mem_filter.mp hy).2]
  rw [a, smoothT_type]
  change _ = ∑ y : Fin n → ι with alike G r'.out y, ∏ j, (smooth p).1 (y j)
  simp only [turned, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← Finset.prod_mul_distrib]
  have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset ι)) fun j i => p.1 i * change i (y j)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [change, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, smooth]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.sum_mul, p.2.2]
  ring

theorem smoothLaw_atoms [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)} [IsProbabilityMeasure μ]
    {S : Finset (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S) (n : ℕ) (r : Quotient (reportSetoid G n)) :
    smoothLaw μ n r = ∑ s ∈ S, μ.real {s} * chance G r.out (smoothT G s) := by
  obtain ⟨f, _, e⟩ := chance_shown G r.out
  have := LostPrinciple.integral_atoms hμ (f.comp ⟨smoothT G, smoothT_continuous⟩)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, e] at this
  exact this

theorem turned_law [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)} [IsProbabilityMeasure μ]
    {S : Finset (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S) (n : ℕ) (r' : Quotient (reportSetoid G n)) :
    ∑ r, law μ n r * turned r.out r' = smoothLaw μ n r' := by
  simp only [smoothLaw_atoms hμ, law_atoms hμ, Finset.sum_mul, ← turned_chance, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Frequencies of the reports after the replacement, averaged over the choices. -/
def turnedFrequency {n N : ℕ} (d : Fin N → Quotient (reportSetoid G n)) (r' : Quotient (reportSetoid G n)) : ℝ :=
  ∑ r, frequency d r * turned r.out r'

/-- The mean discrepancy after a randomisation of the reports. -/
theorem mean_kernel [Nonempty ι] {n : ℕ} (hn : 1 ≤ n) {P : Quotient (reportSetoid G n) → ℝ}
    (P0 : ∀ r, 0 ≤ P r) (P1 : ∑ r, P r = 1)
    {ρ : Quotient (reportSetoid G n) → Quotient (reportSetoid G n) → ℝ} (ρ0 : ∀ r r', 0 ≤ ρ r r')
    (ρ1 : ∀ r, ∑ r', ρ r r' = 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ d : Fin N → Quotient (reportSetoid G n), draws P d *
      discrepancy G n (fun r' => ∑ r, frequency d r * ρ r r') (fun r' => ∑ r, P r * ρ r r') ≤
      184 * Fintype.card ι / √N := by
  have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let κ' (r : Quotient (reportSetoid G n)) (x : Fin n → ι) : ℝ :=
    if alike G r.out x then 1 / ((univ.filter fun x : Fin n → ι => alike G r.out x).card : ℝ) else 0
  have sp (r : Quotient (reportSetoid G n)) :
      (0:ℝ) < (univ.filter fun x : Fin n → ι => alike G r.out x).card := by
    exact_mod_cast size_pos G r.out
  have κ0' (r x) : 0 ≤ κ' r x := by
    simp only [κ']
    split_ifs
    · exact (one_div_pos.mpr (sp r)).le
    · exact le_rfl
  have κ1' (r) : ∑ x, κ' r x = 1 := by
    simp only [κ']
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (sp r).ne'
  let κ (r : Quotient (reportSetoid G n)) (x : Fin n → ι) : ℝ := ∑ r', ρ r r' * κ' r' x
  have κ0 (r x) : 0 ≤ κ r x := Finset.sum_nonneg fun r' _ => mul_nonneg (ρ0 _ _) (κ0' _ _)
  have κ1 (r) : ∑ x, κ r x = 1 := by
    simp only [κ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, κ1', mul_one, ρ1]
  let Q (x : Fin n → ι) : ℝ := ∑ r, P r * κ r x
  have Q0 (x) : 0 ≤ Q x := Finset.sum_nonneg fun r _ => mul_nonneg (P0 r) (κ0 r x)
  have Q1 : ∑ x, Q x = 1 := by
    simp only [Q]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, κ1, mul_one, P1]
  -- the share of the results above a threshold after the randomisation
  let g (j : ℕ) (a : Fin (j+1) → ι → Fin (n+1)) (r : Quotient (reportSetoid G n)) : ℝ :=
    ∑ r', ρ r r' * above' G r' (j+1) a
  have level (j : ℕ) : ∑ d : Fin N → Quotient (reportSetoid G n), draws P d *
      (⨆ a : Fin (j+1) → ι → Fin (n+1), |error P (g j a) d|) ≤
        92 * ((j+1) * Fintype.card ι) / √N := by
    have ab' (a : Fin (j+1) → ι → Fin (n+1)) (r) : above' G r (j+1) a = ∑ x, κ' r x *
        (if ∀ c : Fin (j+1) × ι, (a c.1 c.2 : ℕ) ≤ table (j+1) x c.1 c.2 then 1 else 0) := by
      simp only [above', κ', mul_ite, mul_one, mul_zero, ← ite_and, Prod.forall]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 3
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    have ab (a : Fin (j+1) → ι → Fin (n+1)) : g j a = fun r => ∑ x, κ r x *
        (if ∀ c : Fin (j+1) × ι, (a c.1 c.2 : ℕ) ≤ table (j+1) x c.1 c.2 then 1 else 0) := by
      funext r
      simp only [g, ab', κ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [ab]
    refine (coarse_error P0 κ0 κ1 (fun (a : Fin (j+1) → ι → Fin (n+1)) x =>
      if ∀ c : Fin (j+1) × ι, (a c.1 c.2 : ℕ) ≤ table (j+1) x c.1 c.2 then (1:ℝ) else 0)).trans ?_
    refine (orthants Q0 Q1 (C := Fin (j+1) × ι) (fun x c => table (j+1) x c.1 c.2)
      (fun (a : Fin (j+1) → ι → Fin (n+1)) c => (a c.1 c.2 : ℕ)) hN).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    rfl
  have eq (d : Fin N → Quotient (reportSetoid G n)) :
      discrepancy G n (fun r' => ∑ r, frequency d r * ρ r r') (fun r' => ∑ r, P r * ρ r r') =
        ⨆ j : Fin n, (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1), |error P (g j a) d| := by
    have sw (p : Quotient (reportSetoid G n) → ℝ) (j : Fin n) (a : Fin (j.val+1) → ι → Fin (n+1)) :
        ∑ r', (∑ r, p r * ρ r r') * above' G r' (j.val+1) a = ∑ r, p r * g j a r := by
      simp only [g, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [discrepancy, sw]
    simp only [frequency_sum, error]
  have nn (d : Fin N → Quotient (reportSetoid G n)) (j : Fin n) :
      0 ≤ (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1), |error P (g j a) d| :=
    mul_nonneg (by positivity) (sup_nonneg _)
  calc _ ≤ ∑ d : Fin N → Quotient (reportSetoid G n), draws P d * ∑ j : Fin n,
        ((1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1), |error P (g j a) d|) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (draws_nonneg P0 d)
        rw [eq]
        exact ciSup_le fun j => Finset.single_le_sum (fun j _ => nn d j) (Finset.mem_univ j)
    _ = ∑ j : Fin n, (1/2:ℝ)^(j.val+1) * ∑ d : Fin N → Quotient (reportSetoid G n), draws P d *
          ⨆ a : Fin (j.val+1) → ι → Fin (n+1), |error P (g j a) d| := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j : Fin n, (1/2:ℝ)^(j.val+1) * (92 * ((j.val+1) * Fintype.card ι) / √N) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (level j) (by positivity)
    _ = 92 * Fintype.card ι / √N * ∑ j ∈ range n, (1/2:ℝ)^(j+1) * (j+1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^(j+1) * (j+1)) n, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 92 * Fintype.card ι / √N * 2 :=
        mul_le_mul_of_nonneg_left (half_sums n) (by positivity)
    _ = _ := by ring

theorem mean_turned [Nonempty ι] [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)}
    [IsProbabilityMeasure μ] {S : Finset (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ} (hn : 1 ≤ n) {N : ℕ}
    (hN : 1 ≤ N) : ∑ d : Fin N → Quotient (reportSetoid G n), (∏ i, law μ n (d i)) *
      discrepancy G n (turnedFrequency d) (smoothLaw μ n) ≤ 184 * Fintype.card ι / √N := by
  have := mean_kernel (G := G) hn (P := law μ n) (fun r => report_nonneg μ r.out) (report_total n μ)
    (ρ := fun r r' => turned r.out r') (fun r r' => turned_nonneg _ _) (fun r => turned_total _) hN
  simp only [turned_law hμ] at this
  exact this

end LostBudget
