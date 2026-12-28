module

public import Review.LostTypicalProof.Four

@[expose] public section

/-!
# Both sizes for four types have positive probability
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

/-- The law has a positive density: some slot can be left out so that the law of the other
coordinates and volume on their range have the same null sets. -/
def positiveDensity {ι : Type*} [Fintype ι] (P : Measure (Simplex ι)) : Prop :=
  ∃ i₀ : ι, (P.map fun p (i : {i : ι // i ≠ i₀}) => p.1 i) ≪ volume ∧
    volume.restrict (Set.range fun (p : Simplex ι) (i : {i : ι // i ≠ i₀}) => p.1 i) ≪
      P.map fun p (i : {i : ι // i ≠ i₀}) => p.1 i

theorem positiveDensity.density {ι : Type*} [Fintype ι] {P : Measure (Simplex ι)}
    (h : positiveDensity P) : hasDensity P := h.imp fun _ h => h.1

theorem positive_nbhd {ι : Type*} [Fintype ι] {P : Measure (Simplex ι)} (hP : positiveDensity P)
    (q : Simplex ι) (pos : ∀ i, 0 < q.1 i) {U : Set (Simplex ι)} (hU : U ∈ 𝓝 q) : P U ≠ 0 := by
  obtain ⟨i₀, _, hP⟩ := hP
  let J := {i : ι // i ≠ i₀}
  let ψ : Simplex ι → J → ℝ := fun p i => p.1 i
  have mψ : Measurable ψ := by
    refine Continuous.measurable ?_
    exact continuous_pi fun i => (continuous_apply i.1).comp (coe_continuous (ι := ι))
  let χ : (J → ℝ) → ι → ℝ := fun y i => if k : i = i₀ then 1 - ∑ j, y j else y ⟨i, k⟩
  have cχ : Continuous χ := by
    refine continuous_pi fun i => ?_
    by_cases k : i = i₀
    · simp only [χ, k, dif_pos]; fun_prop
    · simp only [χ, k, dif_neg, not_false_eq_true]; fun_prop
  have sub_sum (f : ι → ℝ) : ∑ j : J, f j = ∑ i ∈ univ.erase i₀, f i :=
    (Finset.sum_subtype (univ.erase i₀) (by simp) f).symm
  have χψ (p : Simplex ι) : χ (ψ p) = p.1 := by
    funext i
    by_cases k : i = i₀
    · subst k
      have := p.2.2
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at this
      simp only [χ, dif_pos, ψ]
      rw [sub_sum p.1]; linarith
    · simp [χ, k, ψ]
  have sumχ (y : J → ℝ) : ∑ i, χ y i = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), ← sub_sum (χ y)]
    have : ∑ j : J, χ y j = ∑ j, y j := Finset.sum_congr rfl fun j _ => by simp [χ, j.2]
    rw [this]; simp [χ]
  obtain ⟨W, hW, WU⟩ := mem_nhds_induced (fun p : Simplex ι => p.1) q U |>.mp hU
  let T : Set (J → ℝ) := χ ⁻¹' ({x | ∀ i, 0 < x i} ∩ interior W)
  have oT : IsOpen T := by
    refine (IsOpen.inter ?_ isOpen_interior).preimage cχ
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have qT : ψ q ∈ T := by
    have k : q.1 ∈ {x : ι → ℝ | ∀ i, 0 < x i} ∩ interior W := ⟨pos, mem_interior_iff_mem_nhds.mpr hW⟩
    rw [← χψ q] at k
    exact k
  have TR : T ⊆ Set.range ψ := fun y hy =>
    ⟨⟨χ y, fun i => (hy.1 i).le, sumχ y⟩, funext fun j => by simp [ψ, χ, j.2]⟩
  intro z
  have h1 : (P.map ψ) T = 0 := by
    rw [Measure.map_apply mψ oT.measurableSet]
    refine measure_mono_null (fun p hp => WU ?_) z
    have : χ (ψ p) ∈ interior W := hp.2
    rw [χψ] at this
    exact interior_subset (s := W) this
  have h2 := hP h1
  rw [Measure.restrict_apply oT.measurableSet, Set.inter_eq_left.mpr TR] at h2
  exact (oT.measure_pos volume ⟨_, qT⟩).ne' h2

theorem positive_open {ι : Type*} [Fintype ι] {P : Measure (Simplex ι)} [IsProbabilityMeasure P]
    (hP : positiveDensity P) {h : ℕ} (q : Fin h → Simplex ι) (pos : ∀ j i, 0 < (q j).1 i)
    {O : Set (Fin h → Simplex ι)} (hO : O ∈ 𝓝 q) : Measure.pi (fun _ : Fin h => P) O ≠ 0 := by
  rw [nhds_pi, Filter.mem_pi] at hO
  obtain ⟨I, _, t, ht, tO⟩ := hO
  intro z
  have : Measure.pi (fun _ : Fin h => P) (Set.univ.pi t) = 0 :=
    measure_mono_null (fun p hp => tO fun i _ => hp i trivial) z
  rw [Measure.pi_pi] at this
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp this
  exact positive_nbhd hP (q i) (pos i) (ht i) hi

def triple (a b c : ℝ) (h : 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 60) : Simplex (Fin 3) :=
  ⟨![a/60, b/60, c/60], fun i => by
    fin_cases i
    · exact (div_pos h.1 (by norm_num)).le
    · exact (div_pos h.2.1 (by norm_num)).le
    · exact (div_pos h.2.2.1 (by norm_num)).le, by
    simp [Fin.sum_univ_three]; linarith [h.2.2.2]⟩

theorem triple_pos {a b c : ℝ} (h : 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 60) (i : Fin 3) :
    0 < (triple a b c h).1 i := by
  fin_cases i
  · exact div_pos h.1 (by norm_num)
  · exact div_pos h.2.1 (by norm_num)
  · exact div_pos h.2.2.1 (by norm_num)

theorem triple_place {a b c : ℝ} (h : 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 60) :
    place (r := 2) (triple a b c h).1 0 = (a*b + a*c + b*c)/3600 ∧
    place (r := 2) (triple a b c h).1 1 = a*b*c/216000 := by
  constructor
  · rw [(place_three _).1]; simp [triple]; ring
  · rw [(place_three _).2]; simp [triple]; ring

def onBoth : Fin 4 → Simplex (Fin 3) :=
  ![triple 4 16 40 (by norm_num), triple 7 13 40 (by norm_num), triple 5 26 29 (by norm_num),
    triple 4 6 50 (by norm_num)]

def onOne : Fin 4 → Simplex (Fin 3) :=
  ![triple 4 12 44 (by norm_num), triple 13 18 29 (by norm_num), triple 6 7 47 (by norm_num),
    triple 4 20 36 (by norm_num)]

theorem firsts_continuous (j : Fin 4) : Continuous fun p => firsts p j :=
  (eval_continuous _).comp (coe_continuous.comp (continuous_apply j))
theorem seconds_continuous (j : Fin 4) : Continuous fun p => seconds p j :=
  (eval_continuous _).comp (coe_continuous.comp (continuous_apply j))

theorem lead_continuous : Continuous fun p => lead (firsts p) (seconds p) := by
  have := firsts_continuous
  have := seconds_continuous
  simp only [lead, cof, Matrix.cons_val]
  fun_prop

theorem shiftLead_continuous : Continuous fun p => shiftLead (firsts p) (seconds p) := by
  have := firsts_continuous
  have := seconds_continuous
  simp only [shiftLead, cof, Matrix.cons_val]
  fun_prop

theorem quot_lt {s l a : ℝ} (h : 0 < (s - a * l) * l) : a < s / l := by
  have l0 : l ≠ 0 := by rintro rfl; simp at h
  have : 0 < l^2 := by positivity
  have e : (s - a*l) * l = (s/l - a) * l^2 := by field_simp
  rw [e] at h
  exact sub_pos.mp (pos_of_mul_pos_left h this.le)

theorem lt_quot {s l a : ℝ} (h : (s - a * l) * l < 0) : s / l < a := by
  have l0 : l ≠ 0 := by rintro rfl; simp at h
  have : 0 < l^2 := by positivity
  have e : (s - a*l) * l = (s/l - a) * l^2 := by field_simp
  rw [e] at h
  by_contra k
  exact absurd h (not_lt.mpr (mul_nonneg (sub_nonneg.mpr (not_lt.mp k)) this.le))

theorem both_values : firsts onBoth = ![864/3600, 891/3600, 1029/3600, 524/3600] ∧
    seconds onBoth = ![2560/216000, 3640/216000, 3770/216000, 1200/216000] := by
  constructor <;> funext j <;> fin_cases j <;>
    simp only [firsts, seconds, onBoth, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      (triple_place _).1, (triple_place _).2] <;> norm_num

theorem one_values : firsts onOne = ![752/3600, 1133/3600, 653/3600, 944/3600] ∧
    seconds onOne = ![2112/216000, 6786/216000, 1974/216000, 2880/216000] := by
  constructor <;> funext j <;> fin_cases j <;>
    simp only [firsts, seconds, onOne, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      (triple_place _).1, (triple_place _).2] <;> norm_num

variable {P : Measure (Simplex (Fin 3))}

theorem twelve_positive [prob : IsProbabilityMeasure P] (hP : positiveDensity P) :
    0 < Measure.pi (fun _ : Fin 4 => P) {p | ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (blend ⊤ p w) = 12} := by
  refine pos_iff_ne_zero.mpr fun z => ?_
  let O : Set (Fin 4 → Simplex (Fin 3)) :=
    {p | 0 < (shiftLead (firsts p) (seconds p) - firsts p 0 * lead (firsts p) (seconds p)) *
        lead (firsts p) (seconds p)} ∩
    {p | (shiftLead (firsts p) (seconds p) - firsts p 1 * lead (firsts p) (seconds p)) *
        lead (firsts p) (seconds p) < 0}
  have c1 := lead_continuous
  have c2 := shiftLead_continuous
  have c3 := firsts_continuous
  have oO : IsOpen O := (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have mO : onBoth ∈ O := by
    simp only [O, Set.mem_inter_iff, Set.mem_ofPred_eq, both_values.1, both_values.2, lead,
      shiftLead, cof, Matrix.cons_val]
    norm_num
  refine positive_open hP onBoth (fun j i => ?_) (oO.mem_nhds mO) ?_
  · fin_cases j <;> exact triple_pos (by norm_num) i
  · refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [generic_good hP.density, measure_eq_zero_iff_ae_notMem.mp z] with p G n hp
    exact n fun w hw tw => G.is_twelve hw tw (quot_lt hp.1) (lt_quot hp.2)

theorem ten_positive [prob : IsProbabilityMeasure P] (hP : positiveDensity P) :
    0 < Measure.pi (fun _ : Fin 4 => P) {p | ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (blend ⊤ p w) = 10} := by
  refine pos_iff_ne_zero.mpr fun z => ?_
  let O : Set (Fin 4 → Simplex (Fin 3)) :=
    {p | 0 < (shiftLead (firsts p) (seconds p) - 1/3 * lead (firsts p) (seconds p)) *
        lead (firsts p) (seconds p)}
  have c1 := lead_continuous
  have c2 := shiftLead_continuous
  have oO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have mO : onOne ∈ O := by
    simp only [O, Set.mem_ofPred_eq, one_values.1, one_values.2, lead,
      shiftLead, cof, Matrix.cons_val]
    norm_num
  refine positive_open hP onOne (fun j i => ?_) (oO.mem_nhds mO) ?_
  · fin_cases j <;> exact triple_pos (by norm_num) i
  · refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [generic_good hP.density, measure_eq_zero_iff_ae_notMem.mp z] with p G n hp
    exact n fun w hw tw => G.is_ten hw tw (quot_lt hp)

end FiniteMath.LostTypical
