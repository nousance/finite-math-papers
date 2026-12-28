module

public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Review.LostTypesProof.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# A nonzero polynomial in the coordinates of random types is nonzero almost surely
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace FiniteMath.LostTypical
open LostTypes

/-- Along a direction where the leading form does not vanish every restriction is nonzero. -/
theorem exists_direction {σ : Type*} [Fintype σ] {Q : MvPolynomial σ ℝ} (hQ : Q ≠ 0) :
    ∃ v : σ → ℝ, ∀ y : σ → ℝ, ∃ q : Polynomial ℝ, q ≠ 0 ∧
      ∀ t : ℝ, MvPolynomial.eval (y + t • v) Q = q.eval t := by
  let D := Q.totalDegree
  let R : MvPolynomial σ ℝ := ∑ m ∈ Q.support with ∑ i, m i = D, MvPolynomial.monomial m (Q.coeff m)
  have hR : R ≠ 0 := by
    obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup Q.support
      (MvPolynomial.support_nonempty.mpr hQ) (fun s => s.sum fun _ e => e)
    have em : ∑ i, m i = D := by
      rw [← Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)]; exact e.symm
    intro h
    have := congrArg (fun P : MvPolynomial σ ℝ => P.coeff m) h
    simp only [R, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq,
      AddMonoidAlgebra.coeff_zero] at this
    rw [if_pos (Finset.mem_filter.mpr ⟨hm, em⟩)] at this
    exact MvPolynomial.mem_support_iff.mp hm this
  obtain ⟨v, hv⟩ : ∃ v, MvPolynomial.eval v R ≠ 0 := by
    by_contra! h
    exact hR (MvPolynomial.funext fun v => by simpa using h v)
  refine ⟨v, fun y => ?_⟩
  let l (i : σ) : Polynomial ℝ := Polynomial.C (v i) * Polynomial.X + Polynomial.C (y i)
  have dl (i : σ) : (l i).natDegree ≤ 1 := Polynomial.natDegree_linear_le
  have cl (i : σ) : (l i).coeff 1 = v i := by simp [l, Polynomial.coeff_C]
  let q : Polynomial ℝ := ∑ m ∈ Q.support, Polynomial.C (Q.coeff m) * ∏ i, l i ^ m i
  have low (m : σ →₀ ℕ) : (∏ i, l i ^ m i).natDegree ≤ ∑ i, m i := by
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m i) (dl i))
  have top (m : σ →₀ ℕ) (s : Finset σ) :
      (∏ i ∈ s, l i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, v i ^ m i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
        Polynomial.coeff_mul_add_eq_of_natDegree_le, ih]
      · congr 1
        have := Polynomial.coeff_pow_of_natDegree_le (m := m a) (dl a)
        rwa [mul_one, cl] at this
      · exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m a) (dl a))
      · refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m i) (dl i))
  refine ⟨q, fun h => hv ?_, fun t => ?_⟩
  · have := congrArg (fun p : Polynomial ℝ => p.coeff D) h
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at this
    rw [← this]
    simp only [R, map_sum, MvPolynomial.eval_monomial]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    split_ifs with k
    · rw [← k, top, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    · have le : ∑ i, m i ≤ D := by
        rw [← Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)]
        exact MvPolynomial.le_totalDegree hm
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((low m).trans_lt (lt_of_le_of_ne le k)),
        mul_zero]
  · rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [l]; ring

/-- Products of laws keep absolute continuity. -/
theorem pi_ac {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ν) := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    have e1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have e2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
    rw [← e1.map_eq, ← e2.map_eq]
    exact (h.prod ih).map e1.measurable

variable {ι : Type*} [Fintype ι]

instance : MeasurableSpace (Simplex ι) := borel _
instance : BorelSpace (Simplex ι) := ⟨rfl⟩

/-- The law has a density with respect to volume in the coordinates that remain when one
slot is left out. -/
def hasDensity (P : Measure (Simplex ι)) : Prop :=
  ∃ i₀ : ι, (P.map fun p (i : {i : ι // i ≠ i₀}) => p.1 i) ≪ volume

theorem generic {P : Measure (Simplex ι)} [IsProbabilityMeasure P] (hP : hasDensity P) {h : ℕ}
    (Q : MvPolynomial (Fin h × ι) ℝ) (z : Fin h → ι → ℝ) (hz : ∀ j, ∑ i, z j i = 1)
    (ne : MvPolynomial.eval (fun x => z x.1 x.2) Q ≠ 0) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P),
      MvPolynomial.eval (fun x => (p x.1).1 x.2) Q ≠ 0 := by
  obtain ⟨i₀, hP⟩ := hP
  let J := {i : ι // i ≠ i₀}
  let R : MvPolynomial (Fin h × J) ℝ := MvPolynomial.aeval (fun x : Fin h × ι =>
    if k : x.2 = i₀ then (1 - ∑ i : J, MvPolynomial.X (x.1, i) : MvPolynomial (Fin h × J) ℝ)
    else MvPolynomial.X (x.1, ⟨x.2, k⟩)) Q
  have sum_eq (q : ι → ℝ) (hq : ∑ i, q i = 1) : 1 - ∑ i : J, q i = q i₀ := by
    rw [← hq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    have : ∑ i : J, q i = ∑ i ∈ univ.erase i₀, q i :=
      (Finset.sum_subtype (univ.erase i₀) (by simp) q).symm
    rw [this]; ring
  have ev (q : Fin h → ι → ℝ) (hq : ∀ j, ∑ i, q j i = 1) :
      MvPolynomial.eval (fun x : Fin h × J => q x.1 x.2) R =
        MvPolynomial.eval (fun x => q x.1 x.2) Q := by
    simp only [R]
    rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    simp only [RingHom.coe_coe]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext x
    obtain ⟨j, i⟩ := x
    by_cases k : i = i₀
    · subst k
      simpa using sum_eq (q j) (hq j)
    · simp [k]
  have R0 : R ≠ 0 := by
    intro k
    rw [← ev z hz, k, map_zero] at ne
    exact ne rfl
  obtain ⟨v, hv⟩ := exists_direction R0
  let E := Fin h → J → ℝ
  have cont : Continuous fun u : E => MvPolynomial.eval (fun x => u x.1 x.2) R := by
    have : Continuous fun u : E => (fun x : Fin h × J => u x.1 x.2) := by fun_prop
    exact (eval_continuous R).comp this
  have vol : ∀ᵐ u ∂(volume : Measure E), MvPolynomial.eval (fun x => u x.1 x.2) R ≠ 0 := by
    let L : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E fun j i => v (j, i)
    refine ae_mem_of_ae_add_linearMap_mem L volume volume
      (s := {u | MvPolynomial.eval (fun x => u x.1 x.2) R ≠ 0})
      (isOpen_ne_fun cont continuous_const).measurableSet fun y => ?_
    obtain ⟨q, q0, hq⟩ := hv fun x => y x.1 x.2
    have fin : {t : ℝ | q.eval t = 0}.Finite :=
      (q.roots.toFinset.finite_toSet).subset fun t ht => by simpa [q0] using ht
    have null : volume {t : ℝ | q.eval t = 0} = 0 := fin.measure_zero _
    refine (measure_eq_zero_iff_ae_notMem.mp null).mono fun t ht => ?_
    have := hq t
    have k : (fun x : Fin h × J => (y + L t) x.1 x.2) = (fun x : Fin h × J => y x.1 x.2) + t • v := by
      funext x
      simp only [L, LinearMap.toSpanSingleton_apply]
      rfl
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [k, this]
    exact ht
  let ψ : Simplex ι → J → ℝ := fun p i => p.1 i
  have mψ : Measurable ψ := by
    refine Continuous.measurable ?_
    exact continuous_pi fun i => (continuous_apply i.1).comp (coe_continuous (ι := ι))
  have hψ : IsProbabilityMeasure (P.map ψ) := (Measure.isProbabilityMeasure_map_iff mψ.aemeasurable).mpr inferInstance
  have e := Measure.pi_map_pi (μ := fun _ : Fin h => P) (f := fun _ => ψ) fun _ => mψ.aemeasurable
  have ac : (Measure.pi fun _ : Fin h => P).map (fun p j => ψ (p j)) ≪ (volume : Measure E) := by
    rw [e]
    exact pi_ac hP h
  have mm : Measurable fun (p : Fin h → Simplex ι) j => ψ (p j) := by fun_prop
  have := ae_of_ae_map mm.aemeasurable (ac.ae_le vol)
  refine this.mono fun p hp => ?_
  rw [← ev (fun j => (p j).1) fun j => (p j).2.2]
  exact hp

end FiniteMath.LostTypical
