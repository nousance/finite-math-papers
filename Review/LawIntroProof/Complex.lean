module

public import FiniteMath.FiniteLaw.JSSProductAtoms
public import FiniteMath.FiniteLaw.JSSLimit
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! We extend Conjecture 1.3 of Jain, Sah and Sawhney (1.2 in arXiv v1) to random variables
with finitely many values in a field that contains the rational numbers. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Intro

open MeasureTheory Finset Filter Matrix JSSClient
open scoped Classical Topology

variable {K : Type} [Field K] [MeasurableSpace K] [MeasurableSingletonClass K]

/-- The weighted inequality from the exponential rate. -/
theorem weighted_bound [Algebra ℚ K] {ι : Type} [Fintype ι] (a : ι → K) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ X : Matrix (Fin n) (Fin n) ι,
      if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0) ≤
        ((∑ i, if a i = 0 then w i else 0) + ε)^(k*n) + ((∑ i, w i^(k+1)) + ε)^n := by
  set p := ∑ i, if a i = 0 then w i else 0
  set c := ∑ i, w i^(k+1)
  have hp : 0 ≤ p := sum_nonneg fun i _ => by split; exact (hpos i).le; exact le_rfl
  have hc : 0 ≤ c := sum_nonneg fun i _ => (pow_pos (hpos i) _).le
  have hM : max (p^k) c < max ((p+ε)^k) (c+ε) :=
    max_lt_max (pow_lt_pow_left₀ (by linarith) hp hk.ne') (by linarith)
  filter_upwards [(fixed_corank_limit a ha w hpos hsum k hk).eventually_le_const hM,
    eventually_ge_atTop 1] with n h hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set T := ∑ X : Matrix (Fin n) (Fin n) ι, if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0
  have hT : 0 ≤ T := sum_nonneg fun X _ => by
    split
    · exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hpos _).le
    · exact le_rfl
  have h1 : T ≤ (max ((p+ε)^k) (c+ε))^n := by
    calc T = (T^(n:ℝ)⁻¹)^n := by rw [← Real.rpow_mul_natCast hT,inv_mul_cancel₀ hn0,Real.rpow_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hT _) h n
  refine h1.trans ?_
  have h2 : 0 ≤ (p+ε)^(k*n) := by positivity
  have h3 : 0 ≤ (c+ε)^n := by positivity
  rcases le_total ((p+ε)^k) (c+ε) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h,← pow_mul]; linarith

section Product

variable (I : Type) [Fintype I]

def drawK (μ : Measure K) : Measure (I → K) := Measure.pi fun _ : I => μ

variable (μ : Measure K) [IsProbabilityMeasure μ]

instance : IsProbabilityMeasure (drawK I μ) := by
  unfold drawK
  infer_instance

theorem pointK (x : I → K) : (drawK I μ).real {x} = ∏ i, μ.real {x i} := by
  rw [drawK,Measure.real_def,Measure.pi_singleton,ENNReal.toReal_prod]
  rfl

variable {μ} {ι : Type} [Fintype ι] {a : ι → K}

theorem wordK_inj (ha : Function.Injective a) :
    Function.Injective (fun (x : I → ι) i => a (x i)) :=
  fun _ _ he => funext fun i => ha (congrFun he i)

theorem wordK_sum [DecidableEq I] (hs : ∑ i, μ.real {a i} = 1) :
    (∑ x : I → ι, (drawK I μ).real {fun i => a (x i)}) = 1 := by
  simp only [pointK]
  rw [← Fintype.prod_sum (fun (_ : I) (x : ι) => μ.real {a x})]
  simp [hs]

theorem wordK_probability [DecidableEq I] (ha : Function.Injective a) (hs : ∑ i, μ.real {a i} = 1)
    (E : Set (I → K)) :
    (drawK I μ).real E = ∑ x : I → ι, if (fun i => a (x i)) ∈ E then ∏ i, μ.real {a (x i)} else 0 := by
  rw [real_event (wordK_inj I ha) (wordK_sum I hs)]
  simp only [pointK]

theorem eventK_measurable [DecidableEq I] (ha : Function.Injective a) (hs : ∑ i, μ.real {a i} = 1)
    (E : Set (I → K)) : NullMeasurableSet E (drawK I μ) :=
  nullMeasurable_event (wordK_inj I ha) (wordK_sum I hs) E

end Product

theorem enumerateK {μ : Measure K} [IsProbabilityMeasure μ] (h : ∃ S : Finset K, μ.real (S : Set K) = 1) :
    ∃ S : Finset K, (∀ i : ↥S, 0 < μ.real {i.val}) ∧ (∑ i : ↥S, μ.real {i.val}) = 1 := by
  obtain ⟨s,hs⟩ := h
  let S := s.filter fun x => 0 < μ.real {x}
  refine ⟨S,fun i => (mem_filter.mp i.property).2,?_⟩
  calc
    _ = ∑ i ∈ S, μ.real {i} := S.sum_attach (fun x => μ.real {x})
    _ = ∑ i ∈ s, μ.real {i} := sum_filter_of_ne fun _ _ hne =>
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    _ = 1 := by
      simpa using (atom_sum μ Function.injective_id s).symm.trans (by simpa using hs)

theorem rank_nullityK {n k : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    k ≤ Module.finrank K (LinearMap.ker A.mulVecLin) ↔ A.rank + k ≤ n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi,Fintype.card_fin] at h
  simp only [← Matrix.finrank_range_mulVecLin]
  omega

theorem variable_bound [Algebra ℚ K] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → K) (hξ : Measurable ξ) (hf : ∃ S : Finset K, ∀ᵐ ω ∂P, ξ ω ∈ S) (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (Measure.pi fun _ : Fin n × Fin n => P).real
        {x | k ≤ Module.finrank K (LinearMap.ker (Matrix.of (fun i j => ξ (x (i,j)))).mulVecLin)} ≤
      (P.real {ω | ξ ω = 0} + ε)^(k*n) +
        ((Measure.pi fun _ : Fin (k+1) => P).real {x | ∀ i j, ξ (x i) = ξ (x j)} + ε)^n := by
  let μ := P.map ξ
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hfin : ∃ S : Finset K, μ.real (S : Set K) = 1 := by
    obtain ⟨S,hS⟩ := hf
    refine ⟨S,(ENNReal.toReal_eq_one_iff _).mpr ?_⟩
    have hs : MeasurableSet (S : Set K) := S.finite_toSet.measurableSet
    rw [← prob_compl_eq_zero_iff hs,Measure.map_apply hξ hs.compl]
    exact ae_iff.mp hS
  obtain ⟨S,hpos,hs⟩ := enumerateK hfin
  let a : ↥S → K := fun i => i.val
  have ha : Function.Injective a := Subtype.val_injective
  let w : ↥S → ℝ := fun i => μ.real {a i}
  have copies (I : Type) [Fintype I] :
      MeasurePreserving (fun x : I → Ω => fun i => ξ (x i)) (Measure.pi fun _ : I => P) (drawK I μ) :=
    measurePreserving_pi (fun _ : I => P) (fun _ => μ) (f := fun _ => ξ) (fun _ => ⟨hξ,rfl⟩)
  have pull (I : Type) [Fintype I] [DecidableEq I] (E : Set (I → K)) :
      (Measure.pi fun _ : I => P).real {x | (fun i => ξ (x i)) ∈ E} =
        ∑ x : I → ↥S, if (fun i => a (x i)) ∈ E then ∏ i, w (x i) else 0 := by
    rw [← wordK_probability I ha hs E]
    exact congrArg ENNReal.toReal ((copies I).measure_preimage (eventK_measurable I ha hs E))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (weighted_bound a ha w hpos hs k hk ε hε)
  refine ⟨N,fun n hn => ?_⟩
  have hz : P.real {ω | ξ ω = 0} = ∑ i, if a i = 0 then w i else 0 := by
    have h1 : μ.real {0} = P.real {ω | ξ ω = 0} :=
      congrArg ENNReal.toReal (Measure.map_apply hξ (measurableSet_singleton 0))
    rw [← h1]
    simpa using real_event ha hs {0}
  have hcol : (Measure.pi fun _ : Fin (k+1) => P).real {x | ∀ i j, ξ (x i) = ξ (x j)} =
      ∑ i, w i^(k+1) := by
    refine (pull (Fin (k+1)) {y | ∀ i j, y i = y j}).trans ?_
    let e : ↥S → Fin (k+1) → ↥S := fun i _ => i
    have he : Function.Injective e := fun _ _ h => congrFun h 0
    symm
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · intro x hx
      refine ite_eq_right fun h => ?_
      exact hx ⟨x 0,funext fun i => ha (h 0 i)⟩
    · intro i
      have hm : (fun i_1 => a (e i i_1)) ∈ {y : Fin (k+1) → K | ∀ i j, y i = y j} := fun _ _ => rfl
      rw [ite_eq_left hm]
      simp [e]
  have htail : (Measure.pi fun _ : Fin n × Fin n => P).real
        {x | k ≤ Module.finrank K (LinearMap.ker (Matrix.of (fun i j => ξ (x (i,j)))).mulVecLin)} =
      ∑ X : Matrix (Fin n) (Fin n) ↥S, if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0 := by
    refine (pull (Fin n × Fin n) {y | k ≤ Module.finrank K
      (LinearMap.ker (Matrix.of (fun i j => y (i,j))).mulVecLin)}).trans ?_
    let e := (Equiv.curry (Fin n) (Fin n) ↥S).trans Matrix.of
    refine Fintype.sum_equiv e _ _ ?_
    intro x
    have h : (fun i => a (x i)) ∈ {y : Fin n × Fin n → K | k ≤ Module.finrank K
      (LinearMap.ker (Matrix.of (fun i j => y (i,j))).mulVecLin)} ↔ ((e x).map a).rank + k ≤ n :=
      rank_nullityK (k := k) (Matrix.of (fun i j => a (x (i,j))))
    by_cases hx : ((e x).map a).rank + k ≤ n
    · rw [ite_eq_left (h.mpr hx),ite_eq_left hx]
      exact Fintype.prod_prod_type (fun p : Fin n × Fin n => w (x p))
    · rw [ite_eq_right (fun hh => hx (h.mp hh)),ite_eq_right hx]
  rw [hz,hcol,htail]
  exact hN n hn

end JSS.Intro
