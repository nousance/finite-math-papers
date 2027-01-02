module

public import Review.BallsNormalProof.Covariance
public import Review.BallsGumbelProof.Tail
public import Mathlib.Probability.Moments.Basic

@[expose] public section

/-! # Linear forms in independent standard normal variables -/

noncomputable section
namespace BallsGumbel
open Finset MeasureTheory ProbabilityTheory
open scoped Classical

variable {F : Type} [Fintype F]

local notation "γ" => BallsNormal.gauss F

lemma coords : iIndepFun (fun (i : F) (ξ : F → ℝ) => ξ i) γ :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

lemma coord_law (i : F) : (γ).map (fun ξ => ξ i) = gaussianReal 0 1 :=
  (measurePreserving_eval (fun _ : F => gaussianReal 0 1) i).map_eq

lemma form_meas (T : Finset F) (w : F → ℝ) : Measurable fun ξ : F → ℝ => ∑ i ∈ T, w i * ξ i := by fun_prop

/-- A linear form is normal with the sum of the squares as its variance. -/
lemma form_law (T : Finset F) (w : F → ℝ) :
    (γ).map (fun ξ => ∑ i ∈ T, w i * ξ i) = gaussianReal 0 (∑ i ∈ T, Real.toNNReal (w i ^ 2)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have h1 : HasLaw (fun ξ : F → ℝ => w a * ξ a) (gaussianReal 0 (Real.toNNReal (w a ^ 2))) (γ) := by
      have q : Real.toNNReal (w a ^ 2) = NNReal.mk (w a ^ 2) (sq_nonneg _) := Real.toNNReal_of_nonneg _
      rw [q]
      have := gaussianReal_const_mul (X := fun ξ : F → ℝ => ξ a) ⟨(measurable_pi_apply a).aemeasurable, coord_law a⟩ (w a)
      simpa using this
    have h2 : HasLaw (fun ξ : F → ℝ => ∑ i ∈ T, w i * ξ i) (gaussianReal 0 (∑ i ∈ T, Real.toNNReal (w i ^ 2))) (γ) :=
      ⟨(form_meas T w).aemeasurable, ih⟩
    have ind : IndepFun (fun ξ : F → ℝ => w a * ξ a) (fun ξ => ∑ i ∈ T, w i * ξ i) (γ) := by
      have := (coords (F := F)).indepFun_finset {a} T (disjoint_singleton_left.2 ha) fun i => measurable_pi_apply i
      have := this.comp (φ := fun x => w a * x ⟨a, mem_singleton_self a⟩) (ψ := fun x => ∑ i : T, w i * x i) (by fun_prop) (by fun_prop)
      have e : (fun ξ : F → ℝ => ∑ i ∈ T, w i * ξ i) = (fun x : T → ℝ => ∑ i : T, w i * x i) ∘ fun (ξ : F → ℝ) (i : T) => ξ i := by
        funext ξ; exact (sum_coe_sort T fun i => w i * ξ i).symm
      rw [e]; exact this
    have := gaussianReal_add_gaussianReal_of_indepFun ind h1 h2
    rw [sum_insert ha, ← add_zero (0 : ℝ), ← this]
    congr 1; funext ξ; simp [sum_insert ha]

lemma form_tail (T : Finset F) (w : F → ℝ) (h : ∑ i ∈ T, w i ^ 2 = 1) (t : ℝ) :
    (γ).real {ξ | t < ∑ i ∈ T, w i * ξ i} = Q t := by
  have h2 := form_law T w
  have e : (∑ i ∈ T, (Real.toNNReal (w i ^ 2))) = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]; simpa only [Real.coe_toNNReal _ (sq_nonneg _)] using h
  rw [e] at h2
  unfold Q; rw [← h2, map_measureReal_apply (form_meas T w) measurableSet_Ioi]; rfl

/-- Forms on disjoint sets of variables are independent. -/
lemma forms_tail {κ : Type} (s : Finset κ) (T : κ → Finset F) (w : κ → F → ℝ) (t : κ → ℝ)
    (d : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (T a) (T b)) :
    (γ).real {ξ | ∀ a ∈ s, t a < ∑ i ∈ T a, w a i * ξ i} = ∏ a ∈ s, (γ).real {ξ | t a < ∑ i ∈ T a, w a i * ξ i} := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [prod_insert hb, ← ih fun a ha c hc => d a (mem_insert_of_mem ha) c (mem_insert_of_mem hc)]
    set R : Finset F := s.biUnion T with hR
    have dis : Disjoint (T b) R := (disjoint_biUnion_right _ _ _).2 fun a ha =>
      d b (mem_insert_self _ _) a (mem_insert_of_mem ha) fun q => hb (q ▸ ha)
    have ind := (coords (F := F)).indepFun_finset (T b) R dis fun i => measurable_pi_apply i
    set U : Set (T b → ℝ) := {x | t b < ∑ i : T b, w b i.1 * x i}
    set V : Set (R → ℝ) := {x | ∀ a ∈ s, t a < ∑ i : R, (if i.1 ∈ T a then w a i else 0) * x i}
    have hU : MeasurableSet U := measurableSet_lt measurable_const (by fun_prop)
    have hV : MeasurableSet V := by
      have : V = ⋂ a ∈ s, {x | t a < ∑ i : R, (if i.1 ∈ T a then w a i else 0) * x i} := by ext x; simp [V]
      rw [this]; exact Finset.measurableSet_biInter _ fun a _ => measurableSet_lt measurable_const (by fun_prop)
    have m := ind.measure_inter_preimage_eq_mul U V hU hV
    have u : (fun (ξ : F → ℝ) (i : T b) => ξ i) ⁻¹' U = {ξ | t b < ∑ i ∈ T b, w b i * ξ i} := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, U]
      rw [sum_coe_sort (T b) fun i => w b i * ξ i]
    have v : (fun (ξ : F → ℝ) (i : R) => ξ i) ⁻¹' V = {ξ | ∀ a ∈ s, t a < ∑ i ∈ T a, w a i * ξ i} := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, V]
      refine forall_congr' fun a => forall_congr' fun ha => ?_
      rw [sum_coe_sort R fun i => (if i ∈ T a then w a i else 0) * ξ i]
      simp only [ite_mul, zero_mul]
      rw [sum_ite_mem, inter_eq_right.2 (subset_biUnion_of_mem T ha : T a ⊆ R)]
    rw [u, v] at m
    have : {ξ : F → ℝ | ∀ a ∈ insert b s, t a < ∑ i ∈ T a, w a i * ξ i} =
        {ξ | t b < ∑ i ∈ T b, w b i * ξ i} ∩ {ξ | ∀ a ∈ s, t a < ∑ i ∈ T a, w a i * ξ i} := by
      ext ξ; simp
    rw [this]; unfold Measure.real; rw [m, ENNReal.toReal_mul]

/-- The Chernoff bound for a linear form, with its variance as an integral. -/
lemma form_chernoff (w : F → ℝ) (v θ : ℝ) (h : 0 ≤ θ) :
    (γ).real {ξ | v < ∑ i, w i * ξ i} ≤ Real.exp (-(θ * v) + θ ^ 2 * (∑ i, w i ^ 2) / 2) := by
  have h2 := form_law univ w
  rw [show {ξ : F → ℝ | v < ∑ i, w i * ξ i} = (fun ξ => ∑ i, w i * ξ i) ⁻¹' Set.Ioi v from rfl,
    ← map_measureReal_apply (form_meas univ w) measurableSet_Ioi, h2]
  refine (measureReal_mono (Set.Ioi_subset_Ici_self)).trans ?_
  have := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 (∑ i, (Real.toNNReal (w i ^ 2)))) (X := id) v h
    (integrable_exp_mul_gaussianReal θ)
  refine this.trans (le_of_eq ?_)
  rw [mgf_id_gaussianReal, ← Real.exp_add]
  congr 1
  rw [NNReal.coe_sum]
  simp only [Real.coe_toNNReal _ (sq_nonneg _)]
  ring

lemma form_cov (w v : F → ℝ) : ∫ ξ, (∑ i, w i * ξ i) * (∑ i, v i * ξ i) ∂(γ) = ∑ i, w i * v i := by
  have e : ∀ ξ : F → ℝ, (∑ i, w i * ξ i) * (∑ i, v i * ξ i) = ∑ i, ∑ j, (w i * v j) * (ξ i * ξ j) := fun ξ => by
    rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (BallsNormal.pair_int i j).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (BallsNormal.pair_int i j).const_mul _]
  simp only [integral_const_mul, BallsNormal.pair_mean]
  simp

end BallsGumbel
