module

public import Review.ExpansionTermsProof.ReductionWords
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! # The law of one row as a product measure, and fixing some of its entries -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Matrix

variable {N : ℕ} {ρ δ : ℝ}

/-- The law of an entry as a measure on the three symbols. -/
def entryLaw (ρ δ : ℝ) : Measure (Fin 3) := ∑ a, ENNReal.ofReal (entry ρ δ a) • Measure.dirac a

theorem entryLaw_singleton (ρ δ : ℝ) (a : Fin 3) :
    entryLaw ρ δ {a} = ENNReal.ofReal (entry ρ δ a) := by
  fin_cases a <;> simp [entryLaw, Fin.sum_univ_three]

theorem entryLaw_prob (h : IsLaw ρ δ) : IsProbabilityMeasure (entryLaw ρ δ) := by
  constructor
  have h1 := sum_measure_singleton (μ := entryLaw ρ δ) (s := (univ : Finset (Fin 3)))
  rw [coe_univ] at h1
  rw [← h1]
  simp only [entryLaw_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => entry_nonneg h a, entry_sum, ENNReal.ofReal_one]

/-- The law of a row. -/
def rowLaw (ρ δ : ℝ) (N : ℕ) : Measure (Fin N → Fin 3) := Measure.pi fun _ => entryLaw ρ δ

theorem rowLaw_real (h : IsLaw ρ δ) (y : Fin N → Fin 3) :
    (rowLaw ρ δ N).real {y} = ∏ i, entry ρ δ (y i) := by
  have := entryLaw_prob h
  rw [measureReal_def, rowLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [entryLaw_singleton, ENNReal.toReal_ofReal (entry_nonneg h _)]

theorem rowLaw_event (h : IsLaw ρ δ) (P : (Fin N → Fin 3) → Prop) :
    (rowLaw ρ δ N).real {y | P y} = wm ρ δ P := by
  have := entryLaw_prob h
  have : IsProbabilityMeasure (rowLaw ρ δ N) := by unfold rowLaw; infer_instance
  have h1 := sum_measureReal_singleton (μ := rowLaw ρ δ N) (univ.filter P)
  rw [show ((univ.filter P : Finset _) : Set (Fin N → Fin 3)) = {y | P y} by ext; simp] at h1
  rw [← h1, wm, sum_filter]
  exact sum_congr rfl fun y _ => by rw [rowLaw_real h]

theorem rowLaw_variance (h : IsLaw ρ δ) (i : Fin N) :
    Var[fun y => letter (y i); rowLaw ρ δ N] = spread ρ δ := by
  have := entryLaw_prob h
  have : IsProbabilityMeasure (rowLaw ρ δ N) := by unfold rowLaw; infer_instance
  have hint (f : Fin 3 → ℝ) : ∫ y, f (y i) ∂(rowLaw ρ δ N) = ∑ a, entry ρ δ a * f a := by
    have h1 : MeasurePreserving (Function.eval i) (rowLaw ρ δ N) (entryLaw ρ δ) :=
      measurePreserving_eval (fun _ : Fin N => entryLaw ρ δ) i
    have h2 : ∫ y, f (y i) ∂(rowLaw ρ δ N) = ∫ a, f a ∂(entryLaw ρ δ) := by
      rw [← h1.map_eq, integral_map h1.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
    rw [h2, integral_fintype Integrable.of_finite]
    refine sum_congr rfl fun a _ => ?_
    rw [measureReal_def, entryLaw_singleton, ENNReal.toReal_ofReal (entry_nonneg h _), smul_eq_mul]
  have hm : MemLp (fun y : Fin N → Fin 3 => letter (y i)) 2 (rowLaw ρ δ N) := MemLp.of_discrete
  rw [variance_eq_sub hm, spread]
  congr 1
  · exact hint fun a => letter a ^ 2
  · rw [hint letter]

/-- Lemma 2 for the entries of a row. -/
theorem scalar_words {b D : ℝ} (hD : Scalar b D) (h : IsLaw ρ δ) (hs : 1/2 ≤ spread ρ δ)
    (u : Fin N → ℝ) (z : ℝ) {r : ℝ} (hr : 0 < r)
    (hb : b < wm ρ δ fun y : Fin N → Fin 3 => |∑ i, u i * letter (y i) - z| ≤ r) :
    norm₂ u ≤ D * max r ‖u‖ := by
  have := entryLaw_prob h
  have : IsProbabilityMeasure (rowLaw ρ δ N) := by unfold rowLaw; infer_instance
  refine hD.2 (Fin N → Fin 3) (rowLaw ρ δ N) N (fun i y => letter (y i))
    (fun i => measurable_of_finite _) ?_ (fun i => Eventually.of_forall fun y => ?_)
    (fun i => by rw [rowLaw_variance h]; exact hs) u z r hr ?_
  · exact iIndepFun_pi (μ := fun _ : Fin N => entryLaw ρ δ) (X := fun _ => letter)
      fun i => (measurable_of_finite _).aemeasurable
  · generalize y i = a
    fin_cases a <;> norm_num [letter]
  · rw [rowLaw_event h]
    exact hb

/-! ## Fixing entries -/

/-- The entries of `a` on `S`, and those of `y` elsewhere. -/
def mix (S : Finset (Fin N)) (a y : Fin N → Fin 3) : Fin N → Fin 3 :=
  fun i => if i ∈ S then a i else y i

theorem mix_mix (S : Finset (Fin N)) (a y : Fin N → Fin 3) : mix S (mix S a y) (mix S y a) = a := by
  funext i
  by_cases h : i ∈ S <;> simp [mix, h]

/-- Some choice of the entries on `S` is at least as good as a random one. -/
theorem exists_fix (h : IsLaw ρ δ) (S : Finset (Fin N)) (P : (Fin N → Fin 3) → Prop) :
    ∃ a, wm ρ δ P ≤ wm ρ δ fun y => P (mix S a y) := by
  obtain ⟨a, -, ha⟩ := exists_max_image (univ : Finset (Fin N → Fin 3))
    (fun a => wm ρ δ fun y => P (mix S a y)) ⟨fun _ => 0, mem_univ _⟩
  refine ⟨a, ?_⟩
  let W : (Fin N → Fin 3) → ℝ := fun y => ∏ i, entry ρ δ (y i)
  have hW : ∑ y, W y = 1 := words_sum ρ δ (Fin N)
  have hswap (a y : Fin N → Fin 3) : W a * W y = W (mix S a y) * W (mix S y a) := by
    simp only [W, ← prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [mix, hi, mul_comm]
  have h1 : wm ρ δ P = ∑ a, W a * wm ρ δ fun y => P (mix S a y) := by
    have h2 : ∑ a, W a * wm ρ δ (fun y => P (mix S a y)) =
        ∑ q : (Fin N → Fin 3) × (Fin N → Fin 3),
          if P (mix S q.1 q.2) then W (mix S q.1 q.2) * W (mix S q.2 q.1) else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [wm, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_ite, mul_zero, ← hswap]
    let e : (Fin N → Fin 3) × (Fin N → Fin 3) ≃ (Fin N → Fin 3) × (Fin N → Fin 3) :=
      ⟨fun q => (mix S q.1 q.2, mix S q.2 q.1), fun q => (mix S q.1 q.2, mix S q.2 q.1),
        fun q => by simp only [mix_mix], fun q => by simp only [mix_mix]⟩
    rw [h2, show (∑ q : (Fin N → Fin 3) × (Fin N → Fin 3),
        if P (mix S q.1 q.2) then W (mix S q.1 q.2) * W (mix S q.2 q.1) else 0) =
        ∑ q : (Fin N → Fin 3) × (Fin N → Fin 3), if P q.1 then W q.1 * W q.2 else 0 from
      e.sum_comp fun q => if P q.1 then W q.1 * W q.2 else 0, Fintype.sum_prod_type, wm]
    refine sum_congr rfl fun a _ => ?_
    by_cases hP : P a
    · simp only [ite_eq_left hP]
      rw [← mul_sum, hW, mul_one]
    · simp only [ite_eq_right hP, sum_const_zero]
  rw [h1]
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ha b (mem_univ _))
    (prod_entry_nonneg h b)).trans_eq ?_
  rw [← sum_mul, hW, one_mul]

end FiniteMath.Verification.ExpansionTermsReduction
end
