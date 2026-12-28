module

public import Review.LostBudgetProof.Lists

@[expose] public section

/-!
# Two atoms: from the mean and the distance to the Wasserstein distance
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- The law with weight w at y and 1-w at x. -/
def pair (x y : Types G) (w : ℝ) : Measure (Types G) :=
  ENNReal.ofReal (1-w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y

theorem pair_prob (x y : Types G) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) : IsProbabilityMeasure (pair x y w) := by
  refine ⟨?_⟩
  simp only [pair, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) w0]
  simp

/-- Moving t of the mass at y' to y, and the rest w - t from x' to y. -/
theorem pair_cost_le [MeasurableSingletonClass (Types G)] {x x' y y' : Types G} {t w : ℝ} (t0 : 0 ≤ t) (tw : t ≤ w) (w1 : w ≤ 1) :
    wasserstein G (pair x' y' t) (pair x y w) ≤ ENNReal.ofReal
      ((1-w) * typeDist G x' x + t * typeDist G y' y + (w-t) * typeDist G x' y) := by
  let ρ : Measure (Types G × Types G) := ENNReal.ofReal (1-w) • Measure.dirac (x', x) +
    ENNReal.ofReal t • Measure.dirac (y', y) + ENNReal.ofReal (w-t) • Measure.dirac (x', y)
  have m1 : ρ.map Prod.fst = pair x' y' t := by
    simp only [ρ, Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
    rw [pair, show 1-t = (1-w)+(w-t) by ring, ENNReal.ofReal_add (by linarith) (by linarith), add_smul]
    abel
  have m2 : ρ.map Prod.snd = pair x y w := by
    simp only [ρ, Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
    rw [pair, show ENNReal.ofReal w = ENNReal.ofReal (t+(w-t)) by congr 1; ring,
      ENNReal.ofReal_add t0 (by linarith), add_smul]
    abel
  refine iInf₂_le_of_le ρ ⟨m1, m2⟩ ?_
  simp only [ρ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (by linarith) (typeDist_nonneg _ _))
      (mul_nonneg t0 (typeDist_nonneg _ _))) (mul_nonneg (by linarith) (typeDist_nonneg _ _)),
    ENNReal.ofReal_add (mul_nonneg (by linarith) (typeDist_nonneg _ _)) (mul_nonneg t0 (typeDist_nonneg _ _)),
    ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul t0, ENNReal.ofReal_mul (by linarith)]

/-- Moving w of the mass at y' to y, and the rest t - w from y' to x. -/
theorem pair_cost_ge [MeasurableSingletonClass (Types G)] {x x' y y' : Types G} {t w : ℝ} (w0 : 0 ≤ w)
    (wt : w ≤ t) (t1 : t ≤ 1) :
    wasserstein G (pair x' y' t) (pair x y w) ≤ ENNReal.ofReal
      ((1-t) * typeDist G x' x + w * typeDist G y' y + (t-w) * typeDist G y' x) := by
  let ρ : Measure (Types G × Types G) := ENNReal.ofReal (1-t) • Measure.dirac (x', x) +
    ENNReal.ofReal w • Measure.dirac (y', y) + ENNReal.ofReal (t-w) • Measure.dirac (y', x)
  have m1 : ρ.map Prod.fst = pair x' y' t := by
    simp only [ρ, Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
    rw [pair, show ENNReal.ofReal t = ENNReal.ofReal (w+(t-w)) by congr 1; ring,
      ENNReal.ofReal_add w0 (by linarith), add_smul]
    abel
  have m2 : ρ.map Prod.snd = pair x y w := by
    simp only [ρ, Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
    rw [pair, show 1-w = (1-t)+(t-w) by ring, ENNReal.ofReal_add (by linarith) (by linarith), add_smul]
    abel
  refine iInf₂_le_of_le ρ ⟨m1, m2⟩ ?_
  simp only [ρ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (by linarith) (typeDist_nonneg _ _))
      (mul_nonneg w0 (typeDist_nonneg _ _))) (mul_nonneg (by linarith) (typeDist_nonneg _ _)),
    ENNReal.ofReal_add (mul_nonneg (by linarith) (typeDist_nonneg _ _)) (mul_nonneg w0 (typeDist_nonneg _ _)),
    ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul w0, ENNReal.ofReal_mul (by linarith)]

/-- Two displacements with weights: close products and close lengths. -/
theorem displaced {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : V} {t w R e : ℝ}
    (t0 : 0 ≤ t) (tw : t ≤ w) (h : ‖t • a - w • b‖ ≤ 2*e) (ha : t * |‖a‖ - R| ≤ e)
    (hb : w * |‖b‖ - R| ≤ e) : (w-t)*‖b‖ ≤ 5*e ∧ t*‖a-b‖ ≤ 7*e := by
  have w0 : 0 ≤ w := t0.trans tw
  have wt : 0 ≤ w-t := by linarith
  have a1 : (w-t)*(‖b‖-R) ≤ e := by
    calc _ ≤ (w-t)*|‖b‖-R| := mul_le_mul_of_nonneg_left (le_abs_self _) wt
      _ ≤ w*|‖b‖-R| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ e := hb
  have a2 : w*(R-‖b‖) ≤ e := (mul_le_mul_of_nonneg_left (by
    have := neg_abs_le (‖b‖-R); linarith) w0).trans hb
  have a3 : t*(‖a‖-R) ≤ e := (mul_le_mul_of_nonneg_left (le_abs_self _) t0).trans ha
  have a4 : w*‖b‖ - t*‖a‖ ≤ 2*e := by
    have n1 : ‖w • b‖ = w*‖b‖ := by rw [norm_smul, Real.norm_of_nonneg w0]
    have n2 : ‖t • a‖ = t*‖a‖ := by rw [norm_smul, Real.norm_of_nonneg t0]
    have := norm_sub_norm_le (w • b) (t • a)
    rw [n1, n2, norm_sub_rev] at this
    linarith
  have c1 : (w-t)*‖b‖ ≤ 5*e := by linarith
  refine ⟨c1, ?_⟩
  have e1 : t*‖a-b‖ = ‖(t • a - w • b) + (w-t) • b‖ := by
    rw [← Real.norm_of_nonneg t0, ← norm_smul, Real.norm_of_nonneg t0]
    congr 1
    rw [smul_sub, sub_smul]; abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg wt]
  linarith

/-- With all labels kept a type is one vector. -/
theorem trivial_group {κ : Type*} {c : ι → κ} (h : LostLabels.largest c = 1) :
    LostLabels.renamings c = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  ext i
  have le := Finset.le_sup (f := fun i => (univ.filter fun j => c j = c i).card) (Finset.mem_univ i)
  change _ ≤ LostLabels.largest c at le
  rw [h] at le
  exact Finset.card_le_one.mp le _ (by simpa using hσ i) _ (by simp)

/-- The vector of a type, when all labels are kept. -/
def vec (G : Subgroup (Equiv.Perm ι)) (t : Types G) : Simplex ι := (typeOf_surjective G t).choose

theorem vec_type (t : Types G) : typeOf G (vec G t) = t := (typeOf_surjective G t).choose_spec

theorem vec_eq (hG : G = ⊥) (p : Simplex ι) : (vec G (typeOf G p)).1 = p.1 := by
  obtain ⟨σ, hσ, h⟩ := Quotient.exact (vec_type (typeOf G p))
  rw [hG, Subgroup.mem_bot] at hσ
  subst hσ
  exact funext fun i => h i

theorem vec_dist (hG : G = ⊥) (s t : Types G) : typeDist G s t = ‖(vec G s).1 - (vec G t).1‖ := by
  obtain ⟨q, hq, e⟩ := typeDist_attained (vec G s) t
  rw [vec_type] at e
  rw [e, ← hq, vec_eq hG, dist_eq_norm]

/-- The fitted pair is close to the true one when both match the mean, the first type and the
distance. -/
theorem pair_close [MeasurableSingletonClass (Types G)] (hG : G = ⊥) {x y z y' : Types G} {t w R e : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 1) (e0 : 0 ≤ e) {v : ι → ℝ}
    (hx : typeDist G z x ≤ e)
    (h1 : ‖(vec G z).1 + t • ((vec G y').1 - (vec G z).1) - v‖ ≤ e)
    (h2 : t * |typeDist G y' z - R| ≤ e)
    (h3 : ‖(vec G z).1 + w • ((vec G y).1 - (vec G z).1) - v‖ ≤ e)
    (h4 : w * |typeDist G y z - R| ≤ e) :
    wasserstein G (pair z y' t) (pair x y w) ≤ ENNReal.ofReal (14*e) := by
  rw [vec_dist hG] at h2 h4
  set a := (vec G y').1 - (vec G z).1 with ha
  set b := (vec G y).1 - (vec G z).1 with hb
  have hab : ‖t • a - w • b‖ ≤ 2*e := by
    have e1 : t • a - w • b = ((vec G z).1 + t • a - v) - ((vec G z).1 + w • b - v) := by abel
    rw [e1]; exact (norm_sub_le _ _).trans (by linarith)
  have dab : typeDist G y' y = ‖a-b‖ := by rw [vec_dist hG, ha, hb]; congr 1; abel
  have da : typeDist G y' z = ‖a‖ := vec_dist hG _ _
  have db : typeDist G z y = ‖b‖ := by rw [typeDist_comm, vec_dist hG]
  rcases le_total t w with tw | wt
  · obtain ⟨c1, c2⟩ := displaced t0 tw hab h2 h4
    refine (pair_cost_le t0 tw w1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [dab, db]
    have : (1-w)*typeDist G z x ≤ 1*e := mul_le_mul (by linarith) hx (typeDist_nonneg _ _) zero_le_one
    linarith
  · obtain ⟨c1, c2⟩ := displaced w0 wt (by rw [norm_sub_rev]; exact hab) h4 h2
    refine (pair_cost_ge w0 wt t1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [dab, norm_sub_rev a b]
    have tr := typeDist_triangle y' z x
    rw [da] at tr
    have : (1-t)*typeDist G z x ≤ (1-t)*e := mul_le_mul_of_nonneg_left hx (by linarith)
    have k : (t-w)*typeDist G y' x ≤ (t-w)*(‖a‖+e) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : 0 ≤ w*e := by positivity
    linarith

end LostBudget
