module

public import Review.BlocksFitProof.Data
public import Review.LostRiskProof.Lower

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Lower bounds from reports with all labels -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Fit
open Rates

variable {ι : Type*} [Fintype ι]

/-- Sums over lists of results as sums over lists of classes. -/
theorem fiber_sum {J X Q : Type*} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Q] (c : X → Q)
    {P : X → ℝ} (P0 : ∀ x, 0 ≤ P x) (Ψ : (J → Q) → ℝ≥0∞) :
    ∑ y : J → X, ENNReal.ofReal (∏ j, P (y j)) * Ψ (fun j => c (y j)) =
      ∑ d : J → Q, ENNReal.ofReal (∏ j, ∑ x with c x = d j, P x) * Ψ d := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun (y : J → X) j => c (y j))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.prod_univ_sum, ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.prod_nonneg fun _ _ => P0 _,
    Finset.sum_mul]
  refine Finset.sum_congr ?_ fun y hy => ?_
  · ext y
    simp [funext_iff]
  · have h : (fun j => c (y j)) = d := funext fun j => by simpa using Fintype.mem_piFinset.mp hy j
    rw [h]

theorem alike_iff {n : ℕ} (x y : Fin n → ι) :
    LostTypes.alike (G0 ι) x y ↔ ∀ i, count x i = count y i := by
  constructor
  · rintro ⟨σ, hσ, h⟩ i
    rw [G0_one hσ] at h
    exact h i
  · exact fun h => ⟨1, Subgroup.one_mem _, h⟩

theorem chance_class {n : ℕ} (μ' : Measure (LostTypes.Types (G0 ι))) [IsProbabilityMeasure μ']
    (r : Quotient (LostTypes.reportSetoid (G0 ι) n)) :
    ∑ x ∈ @Finset.filter _ (fun x => Quotient.mk (LostTypes.reportSetoid (G0 ι) n) x = r)
      (fun _ => Classical.propDecidable _) univ, one (μ'.map vec) x =
      ∫ t, LostTypes.chance (G0 ι) r.out t ∂μ' := by
  have hμ := up_law μ'
  rw [← event_eq hμ, eventChance, vec_embedding.integral_map]
  refine integral_congr_ae (.of_forall fun t => ?_)
  obtain ⟨p, rfl⟩ := LostTypes.typeOf_surjective _ t
  change _ = ∑ y : Fin n → ι with LostTypes.alike (G0 ι) r.out y, ∏ j, p.1 (y j)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => Quotient.exact (r.out_eq.trans h.symm),
    fun h => (Quotient.sound h).symm.trans r.out_eq⟩

theorem data_sum {b n N M : ℕ} (e : {B : Finset ι // B.card = b} × Fin N ≃ Fin M)
    (F : Data ι b n N → ℝ≥0∞) :
    ∑ d, F d = ∑ y : Fin M → Fin n → ι, F fun B j => y (e (B, j)) := by
  let E : (Fin M → Fin n → ι) ≃ Data ι b n N :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  rw [← Equiv.sum_comp E]
  rfl

/-- For every estimator the largest mean error is at least that of the best estimator with all
labels kept and the same number of groups. -/
theorem lower_any (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧ ∀ (R : Kind (Fin m)),
    (∀ (B : Finset (Fin m)) (n : ℕ) (x y : Fin n → Fin m), kept B n x y → R B n x y) →
    ∀ b n N : ℕ, b ≤ m → 2*h-1 ≤ n → 1 ≤ N → ∀ T : Data (Fin m) b n N → Measure (Fin m → ℝ),
      estimator R T → ∃ μ, isLaw μ ∧ atMost h μ ∧
        ENNReal.ofReal (a * LostRisk.rate 1 h n (m.choose b * N)) ≤ error T μ := by
  obtain ⟨a, a0, ha⟩ := LostRisk.lower m h hm hh
  refine ⟨a/2, by positivity, fun R hR b n N hb hn hN T hT => ?_⟩
  set M := m.choose b * N with hM
  have M1 : 1 ≤ M := Nat.mul_pos (Nat.choose_pos hb) hN
  have cM : Fintype.card ({B : Finset (Fin m) // B.card = b} × Fin N) = Fintype.card (Fin M) := by
    simp [hM]
  let e := Fintype.equivOfCardEq cM
  have l1 := ha id n M (by rw [largest_id (by omega), one_mul]; exact hn) M1
  rw [largest_id (by omega)] at l1
  have down := fun d => (exists_down (hT.1 d))
  choose T' pT eT using down
  let S (d : Fin M → Quotient (LostTypes.reportSetoid (G0 (Fin m)) n)) :
      Measure (LostTypes.Types (G0 (Fin m))) := T' fun B j => (d (e (B, j))).out
  have pos : 0 < a * LostRisk.rate 1 h n M := by
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have m0 : (0:ℝ) < M := by exact_mod_cast M1
    unfold LostRisk.rate
    split_ifs <;> positivity
  have lt : ENNReal.ofReal (a/2 * LostRisk.rate 1 h n M) < ENNReal.ofReal (a * LostRisk.rate 1 h n M) :=
    (ENNReal.ofReal_lt_ofReal_iff pos).mpr (by linarith)
  have l2 := lt.trans_le (l1.trans (iInf₂_le S fun d => pT _))
  rw [lt_iSup_iff] at l2
  obtain ⟨μ', l2⟩ := l2
  rw [lt_iSup_iff] at l2
  obtain ⟨⟨pμ, aμ⟩, l2⟩ := l2
  refine ⟨μ'.map vec, up_law μ', up_atMost aμ, l2.le.trans (le_of_eq ?_)⟩
  have hμ := up_law μ'
  have key := fiber_sum (J := Fin M) (fun x => Quotient.mk (LostTypes.reportSetoid (G0 (Fin m)) n) x)
    (one_nonneg hμ) fun d => LostTypes.wasserstein (G0 (Fin m)) (S d) μ'
  simp only [chance_class] at key
  refine key.symm.trans ?_
  rw [error, data_sum e]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  · congr 1
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
    rfl
  · rw [← wasserstein_eq, eT]
    congr 1
    refine hT.2 _ _ fun B j => hR _ _ _ _ fun i => ?_
    exact (alike_iff _ _).mp (Quotient.mk_out (s := LostTypes.reportSetoid (G0 (Fin m)) n) (y (e (B, j)))) i

end Fit
end ChangingBlocks
