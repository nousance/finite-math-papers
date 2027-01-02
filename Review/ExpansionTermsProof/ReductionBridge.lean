module

public import Review.ExpansionTermsProof.ReductionDefs
public import Review.ExpansionSuppProof.Perp
public import Review.ExpansionProof.OneShapes

@[expose] public section

/-! # The library's objects in the notation of the reduction -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology FiniteMath.Boundary
open scoped Classical ENNReal

variable {m n d : ℕ} {ρ δ : ℝ}

theorem letter_cast (a : Fin 3) : ((FiniteMath.Boundary.letter a : ℤ) : ℝ) = letter a := by
  fin_cases a <;> simp [FiniteMath.Boundary.letter, letter]

theorem word_apply (y : Word m) : Expansion.wordVec y = fun i => letter (y i) :=
  funext fun i => letter_cast (y i)

/-- The library indexes samples by columns. -/
def flipEquiv (m n : ℕ) : Draw m n ≃ Sample m n :=
  ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩

theorem real_flip (x : Draw m n) : realMat (flipEquiv m n x) = real x := by
  ext i j
  exact letter_cast (x i j)

theorem law_flip (ρ δ : ℝ) (x : Draw m n) :
    weight ρ (pos ρ δ) (neg ρ δ) (flipEquiv m n x) = ∏ i, ∏ j, entry ρ δ (x i j) := by
  exact Finset.prod_comm (s := univ) (t := univ)
    (f := fun (j : Fin n) (i : Fin m) => entry ρ δ (x i j))

theorem pr_eq (ρ δ : ℝ) (E : Set (Draw m n)) (P : Sample m n → Prop)
    (h : ∀ x, x ∈ E ↔ P (flipEquiv m n x)) :
    pr ρ δ E = prob ρ (pos ρ δ) (neg ρ δ) P := by
  unfold pr prob
  refine Fintype.sum_equiv (flipEquiv m n) _ _ fun x => ?_
  rw [law_flip]
  exact if_congr (h x) rfl rfl

open Expansion in
theorem mass_eq (ρ δ : ℝ) (H : Relations m) :
    mass ρ δ H = actual ρ (pos ρ δ) (neg ρ δ) (Supp.perp H) := by
  unfold mass actual
  refine sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  rw [Supp.mem_perp, word_apply]
  rfl

open Expansion in
theorem fair_eq (H : Relations m) : mass 0 0 H = fair (Supp.perp H) := by
  rw [mass_eq, show pos 0 0 = 1/2 by norm_num [pos], show Boundary.neg 0 0 = 1/2 by norm_num [Boundary.neg]]
  exact Core.column_fair _

/-- Eventual bounds by every larger exponential give the base. -/
theorem base_le {z : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c, B < c → ∀ᶠ n : ℕ in atTop, |z n| ≤ c ^ n) : base z ≤ ENNReal.ofReal B := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  by_cases ht : a = ⊤
  · rw [ht]
    exact le_top
  obtain ⟨c, hc⟩ : ∃ c : ℝ, a = ENNReal.ofReal c := ⟨a.toReal, (ENNReal.ofReal_toReal ht).symm⟩
  subst hc
  have hBc : B < c := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hB).mp ha
  have hc0 : 0 ≤ c := hB.trans hBc.le
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h c hBc, eventually_ge_atTop 1] with n hn h1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  calc ‖z n‖ₑ ^ (1 / (n : ℝ)) ≤ (ENNReal.ofReal (c ^ n)) ^ (1 / (n : ℝ)) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hn
    _ = ENNReal.ofReal c := by
        rw [ENNReal.ofReal_pow hc0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_one_div_cancel hn', ENNReal.rpow_one]

end FiniteMath.Verification.ExpansionTermsReduction
end
