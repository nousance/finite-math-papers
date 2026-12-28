module

public import Review.BlocksBudgetProof.Equal
public import Review.LostBudgetProof.Lists

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Groups of several sizes: lower bounds -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

variable {ι : Type*} [Fintype ι]

/-- Sums over lists of results as sums over lists of classes, with different sizes. -/
theorem fiber_list {J : Type*} [Fintype J] [DecidableEq J] {X Q : J → Type*} [∀ j, Fintype (X j)]
    [∀ j, Fintype (Q j)] (c : ∀ j, X j → Q j) {P : ∀ j, X j → ℝ} (P0 : ∀ j x, 0 ≤ P j x)
    (Ψ : (∀ j, Q j) → ℝ≥0∞) :
    ∑ y : ∀ j, X j, ENNReal.ofReal (∏ j, P j (y j)) * Ψ (fun j => c j (y j)) =
      ∑ d : ∀ j, Q j, ENNReal.ofReal (∏ j, ∑ x with c j x = d j, P j x) * Ψ d := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun (y : ∀ j, X j) j => c j (y j))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.prod_univ_sum, ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.prod_nonneg fun _ _ => P0 _ _,
    Finset.sum_mul]
  refine Finset.sum_congr ?_ fun y hy => ?_
  · ext y
    simp [funext_iff]
  · have h : (fun j => c j (y j)) = d := funext fun j => by simpa using Fintype.mem_piFinset.mp hy j
    rw [h]

/-- The error for independent groups indexed by J with sizes s. -/
def listError {J : Type*} [Fintype J] [DecidableEq J] {s : J → ℕ} (T : (∀ j, Fin (s j) → ι) → Measure (ι → ℝ))
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ∑ d : ∀ j, Fin (s j) → ι, ENNReal.ofReal (∏ j, one μ (d j)) * wasserstein (T d) μ

theorem list_from_labels {m h k : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {s : J → ℕ}
    (e : Fin k ≃ J) {v : ℝ} (v0 : 0 < v)
    (l1 : ENNReal.ofReal v ≤ LostBudget.riskList (G0 (Fin m)) h fun q => s (e q))
    {T : (∀ j, Fin (s j) → Fin m) → Measure (Fin m → ℝ)} (lT : ∀ d, isLaw (T d))
    (rT : ∀ d d', (∀ j i, count (d j) i = count (d' j) i) → T d = T d') :
    ∃ μ, isLaw μ ∧ atMost h μ ∧ ENNReal.ofReal (v/2) ≤ listError T μ := by
  have down := fun d => (exists_down (lT d))
  choose T' pT eT using down
  let E : (∀ q, Fin (s (e q)) → Fin m) ≃ ∀ j, Fin (s j) → Fin m :=
    Equiv.piCongrLeft (fun j => Fin (s j) → Fin m) e
  have Ea (y : ∀ q, Fin (s (e q)) → Fin m) (q) : E y (e q) = y q :=
    Equiv.piCongrLeft_apply_apply (fun j => Fin (s j) → Fin m) e y q
  let S (d : ∀ q, Quotient (LostTypes.reportSetoid (G0 (Fin m)) (s (e q)))) :
      Measure (LostTypes.Types (G0 (Fin m))) := T' (E fun q => (d q).out)
  have lt : ENNReal.ofReal (v/2) < ENNReal.ofReal v :=
    (ENNReal.ofReal_lt_ofReal_iff v0).mpr (by linarith)
  have l2 := lt.trans_le (l1.trans (iInf₂_le S fun d => pT _))
  rw [lt_iSup_iff] at l2
  obtain ⟨μ', l2⟩ := l2
  rw [lt_iSup_iff] at l2
  obtain ⟨⟨pμ, aμ⟩, l2⟩ := l2
  refine ⟨μ'.map vec, up_law μ', up_atMost aμ, l2.le.trans (le_of_eq ?_)⟩
  have hμ := up_law μ'
  have key := fiber_list (J := Fin k)
    (fun q (x : Fin (s (e q)) → Fin m) => Quotient.mk (LostTypes.reportSetoid (G0 (Fin m)) (s (e q))) x)
    (fun q => one_nonneg hμ) fun d => LostTypes.wasserstein (G0 (Fin m)) (S d) μ'
  simp only [chance_class] at key
  refine key.symm.trans ?_
  rw [listError, ← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  · congr 1
    rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun q _ => by rw [Ea]
  · rw [← wasserstein_eq, eT]
    congr 1
    refine rT _ _ fun j i => ?_
    obtain ⟨q, rfl⟩ := e.surjective j
    rw [Ea, Ea]
    exact (alike_iff _ _).mp
      (Quotient.mk_out (s := LostTypes.reportSetoid (G0 (Fin m)) (s (e q))) (y q)) i

variable {b : ℕ}

/-- Every block gets groups of the sizes l. -/
abbrev DataList (ι : Type*) (b : ℕ) {k : ℕ} (l : Fin k → ℕ) := Blk ι b → ∀ i, Fin (l i) → ι

def estimatorList (R : Kind ι) {k : ℕ} {l : Fin k → ℕ} (T : DataList ι b l → Measure (ι → ℝ)) : Prop :=
  (∀ d, isLaw (T d)) ∧ ∀ d e, (∀ B i, R B.1 (l i) (d B i) (e B i)) → T d = T e

def errorList {k : ℕ} {l : Fin k → ℕ} (T : DataList ι b l → Measure (ι → ℝ)) (μ : Measure (ι → ℝ)) :
    ℝ≥0∞ :=
  ∑ d, ENNReal.ofReal (∏ B, ∏ i, ∫ p, ∏ t, p (d B i t) ∂μ) * wasserstein (T d) μ

def riskList (R : Kind ι) (b h : ℕ) {k : ℕ} (l : Fin k → ℕ) : ℝ≥0∞ :=
  ⨅ (T : DataList ι b l → Measure (ι → ℝ)) (_ : estimatorList R T),
    ⨆ (μ : Measure (ι → ℝ)) (_ : isLaw μ ∧ atMost h μ), errorList T μ

def riskAny (R : Kind ι) (b h T : ℕ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (l : Fin k → ℕ) (_ : (∀ i, 1 ≤ l i) ∧ (Fintype.card ι).choose b * ∑ i, l i ≤ T),
    riskList R b h l

/-- The groups have the sizes l and random blocks. -/
abbrev DrawnList (ι : Type*) (b : ℕ) {k : ℕ} (l : Fin k → ℕ) := ∀ i, Blk ι b × (Fin (l i) → ι)

def drawnEstimatorList (R : Kind ι) {k : ℕ} {l : Fin k → ℕ} (T : DrawnList ι b l → Measure (ι → ℝ)) : Prop :=
  (∀ d, isLaw (T d)) ∧ ∀ d e, (∀ i, (d i).1 = (e i).1 ∧ R (d i).1.1 (l i) (d i).2 (e i).2) → T d = T e

def drawnErrorList (w : Blk ι b → ℝ) {k : ℕ} {l : Fin k → ℕ} (T : DrawnList ι b l → Measure (ι → ℝ))
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ∑ d : DrawnList ι b l,
    ENNReal.ofReal (∏ i, (w (d i).1 * ∫ p, ∏ t, p ((d i).2 t) ∂μ)) * wasserstein (T d) μ

def riskDrawnList (R : Kind ι) (w : Blk ι b → ℝ) (h : ℕ) {k : ℕ} (l : Fin k → ℕ) : ℝ≥0∞ :=
  ⨅ (T : DrawnList ι b l → Measure (ι → ℝ)) (_ : drawnEstimatorList R T),
    ⨆ (μ : Measure (ι → ℝ)) (_ : isLaw μ ∧ atMost h μ), drawnErrorList w T μ

def riskDrawnAny (R : Kind ι) (w : Blk ι b → ℝ) (h T : ℕ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (l : Fin k → ℕ) (_ : (∀ i, 1 ≤ l i) ∧ ∑ i, l i ≤ T), riskDrawnList R w h l

def sizes (b : ℕ) {k : ℕ} (l : Fin k → ℕ) (x : Blk ι b × Fin k) : ℕ := l x.2

def pairs {k : ℕ} (l : Fin k → ℕ) : DataList ι b l ≃ ∀ x : Blk ι b × Fin k, Fin (sizes b l x) → ι where
  toFun d x := d x.1 x.2
  invFun d B i := d (B, i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem listError_pairs {k : ℕ} [DecidableEq (Blk ι b × Fin k)] {l : Fin k → ℕ} (S : DataList ι b l → Measure (ι → ℝ))
    (μ : Measure (ι → ℝ)) : listError (fun d => S ((pairs l).symm d)) μ = errorList S μ := by
  refine (Equiv.sum_comp (pairs (ι := ι) (b := b) l) _).symm.trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  have e2 : ∏ x, one μ (pairs l d x) = ∏ B, ∏ i, ∫ p, ∏ t, p (d B i t) ∂μ := Fintype.prod_prod_type _
  rw [e2]; rfl

/-- A labelled lower bound for all designs is one for balanced blocks. -/
theorem any_balanced {m h T : ℕ} {v : ℝ} (v0 : 0 < v)
    (l1 : ENNReal.ofReal v ≤ LostBudget.riskAny (G0 (Fin m)) h T) {R : Kind (Fin m)}
    (hR : R = lost ∨ R = pooled) (b : ℕ) : ENNReal.ofReal (v/2) ≤ riskAny R b h T := by
  refine le_iInf fun k => le_iInf fun l => le_iInf fun ⟨p, hl⟩ => le_iInf₂ fun S hS => ?_
  obtain ⟨k', ⟨e⟩⟩ : ∃ k', Nonempty (Fin k' ≃ Blk (Fin m) b × Fin k) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  have tot : ∑ q, sizes b l (e q) ≤ T := by
    rw [Equiv.sum_comp e (sizes b l), Fintype.sum_prod_type]
    simp only [sizes, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_finset_len]; exact hl
  have b1 : ENNReal.ofReal v ≤ LostBudget.riskList (G0 (Fin m)) h fun q => sizes b l (e q) :=
    l1.trans (iInf_le_of_le k' (iInf_le_of_le (fun q => sizes b l (e q)) (iInf_le _ ⟨fun q => p _, tot⟩)))
  obtain ⟨μ, lμ, aμ, f⟩ := list_from_labels e v0 b1 (T := fun d => S ((pairs l).symm d))
    (fun d => hS.1 _) fun d d' h => hS.2 _ _ fun B i => kept_kind hR _ _ _ _ (h (B, i))
  exact le_iSup₂_of_le μ ⟨lμ, aμ⟩ (f.trans (listError_pairs S μ).le)

/-- A labelled lower bound for all designs is one for random blocks. -/
theorem any_drawn {m h T b : ℕ} {v : ℝ} (v0 : 0 < v)
    (l1 : ENNReal.ofReal v ≤ LostBudget.riskAny (G0 (Fin m)) h T) {R : Kind (Fin m)}
    (hR : R = lost ∨ R = pooled) {w : Blk (Fin m) b → ℝ} (hw : weights w) :
    ENNReal.ofReal (v/2) ≤ riskDrawnAny R w h T := by
  refine le_iInf fun k => le_iInf fun l => le_iInf fun ⟨p, hl⟩ => le_iInf₂ fun S hS => ?_
  have b1 : ENNReal.ofReal v ≤ LostBudget.riskList (G0 (Fin m)) h fun q => l (Equiv.refl _ q) :=
    l1.trans (iInf_le_of_le _ (iInf_le_of_le l (iInf_le _ ⟨p, hl⟩)))
  let join (β : Fin k → Blk (Fin m) b) (y : ∀ i, Fin (l i) → Fin m) : DrawnList (Fin m) b l :=
    fun i => (β i, y i)
  let M (y : ∀ i, Fin (l i) → Fin m) : Measure (Fin m → ℝ) :=
    ∑ β : Fin k → Blk (Fin m) b, ENNReal.ofReal (∏ j, w (β j)) • S (join β y)
  have w0 (β : Fin k → Blk (Fin m) b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
  have mean (y) {μ : Measure (Fin m → ℝ)} (hμ : isLaw μ) :=
    wasserstein_mean w0 (weights_total hw k) (fun β => hS.1 (join β y)) hμ
  have β0 : Blk (Fin m) b := Classical.choice (by
    by_contra k
    rw [not_nonempty_iff] at k
    have := hw.2
    simp at this)
  obtain ⟨μ, lμ, aμ, f⟩ := list_from_labels (Equiv.refl _) v0 b1 (T := M)
    (fun y => (mean y (hS.1 (join (fun _ => β0) y))).1) fun d d' h => by
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      exact hS.2 _ _ fun j => ⟨rfl, kept_kind hR _ _ _ _ (h j)⟩
  refine le_iSup₂_of_le μ ⟨lμ, aμ⟩ (f.trans ?_)
  let C : (Fin k → Blk (Fin m) b) × (∀ i, Fin (l i) → Fin m) ≃ DrawnList (Fin m) b l :=
    ⟨fun x i => (x.1 i, x.2 i), fun d => (fun i => (d i).1, fun i => (d i).2), fun _ => rfl, fun _ => rfl⟩
  have e1 : drawnErrorList w S μ = ∑ β : Fin k → Blk (Fin m) b, ∑ y : ∀ i, Fin (l i) → Fin m,
      ENNReal.ofReal (∏ j, w (β j)) * (ENNReal.ofReal (∏ j, one μ (y j)) * wasserstein (S (join β y)) μ) := by
    rw [drawnErrorList, ← Equiv.sum_comp C, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (w0 β)]
    congr 2
    exact Finset.prod_mul_distrib
  rw [e1, listError, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => (mul_le_mul_right (mean y lμ).2 _).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

end Budget
end ChangingBlocks
