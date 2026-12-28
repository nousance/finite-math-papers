module

public import Review.Tikhomirov.Prob
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite assembly of relation labels

This module supplies the probability identities and Bonferroni estimate used
in the near-fair, second-scale, and third-scale notes. The conclusions concern
the actual Bernoulli product weights of `Review.Tikhomirov.Defs`.

No asymptotic remainder estimate is assumed or proved here. In particular,
the last theorem bounds the error between a union of columnwise label events
and its first moment by the explicitly defined intersections of those labels.
-/

namespace NearFair

open Finset Tikhomirov
open scoped Classical

noncomputable section

theorem ind_forall_eq_prod {ι : Type*} [Fintype ι] (P : ι → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  classical
  by_cases h : ∀ i, P i
  · rw [ind_of h]
    symm
    exact prod_eq_one fun i _ => ind_of (h i)
  · rw [ind_of_not h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    exact prod_eq_zero (mem_univ i) (ind_of_not hi)

/-- Independent coordinates multiply probabilities, including zero-dimensional
products. Normalization is unnecessary for this exact algebraic identity. -/
theorem prob_piW_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (μ : ∀ i, α i → ℝ) (P : ∀ i, α i → Prop) :
    prob (piW μ) (fun ω => ∀ i, P i (ω i)) = ∏ i, prob (μ i) (P i) := by
  unfold prob
  simp_rw [ind_forall_eq_prod]
  exact sum_piW_mul_prod μ (fun i a => ind (P i a))

/-- Transposing a Boolean array is a bijection on the finite sample spaces. -/
def transposeEquiv (ι κ : Type*) : (ι → κ → Bool) ≃ (κ → ι → Bool) where
  toFun M j i := M i j
  invFun M i j := M j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem bernMat_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) (M : ι → κ → Bool) :
    bernMat p κ ι (transposeEquiv ι κ M) = bernMat p ι κ M := by
  unfold bernMat bernVec piW
  exact prod_comm

/-- A label described by a set of allowed column patterns holds in every
column. This is the event used by each copy, circuit, and theta label. -/
def columnEvent {ι κ : Type*} (P : (ι → Bool) → Prop) (M : ι → κ → Bool) : Prop :=
  ∀ j, P (fun i => M i j)

def columnMass {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (P : (ι → Bool) → Prop) : ℝ :=
  prob (bernVec p ι) P

/-- The probability of a columnwise relation label is its single-column
mass to the number of columns. This is an identity for every real `p`. -/
theorem prob_columnEvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (p : ℝ) (P : (ι → Bool) → Prop) :
    prob (bernMat p ι κ) (columnEvent P) = columnMass p P ^ Fintype.card κ := by
  classical
  have htranspose : prob (bernMat p ι κ) (columnEvent P) =
      prob (bernMat p κ ι) (fun M => ∀ j, P (M j)) := by
    unfold prob
    calc
      (∑ M : ι → κ → Bool, bernMat p ι κ M * ind (columnEvent P M)) =
          ∑ M : ι → κ → Bool,
            bernMat p κ ι (transposeEquiv ι κ M) *
              ind (∀ j, P (transposeEquiv ι κ M j)) := by
        apply sum_congr rfl
        intro M _
        rw [bernMat_transpose]
        rfl
      _ = ∑ M : κ → ι → Bool, bernMat p κ ι M * ind (∀ j, P (M j)) :=
        (transposeEquiv ι κ).sum_comp (fun M : κ → ι → Bool =>
          bernMat p κ ι M * ind (∀ j, P (M j)))
  rw [htranspose]
  change prob (piW (fun _ : κ => bernVec p ι)) (fun M => ∀ j, P (M j)) = _
  rw [prob_piW_forall]
  simp [columnMass]

theorem prob_columnEvent_inter {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (p : ℝ) (P Q : (ι → Bool) → Prop) :
    prob (bernMat p ι κ) (fun M => columnEvent P M ∧ columnEvent Q M) =
      columnMass p (fun x => P x ∧ Q x) ^ Fintype.card κ := by
  rw [← prob_columnEvent (κ := κ) p (fun x => P x ∧ Q x)]
  apply prob_congr
  intro M
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-- Pointwise first-moment error, bounded by the ordered distinct pairs.
Using ordered pairs avoids choosing an order on the label type; the harmless
factor two is absorbed in all remainder constants of the notes. -/
theorem ind_firstMoment_error {Λ : Type*} [DecidableEq Λ]
    (s : Finset Λ) (P : Λ → Prop) :
    (∑ i ∈ s, ind (P i)) - ind (∃ i ∈ s, P i) ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, ind (P i ∧ P j) := by
  classical
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨k, hk, hPk⟩ := h
    have hex : ∃ i ∈ s, P i := ⟨k, hk, hPk⟩
    rw [ind_of hex]
    have hsum : (∑ i ∈ s, ind (P i)) - 1 = ∑ j ∈ s.erase k, ind (P j) := by
      have h := sum_erase_add s (fun i => ind (P i)) hk
      rw [ind_of hPk] at h
      linarith
    rw [hsum]
    have heq : ∑ j ∈ s.erase k, ind (P j) =
        ∑ j ∈ s.erase k, ind (P k ∧ P j) := by
      apply sum_congr rfl
      intro j _
      exact ind_congr (and_iff_right hPk).symm
    rw [heq]
    exact single_le_sum (f := fun i => ∑ j ∈ s.erase i, ind (P i ∧ P j))
      (fun i _ => sum_nonneg fun j _ => ind_nonneg _) hk
  · rw [ind_of_not h]
    have hz : ∑ i ∈ s, ind (P i) = 0 := by
      apply sum_eq_zero
      intro i hi
      exact ind_of_not (fun hPi => h ⟨i, hi, hPi⟩)
    rw [hz, sub_zero]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => ind_nonneg _

/-- Bonferroni error for any finite collection of events under nonnegative
weights. No independence among label events is asserted. -/
theorem prob_firstMoment_error {Ω Λ : Type*} [Fintype Ω] [DecidableEq Λ]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (s : Finset Λ) (E : Λ → Ω → Prop) :
    |prob μ (fun ω => ∃ i ∈ s, E i ω) - ∑ i ∈ s, prob μ (E i)| ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, prob μ (fun ω => E i ω ∧ E j ω) := by
  classical
  have hupper := prob_exists_le hμ s E
  rw [abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub]
  have hpoint := fun ω =>
    mul_le_mul_of_nonneg_left (ind_firstMoment_error s (fun i => E i ω)) (hμ ω)
  have hsum := sum_le_sum (fun ω (_ : ω ∈ (univ : Finset Ω)) => hpoint ω)
  unfold prob
  simp_rw [mul_sub, mul_sum] at hsum
  rw [sum_sub_distrib, sum_comm] at hsum
  have hr : (∑ ω : Ω, ∑ i ∈ s, ∑ j ∈ s.erase i, μ ω * ind (E i ω ∧ E j ω)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ ω : Ω, μ ω * ind (E i ω ∧ E j ω) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  rw [hr] at hsum
  exact hsum

/-- The first moment is the exact sum of the single-column masses raised
to the number of columns; its error is bounded by the same expression for
the pairwise intersections. This is the common assembly step at all scales. -/
theorem structured_firstMoment_error {ι κ Λ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq Λ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset Λ) (P : Λ → (ι → Bool) → Prop) :
    |prob (bernMat p ι κ) (fun M => ∃ l ∈ s, columnEvent (P l) M) -
        ∑ l ∈ s, columnMass p (P l) ^ Fintype.card κ| ≤
      ∑ l ∈ s, ∑ l' ∈ s.erase l,
        columnMass p (fun x => P l x ∧ P l' x) ^ Fintype.card κ := by
  have h := prob_firstMoment_error (isLaw_bernMat hp0 hp1 ι κ).nonneg s
    (fun l => columnEvent (P l))
  simpa only [prob_columnEvent, prob_columnEvent_inter] using h

end

end NearFair
