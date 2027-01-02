module

public import Review.NearFair.Profiles.MotifProduct
public import Review.NearFair.CopyLabels

@[expose] public section

/-!
# Quadratic perturbation of centrally symmetric Boolean events

This applies to the actual Bernoulli product weights. Its constant depends
only on the number of coordinates determining the event, not on the ambient
dimension or on the particular event. It is therefore uniform over every
fixed-defect copy/circuit/theta label.
-/

namespace NearFair.Profiles

open Finset Tikhomirov

noncomputable section

def complementEquiv (ι : Type*) : (ι → Bool) ≃ (ι → Bool) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem bernVec_bias_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℝ) (x : ι → Bool) :
    bernVec (1 / 2 + d) ι x =
      (1 / 2 : ℝ) ^ Fintype.card ι *
        ∏ i, (1 + (2 * d) * (if x i then (1 : ℝ) else -1)) := by
  unfold bernVec piW
  rw [show (1 / 2 : ℝ) ^ Fintype.card ι = ∏ _i : ι, (1 / 2 : ℝ) by simp,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases x i <;> simp only [bern, Bool.false_eq_true, reduceIte] <;> ring

theorem bernVec_complement_pair_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℝ} (hd : |d| ≤ 1 / 2) (x : ι → Bool) :
    bernVec (1 / 2 + d) ι x + bernVec (1 / 2 + d) ι (complementEquiv ι x) ≤
      2 * (1 / 2 : ℝ) ^ Fintype.card ι *
        (1 + 4 * (3 : ℝ) ^ Fintype.card ι * d ^ 2) := by
  have hu : |2 * d| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have ha (i : ι) (_ : i ∈ (univ : Finset ι)) :
      |if x i then (1 : ℝ) else -1| ≤ 1 := by cases x i <;> norm_num
  have h := product_complement_pair_bound univ
    (fun i => if x i then (1 : ℝ) else -1) hu ha
  have he (i : ι) :
      (if complementEquiv ι x i then (1 : ℝ) else -1) =
        -(if x i then (1 : ℝ) else -1) := by
    cases hxi : x i <;> simp [complementEquiv, hxi]
  rw [bernVec_bias_factor, bernVec_bias_factor]
  simp only [he, mul_neg, ← sub_eq_add_neg]
  have h' := mul_le_mul_of_nonneg_left h
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Fintype.card ι))
  simp only [card_univ] at h'
  convert h' using 1 <;> ring

theorem columnMass_quadratic_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Bool) → Prop)
    (hP : ∀ x, P (complementEquiv ι x) ↔ P x)
    {d : ℝ} (hd : |d| ≤ 1 / 2) :
    columnMass (1 / 2 + d) P ≤ columnMass (1 / 2) P *
      (1 + 4 * (3 : ℝ) ^ Fintype.card ι * d ^ 2) := by
  classical
  have hsum : (∑ x, bernVec (1 / 2 + d) ι (complementEquiv ι x) * ind (P x)) =
      columnMass (1 / 2 + d) P := by
    have h := (complementEquiv ι).sum_comp
      (fun x => bernVec (1 / 2 + d) ι x * ind (P x))
    simpa only [columnMass, prob, ind_congr (hP _)] using h
  have hupper := sum_le_sum (s := univ) fun x (_ : x ∈ (univ : Finset (ι → Bool))) =>
    mul_le_mul_of_nonneg_right (bernVec_complement_pair_bound hd x) (ind_nonneg (P x))
  have hfair : (∑ x, (1 / 2 : ℝ) ^ Fintype.card ι * ind (P x)) =
      columnMass (1 / 2) P := by
    simp only [columnMass, prob, Consequences.bernVec_half]
  simp only [add_mul, sum_add_distrib] at hupper
  rw [hsum] at hupper
  have hr : (∑ x, (2 * (1 / 2 : ℝ) ^ Fintype.card ι *
      (1 + 4 * (3 : ℝ) ^ Fintype.card ι * d ^ 2)) * ind (P x)) =
        2 * columnMass (1 / 2) P *
          (1 + 4 * (3 : ℝ) ^ Fintype.card ι * d ^ 2) := by
    rw [← hfair]
    simp_rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro x _
    ring
  rw [hr] at hupper
  change columnMass (1 / 2 + d) P + columnMass (1 / 2 + d) P ≤ _ at hupper
  linarith

/-- An event determined by at most `M` coordinates has a dimension-free
quadratic bound when it is invariant under simultaneous bit complementation. -/
theorem columnMass_quadratic_bound_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (P : (ι → Bool) → Prop)
    (hdepends : ∀ x y, (∀ i ∈ s, x i = y i) → (P x ↔ P y))
    (hP : ∀ x, P (complementEquiv ι x) ↔ P x)
    {M : ℕ} (hM : s.card ≤ M) {d : ℝ} (hd : |d| ≤ 1 / 2) :
    columnMass (1 / 2 + d) P ≤ columnMass (1 / 2) P *
      (1 + 4 * (3 : ℝ) ^ M * d ^ 2) := by
  classical
  let fill : (s → Bool) → (ι → Bool) := fun x i => if hi : i ∈ s then x ⟨i, hi⟩ else false
  let Q : (s → Bool) → Prop := fun x => P (fill x)
  have hrestrict (x : ι → Bool) : P x ↔ Q (fun i => x i) :=
    hdepends _ _ (fun i hi => by simp [fill, hi])
  have hQ (x : s → Bool) : Q (complementEquiv s x) ↔ Q x := by
    have he : P (fill (complementEquiv s x)) ↔ P (complementEquiv ι (fill x)) :=
      hdepends _ _ (fun i hi => by simp [fill, complementEquiv, hi])
    exact he.trans (hP _)
  have heq (p : ℝ) : columnMass p P = columnMass p Q := by
    calc
      columnMass p P = columnMass p (fun x : ι → Bool => Q (fun i : s => x i)) :=
        prob_congr _ hrestrict
      _ = columnMass p Q := columnMass_embedding p (Function.Embedding.subtype _) Q
  rw [heq, heq]
  apply (columnMass_quadratic_bound Q hQ hd).trans
  have hc : Fintype.card s ≤ M := by simpa using hM
  have hp : (3 : ℝ) ^ Fintype.card s ≤ 3 ^ M := pow_le_pow_right₀ (by norm_num) hc
  have hnonneg : 0 ≤ columnMass (1 / 2) Q :=
    prob_nonneg (isLaw_bernVec (by norm_num) (by norm_num) s).nonneg Q
  gcongr

end

end NearFair.Profiles
