module

public import Review.NearFair.Profiles.LeadingCount
public import Review.NearFair.Profiles.LeadingPairMass
public import Review.NearFair.Profiles.MotifQuadratic
public import Review.NearFair.CopyPartitionFirstMoment

@[expose] public section

namespace NearFair.Profiles
open Finset Tikhomirov
open scoped Classical
noncomputable section

/-- The one-pair orientation sum across all columns. -/
def pairPowerSum (p : ℝ) (n : ℕ) : ℝ :=
  (p^2+(1-p)^2)^n + (2*p*(1-p))^n

/-- The common bound for a centrally symmetric copy label at fixed defect. -/
theorem copyLevel_mass_quadratic {n k : ℕ} (l : CopyLevelLabel n k)
    {d : ℝ} (hd : |d| ≤ 1/2) :
    columnMass (1/2+d) (copyPartitionPattern l.val) ≤
      (1/2:ℝ)^k * (1+4*(3:ℝ)^(2*k)*d^2) := by
  have h := columnMass_quadratic_bound_on (copyActiveSupport l.val)
    (copyPartitionPattern l.val) (fun x y hxy => copyPartitionPattern_depends_on_activeSupport l.val hxy)
    (fun x => copyPartitionPattern_complement l.val x)
    (show (copyActiveSupport l.val).card ≤ 2*k by
      simpa only [l.property] using card_copyActiveSupport_le l.val) hd
  simpa only [copyLevel_mass_half] using h

abbrev BadUnsignedCopyLabel (n k : ℕ) :=
  {r : UnsignedCopyLevelLabel n k // ¬ UnsignedPairsOnly r.val}

def badUnsignedToSigned {n k : ℕ} (r : BadUnsignedCopyLabel n k) : BadCopyLevelLabel n k :=
  ⟨signedCopyLevel r.val (fun _ => false), by
    intro h
    exact r.property ((unsignedPairsOnly_iff_signed r.val.val (fun _ => false)).mpr h)⟩

theorem badUnsignedToSigned_injective {n k : ℕ} :
    Function.Injective (badUnsignedToSigned (n:=n) (k:=k)) := by
  intro r s he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun l : BadCopyLevelLabel n k => copyParent l.val.val) he

theorem card_badUnsignedCopyLabel_le (n k : ℕ) (hn : 1≤n) :
    Fintype.card (BadUnsignedCopyLabel n k) ≤ k*2^k*k^k*n^(2*k-1) :=
  (Fintype.card_le_of_injective badUnsignedToSigned badUnsignedToSigned_injective).trans
    (card_badCopyLevelLabel_le n k hn)

theorem copyOrientation_power_sum_upper {n k : ℕ} (r : UnsignedCopyLevelLabel n k)
    {d : ℝ} (hd : |d|≤1/2) :
    (∑ σ : UnsignedNonroot r.val → Bool,
      columnMass (1/2+d) (copyPartitionPattern (signedCopyPartition r.val σ))^n) ≤
      (2:ℝ)^k * ((1/2:ℝ)^k * (1+4*(3:ℝ)^(2*k)*d^2))^n := by
  have hp0 : 0≤1/2+d := by linarith [(abs_le.mp hd).1]
  have hp1 : 1/2+d≤1 := by linarith [(abs_le.mp hd).2]
  calc
    _ ≤ ∑ _σ : UnsignedNonroot r.val → Bool,
        ((1/2:ℝ)^k * (1+4*(3:ℝ)^(2*k)*d^2))^n := by
      apply sum_le_sum
      intro σ _
      exact pow_le_pow_left₀
        (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _)
        (copyLevel_mass_quadratic (signedCopyLevel r σ) hd) n
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
        card_unsignedNonroot, r.property, Nat.cast_pow, Nat.cast_ofNat]

/-- Replacing every unsigned copy partition by the pair orientation sum
has an error supported only on the lower-degree nonpair labels. -/
theorem leadingMoment_pair_comparison {n k : ℕ} {d : ℝ} (hd : |d|≤1/2) :
    |copyLevelSquareFirstMoment (1/2+d) n k -
      2*(Fintype.card (UnsignedCopyLevelLabel n k) : ℝ) * (pairPowerSum (1/2+d) n)^k| ≤
    2*(Fintype.card (BadUnsignedCopyLabel n k) : ℝ) *
      ((2:ℝ)^k * ((1/2:ℝ)^k * (1+4*(3:ℝ)^(2*k)*d^2))^n +
        (pairPowerSum (1/2+d) n)^k) := by
  have hp0 : 0≤1/2+d := by linarith [(abs_le.mp hd).1]
  have hp1 : 1/2+d≤1 := by linarith [(abs_le.mp hd).2]
  let f : UnsignedCopyLevelLabel n k → ℝ := fun r =>
    (∑ σ : UnsignedNonroot r.val → Bool,
      columnMass (1/2+d) (copyPartitionPattern (signedCopyPartition r.val σ))^n) -
        (pairPowerSum (1/2+d) n)^k
  let U : ℝ := (2:ℝ)^k * ((1/2:ℝ)^k * (1+4*(3:ℝ)^(2*k)*d^2))^n +
        (pairPowerSum (1/2+d) n)^k
  have hpair : 0≤(pairPowerSum (1/2+d) n)^k := by
    apply pow_nonneg
    unfold pairPowerSum
    exact add_nonneg (pow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
      (pow_nonneg (by positivity) _)
  have hbound (r : UnsignedCopyLevelLabel n k) :
      |f r| ≤ if ¬ UnsignedPairsOnly r.val then U else 0 := by
    by_cases hr : UnsignedPairsOnly r.val
    · simp only [hr, not_true_eq_false, ↓reduceIte, f]
      rw [signedCopyLevel_pair_power_sum (1/2+d) r hr]
      simp [pairPowerSum]
    · simp only [hr, not_false_eq_true, ↓reduceIte]
      have hnon : 0≤∑ σ : UnsignedNonroot r.val → Bool,
          columnMass (1/2+d) (copyPartitionPattern (signedCopyPartition r.val σ))^n := by
        exact sum_nonneg (fun σ _ => pow_nonneg
          (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _) n)
      exact (abs_sub_le _ 0 _).trans (by
        rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hnon, abs_of_nonneg hpair]
        dsimp only [U]
        linarith [copyOrientation_power_sum_upper r hd])
  have hsum : |∑ r, f r| ≤ (Fintype.card (BadUnsignedCopyLabel n k) : ℝ)*U := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun r _ => hbound r)).trans_eq
    simp only [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Fintype.card_subtype (fun r : UnsignedCopyLevelLabel n k =>
      ¬ UnsignedPairsOnly r.val)).symm
  have he : copyLevelSquareFirstMoment (1/2+d) n k -
      2*(Fintype.card (UnsignedCopyLevelLabel n k) : ℝ)*(pairPowerSum (1/2+d) n)^k =
      2*∑ r, f r := by
    rw [copyLevelSquareFirstMoment_orientations]
    simp only [f, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  simpa only [U, mul_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤2)

end
end NearFair.Profiles
