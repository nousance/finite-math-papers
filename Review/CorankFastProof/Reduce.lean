module

public import Review.CorankFastProof.Collect
public import FiniteMath.Corank.Reduction
public import FiniteMath.Corank.GridCount
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-! # From the low orders of a dyadic lift to a list of binary words -/

noncomputable section
namespace CorankFast
open Finset Sparse Matrix
open scoped BigOperators Classical

variable {N k u v J : ℕ}

abbrev Host (J k : ℕ) := Fin k → ZMod (2^J)
abbrev Lifted (N k J : ℕ) := Host J k →+ (Fin N → ZMod (2^J))

/-- Nonzero elements killed by `2^16`. -/
def lowPart (J k : ℕ) : Finset (Host J k) := univ.filter fun z => z ≠ 0 ∧ (2^16 : ℕ) • z = 0

/-- Total contribution of the low orders. -/
def lowSum (V : Lifted N k J) : ℝ := ∑ z ∈ lowPart J k, ∏ i, Grid.b (V z i)

def wt (V : Lifted N k J) (z : Host J k) : ℕ := #{i | V z i ≠ 0}

lemma wt_le (V : Lifted N k J) (z) : wt V z ≤ N := (card_le_univ _).trans (by simp)

lemma low_factor (V : Lifted N k J) {z : Host J k} (hz : z ∈ lowPart J k) :
    ∏ i, Grid.b (V z i) ≤ (2:ℝ)^(-((wt V z : ℝ)/2^37)) := by
  have hz' := (mem_filter.mp hz).2.2
  have hlow (i) : (2^16 : ℕ) • V z i = 0 := by
    have h : (2^16 : ℕ) • V z = 0 := by rw [← map_nsmul, hz', map_zero]
    exact congrFun h i
  have hq : Grid.q 16 ≤ (2:ℝ)^(-(1/2^37 : ℝ)) := by
    have h1 : Grid.q 16 = 1 - 1/2^37 := by unfold Grid.q; norm_num
    rw [h1, Real.rpow_def_of_pos (by norm_num)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have := Real.log_two_lt_d9
    nlinarith
  calc ∏ i, Grid.b (V z i) ≤ ∏ i, if V z i ≠ 0 then Grid.q 16 else 1 := by
        apply prod_le_prod₀ (fun _ _ => Grid.b_nonneg _)
        intro i _
        by_cases hi : V z i ≠ 0
        · rw [ite_eq_left hi]
          exact Grid.b_le_q hi (hlow i)
        · rw [ite_eq_right hi]
          exact Grid.b_le_one _
    _ = Grid.q 16 ^ wt V z := by rw [← prod_filter, prod_const]; rfl
    _ ≤ ((2:ℝ)^(-(1/2^37 : ℝ)))^wt V z := pow_le_pow_left₀ (Grid.q_nonneg _) hq _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      congr 1; ring

lemma wt_sub (V : Lifted N k J) (z z' : Host J k) (i : ℕ) :
    wt V ((2^i : ℕ) • (z - z')) ≤ wt V z + wt V z' := by
  unfold wt
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro j hj
  by_contra h
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at h
  apply (mem_filter.mp hj).2
  rw [map_nsmul, map_sub, Pi.smul_apply, Pi.sub_apply, h.1, h.2, sub_zero, smul_zero]

section Word
variable (hJ : 1 ≤ J) (V : Lifted N k J)

def halfBit : Witness.low (ZMod (2^J)) 1 ≃+ ZMod 2 :=
  (DyadicSubgroups.gridEquiv hJ).symm.trans (ZMod.ringEquivCongr (pow_one 2)).toAddEquiv

/-- Elements of order two become binary words. -/
def word : Witness.low (Host J k) 1 →+ Vec N where
  toFun y i := halfBit hJ ⟨V y.val i, by
    have h : (2^1 : ℕ) • V y.val = 0 := by
      rw [← map_nsmul, show (2^1 : ℕ) • y.val = 0 from y.property, map_zero]
    exact congrFun h i⟩
  map_zero' := by
    funext i
    refine (halfBit hJ).map_eq_zero_iff.mpr (Subtype.ext ?_)
    simp
  map_add' x y := by
    funext i
    rw [Pi.add_apply, ← map_add]
    congr 1
    apply Subtype.ext
    simp

lemma word_ne (y : Witness.low (Host J k) 1) (i) : word hJ V y i ≠ 0 ↔ V y.val i ≠ 0 := by
  rw [not_iff_not]
  change halfBit hJ _ = 0 ↔ _
  rw [(halfBit hJ).map_eq_zero_iff, Subtype.ext_iff]
  rfl

lemma word_weight (y : Witness.low (Host J k) 1) : weight (word hJ V y) = wt V y.val := by
  unfold weight wt
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact word_ne hJ V y i

lemma word_injective {e : Fin k → Fin N} (hp : ∀ z i, V z (e i) = z i) :
    Function.Injective (word hJ V) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  apply Subtype.ext
  funext i
  by_contra h
  refine (word_ne hJ V y (e i)).mpr ?_ (congrFun hy _)
  rw [hp]
  exact h

lemma word_kills {W : SignRank.Square N}
    (hW : ∀ z, Lift.bits (ZMod (2^J)) W *ᵥ V z = 0) (y : Witness.low (Host J k) 1) :
    Kills W (word hJ V y) := by
  let y' (j : Fin N) : Witness.low (ZMod (2^J)) 1 := (halfBit hJ).symm (word hJ V y j)
  have hy' (j) : (y' j).val = V y.val j := by
    change ((halfBit hJ).symm (halfBit hJ _)).val = _
    rw [AddEquiv.symm_apply_apply]
  funext i
  change ∑ j, (if W i j then (1 : ZMod 2) else 0) * word hJ V y j = 0
  have h1 : ∑ j, (if W i j then y' j else 0) = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.val_finsetSum]
    have h2 : ∑ j, (if W i j then (1 : ZMod (2^J)) else 0) * V y.val j = 0 := congrFun (hW y.val) i
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h2
    split_ifs <;> simp [hy']
  have h3 := congrArg (halfBit hJ) h1
  rw [map_sum, map_zero] at h3
  refine Eq.trans (sum_congr rfl fun j _ => ?_) h3
  split_ifs
  · rw [one_mul]
    exact ((halfBit hJ).apply_symm_apply _).symm
  · rw [zero_mul, map_zero]

/-- The words form a space of dimension at most `k`. -/
def words : Submodule (ZMod 2) (Vec N) := AddSubgroup.toZModSubmodule 2 (word hJ V).range

lemma words_card : Nat.card (words hJ V) ≤ 2^k := by
  have h1 : Nat.card (words hJ V) ≤ Nat.card (Witness.low (Host J k) 1) :=
    Nat.card_le_card_of_surjective (word hJ V).rangeRestrict (word hJ V).rangeRestrict_surjective
  have h2 := Witness.card_low (fun _ : Fin k => J) (AddEquiv.refl (Host J k)) (fun _ => hJ)
  rw [pow_one, Fintype.card_fin] at h2
  exact h1.trans h2.le

lemma words_finrank : Module.finrank (ZMod 2) (words hJ V) ≤ k := by
  have h := words_card hJ V
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp h

end Word

end CorankFast
