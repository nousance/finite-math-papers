module

public import Review.BinaryProductProof.EqualitySecond
public import Review.BinaryProductProof.StrictLast

@[expose] public section

/-!
# Excluding equality with a small paired contribution

The paired subsystem satisfies the product bound at level k−w. An
extra single would make the first projection lose too many rows. At
the minimum number of singles, density forces both size bounds to be
equalities, while the complementary range gives a strict product gap.
-/

noncomputable section
namespace SignProjection.Hierarchy

variable {D : Cut} {s k j : ℕ}

private lemma row_cap (F : D.Frame) : D.S.a ≤ (D.M+1)*2^F.w := by
  rw [D.a_eq, add_mul, one_mul]
  exact Nat.add_le_add F.first_cap F.second_cap

/-- When the paired restrictions are dense and the number of singles
is minimal, attaining the target forces both cube bounds to be sharp. -/
theorem dense_saturation (F : D.Frame) (v : Valid s k) (rank : D.p+F.w+1 = s+k)
    (a : half s k < D.S.a) (b : half s k < D.S.b)
    (dense : D.pairs.Dense) (eq : D.y = F.w) (attain : D.S.a*D.S.b = target s k) :
    2*D.x = 2^D.p ∧ D.a₁ = 2^F.w := by
  have m : D.M = D.p := (D.pairs.dense_size dense).trans D.p_eq
  have cap₀ := row_cap F
  rw [m] at cap₀
  have cap₁ : D.S.b ≤ 2^D.p+F.w := by
    rw [D.b_eq, eq, ← D.p_eq]
    exact Nat.add_le_add_right D.pairs.a_bound _
  have prod := (dense_product v rank (a.trans_le cap₀) (b.trans_le cap₁)).trans_eq attain.symm
  have ea := cap₀.antisymm (Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ cap₁).trans prod) D.S.b_pos)
  have eb := cap₁.antisymm (Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ cap₀).trans prod) D.S.a_pos)
  rw [D.b_eq, eq] at eb
  rw [D.a_eq, ← m, add_mul, one_mul] at ea
  exact ⟨Nat.add_right_cancel eb, F.second_cap.antisymm (by have := F.first_cap; omega)⟩

theorem Tight.not_dense (h : Tight D s k) (F : D.Frame) (rank : D.p+F.w+1 = s+k)
    (eq : D.y = F.w) : ¬ D.pairs.Dense := by
  intro dense
  obtain ⟨hx, ha⟩ := dense_saturation F h.toValid rank (h.large.trans_le h.ordered)
    h.large dense eq h.exact_product
  have bound := h.small_pairs
  rw [hx, ha, powers (by have := h.big; omega) F rank] at bound
  have : 0 < H s*2^k := by unfold H; positivity
  omega

namespace Tight

variable (h : Tight D s k)
include h

/-- The rank floor makes the reduced level nonnegative. The hierarchy
applies directly to the paired subsystem. -/
theorem paired_bound (F : D.Frame) (rank : D.p+F.w+1 = s+k) :
    ∃ j, k = j+F.w ∧ 2*D.x*D.M ≤ reduced s j*2^j := by
  have hs := h.big
  have le := h.rank_floor F rank
  obtain ⟨j, split⟩ := Nat.exists_eq_add_of_le' (show F.w ≤ k by omega)
  obtain ⟨a, b⟩ := h.pair_sizes F
  have e : threshold (s-1) j * 2^F.w = s*2^k := by
    unfold threshold
    rw [Nat.sub_add_cancel (by omega), mul_assoc, ← pow_add, ← split]
  have x := Nat.lt_of_mul_lt_mul_right (e.trans_lt b)
  have m := Nat.lt_of_mul_lt_mul_right (e.trans_lt a)
  have cap : D.x*D.M ≤ target (s-1) j :=
    all_levels (s-1) j (by omega) D.pairs (by rw [D.p_eq]; omega) x m
  refine ⟨j, split, ?_⟩
  rw [← reduced_eq (by omega : 2 ≤ s), mul_assoc]
  exact Nat.mul_le_mul_left _ cap

/-- An extra single forces a loss in the paired fibres. -/
theorem no_extra (F : D.Frame) (rank : D.p+F.w+1 = s+k) (split : k = j+F.w)
    (cap : 2*D.x*D.M ≤ reduced s j*2^j) : D.y = F.w := by
  refine le_antisymm (le_of_not_gt fun extra => ?_) F.enough
  have two : 2 ≤ F.w := by
    rcases (h.positive F).eq_or_lt with one | two
    · have := h.only_single F one.symm
      omega
    · exact two
  have loss := F.fibre_loss extra (h.spacious F rank two)
  have bound : 2*D.x*(D.a₀+D.a₁) ≤ reduced s j*2^k := by
    rw [split, pow_add, ← mul_assoc (reduced s j)]
    refine (Nat.mul_le_mul_left _ loss).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ cap
  have gap₂ := extra_gap h.big (show j+2 ≤ k by omega) h.small
  have pay := h.pay F
  change (s-1)*(goal s k*2^k+s*2^k) < _ at pay
  rw [show 2*s = (s-1)+(s+1) by have := h.big; omega] at pay
  nlinarith only [pay, Nat.mul_le_mul_left (s-1) bound, Nat.mul_le_mul_right (2^k) gap₂,
    Nat.mul_le_mul_left (s+1) h.small_pairs]

lemma reduced_pay (F : D.Frame) (split : k = j+F.w)
    (cap : 2*D.x*D.M ≤ reduced s j*2^j) :
    (s-1)*(goal s k+s)*2^j < (s-1)*reduced s j*2^j + 2*s*(2*D.x) := by
  have pay := h.pay F
  change (s-1)*(goal s k*2^k+s*2^k) < _ at pay
  rw [show 2^k = 2^j*2^F.w by rw [split, pow_add]] at pay
  apply Nat.lt_of_mul_lt_mul_right (a := 2^F.w)
  nlinarith only [pay, Nat.mul_le_mul_left ((s-1)*2*D.x) F.first_cap,
    Nat.mul_le_mul_left ((s-1)*2^F.w) cap, Nat.mul_le_mul_left (2*s*2*D.x) F.second_cap]

end Tight

/-- A maximizing cut with singles cannot have both a strict tilt
and paired contribution at most three quarters of the cube. -/
theorem exclude_tight (h : Tight D s k) (F : D.Frame) (rank : D.p+F.w+1 = s+k) : False := by
  obtain ⟨j, split, cap⟩ := h.paired_bound F rank
  have y := h.no_extra F rank split cap
  have hi : 4*(2*D.x) ≤ 3*(H s*2^j) := by
    have e : 2^D.p = H s*2^j := by
      unfold H
      rw [← pow_add, show D.p = s-1+j by have := h.big; omega]
    rw [← e]
    exact le_of_not_gt (fun dense => h.not_dense F rank y (dense_criterion.mpr dense))
  have control := strict_final_interval h.toValid split (h.positive F) hi
    (h.reduced_pay F split cap)
  have less : (D.M+1)*(2*D.x+F.w) < goal s k*2^j := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*D.x)
    rw [← mul_assoc, mul_add (2*D.x) D.M 1, mul_one, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right cap _)).trans_lt control
  refine (ne_of_lt ?_) h.exact_product
  calc
    D.S.a*D.S.b ≤ (D.M+1)*2^F.w*(2*D.x+F.w) := by
      rw [D.b_eq, y]
      exact Nat.mul_le_mul_right _ (row_cap F)
    _ = (D.M+1)*(2*D.x+F.w)*2^F.w := by rw [mul_right_comm]
    _ < goal s k*2^j*2^F.w := Nat.mul_lt_mul_of_pos_right less (by positivity)
    _ = target s k := by rw [mul_assoc, ← pow_add, ← split]; rfl

end SignProjection.Hierarchy
end
