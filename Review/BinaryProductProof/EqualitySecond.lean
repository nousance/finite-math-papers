module

public import Review.BinaryProductProof.EqualityFirst

@[expose] public section

/-!
# Reaching the second projection at equality

A single column and the strict imbalance of the two row sets rule out
s = 3. The strict bound on the fraction of singles keeps (8) strict at
the optimum. It forces p ≥ s − 1 and permits induction at level k − w.
-/

noncomputable section
namespace SignProjection.Hierarchy.Tight

variable {D : Cut} {s k : ℕ} (h : Tight D s k)
include h

lemma at_least_four : 4 ≤ s := by
  have hs := h.big
  by_contra! small
  have eq : s = 3 := by omega
  have r := h.pair_pay
  have limit := h.small_pairs
  rw [eq] at r limit
  norm_num [H] at limit
  omega

lemma positive (F : D.Frame) : 1 ≤ F.w := by
  have lower := h.changed F
  have upper := F.second_cap
  by_contra! no
  rw [show F.w = 0 by omega] at upper
  norm_num at upper
  omega

/-- With only one free single column, the balance bound gives ya ≤ s 2^k.
Two singles would contradict the strict size test. -/
lemma only_single (F : D.Frame) (one : F.w = 1) : D.y = 1 := by
  have cap : D.a₁ ≤ 2 := by simpa [one] using F.second_cap
  have ub := h.balance.trans (Nat.mul_le_mul (h.col_size F) cap)
  by_contra no
  have many : 2 ≤ D.y := by have := h.single; omega
  nlinarith only [ub, h.above, h.ordered, Nat.mul_le_mul_right D.S.a many]

lemma pair_sizes (F : D.Frame) : s*2^k < 2*D.M*2^F.w ∧ s*2^k < 2*D.x*2^F.w := by
  refine ⟨by nlinarith only [h.row_size F, F.first_cap], ?_⟩
  rcases (h.positive F).eq_or_lt with one | two
  · have y := h.only_single F one.symm
    have l := h.large
    have e := half_eq s h.pos
    unfold threshold at e
    rw [D.b_eq, y] at l
    rw [← one]
    nlinarith only [show half s k ≤ 2*D.x by omega, e, show 0 < 2^k by positivity]
  · have many : 4 ≤ 2^F.w := Nat.pow_le_pow_right (show 0 < 2 by decide) two
    have bc : D.S.b < 4*D.x := by
      have few := h.few_singles F
      have low := Nat.mul_le_mul_right D.y h.big
      have := D.b_eq
      omega
    nlinarith only [bc, h.above, Nat.mul_le_mul_left (2*D.x) many]

/-- Unnormalized form of (8). The strict step uses sy < b and a₁ > 0. -/
theorem pay (F : D.Frame) :
    (s-1)*(target s k+s*2^k) <
      (s-1)*(2*D.x*D.a₀) + 2*s*(2*D.x*D.a₁) := by
  have base : target s k+s*2^k ≤ 2*D.x*D.a₀+2*D.S.b*D.a₁ := by
    have g := h.gain
    rw [D.a_eq, D.b_eq, D.c_eq] at g
    rw [← h.exact_product, D.a_eq, D.b_eq]
    nlinarith only [g]
  have strict : (s-1)*D.S.b < s*(2*D.x) := by
    have eq : s = s-1+1 := by have := h.big; omega
    have few := h.few_singles F
    rw [D.b_eq] at few ⊢
    nlinarith only [few, congrArg (· * (2*D.x+D.y)) eq]
  have pos : 0 < 2*D.a₁ := Nat.mul_pos (by decide) D.change.a_pos
  nlinarith only [Nat.mul_le_mul_left (s-1) base, Nat.mul_lt_mul_of_pos_right strict pos]

lemma rank_cap (F : D.Frame) (rank : D.p+F.w+1 = s+k) :
    2*D.x*D.a₀ ≤ D.p*(H s*2^k) := by
  have b : 2*(D.x*D.M) ≤ D.p*2^D.p := D.pairs.zero_bound D.p_eq.le
  rw [← powers ((by decide : 1 ≤ 3).trans h.big) F rank]
  nlinarith only [Nat.mul_le_mul_left (2*D.x) F.first_cap, Nat.mul_le_mul_right (2^F.w) b]

/-- The strict estimate and the paired contribution bound force w ≤ k. -/
theorem rank_floor (F : D.Frame) (rank : D.p+F.w+1 = s+k) : s-1 ≤ D.p := by
  have hs := h.at_least_four
  by_contra! no
  have le : 4*(s-1)*D.p+6*s ≤ 4*(s-1)*s := by
    nlinarith only [Nat.mul_le_mul_left (s-1) (show D.p+2 ≤ s by omega), hs,
      show s = s-1+1 by omega]
  have q : s*(H s*2^k) ≤ target s k+s*2^k := by
    unfold target
    nlinarith only [Nat.zero_le (s*k*2^k), Nat.zero_le (s*2^k)]
  nlinarith only [h.pay F, Nat.mul_le_mul_right (H s*2^k) le,
    Nat.mul_le_mul_left (s-1) (h.rank_cap F rank),
    Nat.mul_le_mul_left s h.small_pairs, Nat.mul_le_mul_left (s-1) q]

/-- The remaining small case s = 4, k = w = 2 also requires M ≥ 4. -/
theorem spacious (F : D.Frame) (rank : D.p+F.w+1 = s+k) (two : 2 ≤ F.w) : 4 ≤ D.M := by
  have le : D.p ≤ D.M := D.p_eq ▸ D.pairs.rank_le_b
  have hs := h.at_least_four
  have p := h.rank_floor F rank
  have b := h.small
  by_contra! small
  have a := h.pay F
  have x := h.small_pairs
  have cap := h.rank_cap F rank
  rw [show s = 4 by omega, show k = 2 by omega] at a x cap
  rw [show D.p = 3 by omega] at cap
  norm_num [target, H] at a x cap
  omega

end SignProjection.Hierarchy.Tight
