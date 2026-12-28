module

public import Review.BinaryProductProof.SecondProjection
public import Review.BinaryProductProof.DenseSizes

@[expose] public section

/-!
# The last cases at the second projection

Extra singles force a loss in the paired fibres. With exactly w singles
we can work directly with the fraction of possible paired restrictions.
-/

noncomputable section
namespace SignProjection.Hierarchy

variable {D : Cut} {s k j z w : ℕ}

lemma base_interval (v : Valid s k) (hi : 4*z ≤ 3*H s)
    (pay : (s-1)*(goal s k+s) < (s-1)*reduced s 0 + 2*s*z) :
    (reduced s 0 + z)*(z+k) ≤ z*goal s k := by
  have hs := v.big
  have hk := v.small
  have e : s = s-1+1 := by omega
  have floor : s*k ≤ H s+s := by
    nlinarith only [low_bound hs,Nat.mul_le_mul_left s (show k ≤ s-3+1 by omega)]
  have low : (s-1)*k ≤ z := by
    by_contra! no
    unfold goal reduced at pay
    nlinarith only [pay,Nat.mul_le_mul_left (s-1) floor,Nat.mul_le_mul_left s no.le,
      congrArg (· * ((s-1)*H s)) e]
  have top : z ≤ H s := by omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le low
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le top
  unfold reduced goal
  have prod : z*z+(s-1)*k*H s ≤ z*H s+(s-1)*k*z := by
    rw [hu,ht]
    nlinarith only [Nat.zero_le (t*u)]
  nlinarith only [prod,congrArg (· * (z*(H s+k))) e]

lemma final_interval (v : Valid s k) (split : k = j+w) (hw : 1 ≤ w)
    (hi : 4*z ≤ 3*(H s*2^j))
    (pay : (s-1)*(goal s k+s)*2^j < (s-1)*reduced s j*2^j + 2*s*z) :
    (reduced s j*2^j+z)*(z+w) ≤ z*goal s k*2^j := by
  by_cases zero : j = 0
  · subst j
    simp only [zero_add] at split
    subst w
    simp only [pow_zero,mul_one] at hi pay ⊢
    exact base_interval v hi pay
  have hj : 1 ≤ j := by omega
  have lo : 3*(H s*2^j) ≤ 8*z := by
    have bound := gap v.big (show j+1 ≤ k by omega) v.small
    by_contra! no
    nlinarith only [pay,Nat.mul_le_mul_right (2^j) bound,Nat.mul_le_mul_left s no.le]
  subst k
  exact interval_second v.big hj hw v.small lo hi

/-- Density forces M = p. For the upper bound, it is enough that the
number of singles equals the size of the chosen complement. -/
theorem dense_finish (F : D.Frame) (v : Valid s k) (rank : D.p+F.w+1 = s+k)
    (a : half s k < D.S.a) (b : half s k < D.S.b)
    (dense : D.pairs.Dense) (eq : D.y = F.w) : D.S.a*D.S.b ≤ target s k := by
  have m : D.M = D.p := (D.pairs.dense_size dense).trans D.p_eq
  have cap₀ : D.S.a ≤ (D.p+1)*2^F.w := by
    rw [D.a_eq,← m]
    nlinarith only [F.first_cap,F.second_cap]
  have cap₁ : D.S.b ≤ 2^D.p+F.w := by
    rw [D.b_eq,eq,← D.p_eq]
    exact Nat.add_le_add_right D.pairs.a_bound _
  exact (Nat.mul_le_mul cap₀ cap₁).trans (dense_product v rank (a.trans_le cap₀) (b.trans_le cap₁))

lemma dense_criterion : D.pairs.Dense ↔ 3*2^D.p < 4*(2*D.x) := by
  unfold System.Dense
  rw [D.p_eq, D.pairs.card_a]
  rfl

lemma small_contribution (F : D.Frame) (v : Valid s k) (rank : D.p+F.w+1 = s+k)
    (a : half s k < D.S.a) (b : half s k < D.S.b) (high : target s k < D.S.a*D.S.b) :
    4*(2*D.x*D.a₁) ≤ 3*(H s*2^k) := by
  rw [← powers (show 1 ≤ s by have := v.big; omega) F rank]
  by_contra! more
  have dense : D.pairs.Dense := by
    rw [dense_criterion]
    by_contra! le
    nlinarith only [more,Nat.mul_le_mul le F.second_cap]
  have changed : 3*2^F.w < 4*D.a₁ := by
    by_contra! le
    have ub : 2*D.x ≤ 2^D.p := D.p_eq ▸ D.pairs.a_bound
    nlinarith only [more,Nat.mul_le_mul ub le]
  have eq := F.no_extra_if_rich (fun _ hv => F.rich_of_dense dense changed hv)
  exact (not_le.mpr high) (dense_finish F v rank a b dense eq)

namespace Counter

variable (h : Counter D s k)
include h

theorem no_extra (F : D.Frame) (rank : D.p+F.w+1 = s+k) (split : k = j+F.w)
    (cap : 2*D.x*D.M ≤ reduced s j*2^j) : D.y = F.w := by
  have min := F.enough
  by_contra no
  have extra : F.w < D.y := by omega
  have two : 2 ≤ F.w := by
    have pos := h.positive F
    by_contra! one
    have := h.only_single F (by omega)
    omega
  have loss := F.fibre_loss extra (h.spacious F rank two)
  have a : 2*D.x*(D.a₀+D.a₁) ≤ reduced s j*2^k := by
    rw [split,pow_add]
    nlinarith only [Nat.mul_le_mul_left (2*D.x) loss,Nat.mul_le_mul_right (2^F.w) cap]
  have gap₂ := extra_gap h.big (show j+2 ≤ k by omega) h.small
  have pay := h.pay F
  change (s-1)*(goal s k*2^k+s*2^k) < _ at pay
  have e : 2*s = (s-1)+(s+1) := by have := h.big; omega
  rw [e] at pay
  nlinarith only [pay,Nat.mul_le_mul_left (s-1) a, Nat.mul_le_mul_right (2^k) gap₂,
    Nat.mul_le_mul_left (s+1) h.small_pairs]

lemma reduced_pay (F : D.Frame) (split : k = j+F.w)
    (cap : 2*D.x*D.M ≤ reduced s j*2^j) :
    (s-1)*(goal s k+s)*2^j < (s-1)*reduced s j*2^j + 2*s*(2*D.x) := by
  have pay := h.pay F
  change (s-1)*(goal s k*2^k+s*2^k) < _ at pay
  rw [show 2^k = 2^j*2^F.w by rw [split,pow_add]] at pay
  apply Nat.lt_of_mul_lt_mul_right (a:=2^F.w)
  nlinarith only [pay,Nat.mul_le_mul_left ((s-1)*2*D.x) F.first_cap,
    Nat.mul_le_mul_left ((s-1)*2^F.w) cap,Nat.mul_le_mul_left (2*s*2*D.x) F.second_cap]

theorem finish (F : D.Frame) (rank : D.p+F.w+1 = s+k) (split : k = j+F.w)
    (cap : 2*D.x*D.M ≤ reduced s j*2^j) : False := by
  have y := h.no_extra F rank split cap
  have hs := h.big
  have hi : 4*(2*D.x) ≤ 3*(H s*2^j) := by
    have e : 2^D.p = H s*2^j := by
      unfold H
      rw [← pow_add,show D.p = s-1+j by omega]
    rw [← e]
    by_contra! dense
    exact (not_le.mpr h.violates) (dense_finish F h.toValid rank (h.large.trans_le h.ordered)
      h.large (dense_criterion.mpr dense) y)
  have control := final_interval h.toValid split (h.positive F) hi (h.reduced_pay F split cap)
  have a : D.S.a ≤ (D.M+1)*2^F.w := by
    rw [D.a_eq]
    nlinarith only [F.first_cap,F.second_cap]
  have b : D.S.b = 2*D.x+F.w := by rw [D.b_eq,y]
  have less : (D.M+1)*(2*D.x+F.w) ≤ goal s k*2^j := by
    have x : 0 < D.x := D.pairs.a_pos
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D.x by positivity)
    nlinarith only [control,Nat.mul_le_mul_right (2*D.x+F.w) cap]
  have v := h.violates
  change goal s k*2^k < _ at v
  rw [b,show 2^k = 2^j*2^F.w by rw [split,pow_add]] at v
  nlinarith only [v,Nat.mul_le_mul_right (2*D.x+F.w) a,Nat.mul_le_mul_right (2^F.w) less]

end Counter
end SignProjection.Hierarchy
