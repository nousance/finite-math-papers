module

public import Review.BinaryProductProof.LastCases

@[expose] public section

/-!
# Product hierarchy for reduced real sign matrices

The induction parameter is r+k = s+2k. The threshold used here is
twice that in the product draft. This includes k = 0, where the
product bound also holds with no size condition.
-/

noncomputable section
namespace SignProjection.Hierarchy

def Bound (s k : ℕ) : Prop :=
  ∀ S : System, S.rank ≤ s+k → threshold s k < 2*S.a →
    threshold s k < 2*S.b → S.a*S.b ≤ target s k

def Earlier (s k : ℕ) : Prop :=
  ∀ t j : ℕ, 1 ≤ t → t+2*j < s+2*k → Bound t j

variable {D : Cut} {s k : ℕ}

lemma initial (hs : 1 ≤ s) : Bound s 0 := by
  intro S rank _ _
  have b := S.zero_bound (show S.rank ≤ s by omega)
  rw [pow_step hs] at b
  simp only [target,H,pow_zero,add_zero,mul_one]
  nlinarith only [b]

/-- When the first projection drops rank by at least two, level zero
already forces a strict loss. -/
lemma strict_rank_drop (v : Valid s k) (base : D.S.rank ≤ s+k)
    (low : D.agree.rank+2 ≤ s+k) : D.S.a*D.S.b < target s k := by
  have hk := v.pos
  have hs := v.big
  have sk := v.small
  have below : 2*(D.a₀*D.c) ≤ (s+k-2)*2^(s+k-2) :=
    D.agree.zero_bound (by omega)
  have exp : 2*2^(s+k-2) = H s*2^k := by
    unfold H
    rw [← pow_add,Nat.mul_comm,← pow_succ,show s+k-2+1 = s-1+k by omega]
  have p := D.paired_cap.trans (Nat.pow_le_pow_right (show 0 < 2 by decide) base)
  rw [scale_eq s k (by omega)] at p
  have le : D.S.a*D.S.b ≤ 2*(D.a₀*D.c)+2*D.x*D.a₁ := by
    rw [D.a_eq,D.b_eq,D.c_eq]
    nlinarith only [Nat.mul_le_mul_right D.y D.a_le]
  have e : s+k-2+2 ≤ 2*s := by omega
  unfold target
  nlinarith only [le,below,p,Nat.mul_le_mul_right (H s*2^k) e,
    congrArg ((s+k-2)*·) exp, show 0 < s*k*2^k by positivity]

lemma counter (v : Valid s k) (earlier : Earlier s k) (F : D.Frame)
    (rank : D.agree.rank+1 = s+k) (large : half s k < D.S.b)
    (order : D.S.b ≤ D.S.a) (priorBound : D.S.a*D.S.b ≤ prior s k)
    (high : target s k < D.S.a*D.S.b) : Counter D s k := by
  have hs := v.big
  have hk := v.pos
  have decomp : D.p+F.w+1 = s+k := by rw [F.rank_eq,rank]
  refine ⟨v,order,large,priorBound,high,?_,
    small_contribution F v decomp (large.trans_le order) large high,?_⟩
  · have a : threshold s (k-1) < 2*D.a₀ := by
      change half s k < _
      have := D.a_eq
      have := D.a_le
      omega
    have b : threshold s (k-1) < 2*D.c := by
      change half s k < _
      have := D.b_eq
      have := D.c_eq
      omega
    have q : D.a₀*D.c ≤ target s (k-1) :=
      earlier s (k-1) (by omega) (by omega) D.agree (by omega) a b
    nlinarith only [next_product s hk,q,high]
  · intro a c
    have e : threshold (s-1) k = s*2^k := by
      unfold threshold
      rw [Nat.sub_add_cancel (by omega)]
    rw [← e] at a c
    have q : D.a₀*D.c ≤ target (s-1) k :=
      earlier (s-1) k (by omega) (by omega) D.agree (by omega) a c
    rw [← down_product (by omega : 2 ≤ s)]
    nlinarith only [q]

theorem exclude (h : Counter D s k) (earlier : Earlier s k)
    (F : D.Frame) (rank : D.p+F.w+1 = s+k) : False := by
  have hs := h.big
  have le := h.rank_floor F rank
  let j := k-F.w
  have split : k = j+F.w := by unfold j; omega
  have lower : s-1+2*j < s+2*k := by omega
  obtain ⟨a,b⟩ := h.pair_sizes F
  have e : threshold (s-1) j * 2^F.w = s*2^k := by
    unfold threshold
    rw [Nat.sub_add_cancel (by omega), mul_assoc, ← pow_add,← split]
  have x : threshold (s-1) j < 2*D.x :=
    Nat.lt_of_mul_lt_mul_right (by rw [e]; exact b : threshold (s-1) j * 2^F.w < _)
  have m : threshold (s-1) j < 2*D.M :=
    Nat.lt_of_mul_lt_mul_right (by rw [e]; exact a : threshold (s-1) j * 2^F.w < _)
  have cap : D.x*D.M ≤ target (s-1) j :=
    earlier (s-1) j (by omega) lower D.pairs (by rw [D.p_eq]; omega) x m
  apply h.finish F rank split
  rw [← reduced_eq (by omega : 2 ≤ s)]
  nlinarith only [cap]

theorem step (hs : 1 ≤ s) (hk : 1 ≤ k) (earlier : Earlier s k) : Bound s k := by
  intro S rank a b
  obtain ⟨T,le,least,order,prod,sat⟩ := S.improve
  apply prod.trans
  have tr := le.trans rank
  have high : threshold s k < 2*T.b := by omega
  have prev : prior s k ≥ T.a*T.b := by
    have small := next_size s hk
    exact earlier (s+1) (k-1) (by omega) (by omega) T (by omega) (by omega) (by omega)
  rw [half_eq s hk] at high
  have large : half s k < T.b := by omega
  have valid := valid_of_fit hs hk (by
    rw [sq]
    exact (Nat.mul_le_mul (large.trans_le order) large).trans prev)
  have one : 1 ≤ half s k := by unfold half; exact Nat.succ_le_iff.mpr (by positivity)
  obtain ⟨D,rfl⟩ := T.has_cut (by omega)
  have drop : D.agree.rank < D.S.rank := D.minimal.drop
  by_cases low : D.agree.rank+2 ≤ s+k
  · exact (strict_rank_drop valid tr low).le
  obtain ⟨F⟩ := D.frame_exists (by omega) sat
  have eq : D.agree.rank+1 = s+k := by omega
  by_contra! above
  exact exclude (counter valid earlier F eq large order prev above) earlier F (by rw [F.rank_eq,eq])

theorem all_levels (s k : ℕ) (hs : 1 ≤ s) : Bound s k := by
  induction n : s+2*k using Nat.strong_induction_on generalizing s k with
  | ind n ih =>
    by_cases zero : k = 0
    · subst k
      exact initial hs
    apply step hs (by omega)
    intro t j ht less
    exact ih (t+2*j) (by omega) t j ht rfl

end SignProjection.Hierarchy

namespace SignProjection

open Hierarchy

/-- All levels of the product bound for real sign matrices whose rows
and columns are distinct up to negation. Only an upper rank bound is
used. Both size tests have been multiplied by 2. -/
theorem sign_hierarchy {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (hc : Reduced M.col)
    (r k : ℕ) (hk : k < r) (rank : M.rank ≤ r)
    (largeA : (r-k+1)*2^k < 2*Fintype.card I)
    (largeB : (r-k+1)*2^k < 2*Fintype.card J) :
    Fintype.card I * Fintype.card J ≤ (r-k)*(2^(r-k-1)+k)*2^k := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ea,eb,le⟩ := realize M hs hr hc
  rw [← ea,← eb]
  exact all_levels (r-k) k (by omega) S (by omega) (by rwa [ea]) (by rwa [eb])

end SignProjection
