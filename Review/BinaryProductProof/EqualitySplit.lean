module

public import Review.BinaryProductProof.EqualitySizes
public import Review.BinaryProductProof.EqualityExclude
public import Review.BinaryProductProof.ModelDense

@[expose] public section

/-! # Splitting a maximizer

The product bound forces saturation in the original system. Its first
projection is explicit or has only one lost row and no singles. -/

noncomputable section
namespace SignProjection.Hierarchy

open Model

variable {D : Cut} {s k : ℕ}

lemma saturated_at_target {S : System} (hs : 1 ≤ s) (rank : S.rank ≤ s+k)
    (a : threshold s k < 2*S.a) (b : threshold s k < 2*S.b)
    (eq : S.a*S.b = target s k) : S.Saturated := by
  by_contra no
  obtain ⟨T,r,ea,lt⟩ := S.extend no
  have bound := all_levels s k hs T (r.trans rank) (by omega) (by omega)
  rw [ea,← eq] at bound
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_left lt S.a_pos)) bound

lemma optimum_frame (v : Valid s k) (rank : D.S.rank ≤ s+k)
    (a : threshold s k < 2*D.S.a) (b : threshold s k < 2*D.S.b)
    (eq : D.S.a*D.S.b = target s k) :
    ∃ F : D.Frame, D.p+F.w+1 = s+k := by
  have hs := v.big
  have drop : D.agree.rank < D.S.rank := D.minimal.drop
  have full : D.agree.rank+1 = s+k := by
    by_contra ne
    exact (ne_of_lt (strict_rank_drop v rank (by omega : D.agree.rank+2 ≤ s+k))) eq
  obtain ⟨F⟩ := D.frame_exists (by omega) (saturated_at_target (by omega) rank a b eq)
  exact ⟨F, by rw [F.rank_eq,full]⟩

private theorem dense_case (v : Valid s k) (F : D.Frame) (rank : D.p+F.w+1 = s+k)
    (a : half s k < D.S.a) (b : half s k < D.S.b)
    (eq : D.S.a*D.S.b = target s k) (high : 3*(H s*2^k) < 4*(2*D.x*D.a₁)) :
    Reverse D.S s k ∨ (s = 4 ∧ k = 1 ∧ Reverse D.S 3 2) := by
  have hs := v.big
  rw [← powers (by omega : 1 ≤ s) F rank] at high
  have dense : D.pairs.Dense := by
    rw [dense_criterion]
    by_contra! le
    nlinarith only [high,Nat.mul_le_mul le F.second_cap]
  have changed : 3*2^F.w < 4*D.a₁ := by
    by_contra! le
    have ub : 2*D.x ≤ 2^D.p := D.p_eq ▸ D.pairs.a_bound
    nlinarith only [high,Nat.mul_le_mul ub le]
  have hy := F.no_extra_if_rich (fun _ hv => F.rich_of_dense dense changed hv)
  have m : D.M = D.p := (D.pairs.dense_size dense).trans D.p_eq
  have hx := (dense_saturation F v rank a b dense hy eq).1
  have eb : D.S.b = 2^D.p+F.w := by rw [D.b_eq,hx,hy]
  have cap : D.S.a ≤ (D.p+1)*2^F.w := by
    rw [D.a_eq,← m,add_mul,one_mul]
    exact Nat.add_le_add F.first_cap F.second_cap
  have ea : D.S.a = (D.p+1)*2^F.w := by
    refine cap.antisymm ?_
    apply Nat.le_of_mul_le_mul_right _ D.S.b_pos
    rw [eq,eb]
    exact dense_product v rank (a.trans_le cap) (b.trans_eq eb)
  have hp : 1 ≤ D.p := D.p_eq ▸ D.pairs.rank_pos
  have table := reverse_dense F hp m hx hy ea
  rw [ea,eb] at eq
  rcases dense_parameters v rank (a.trans_eq ea) (b.trans_eq eb) eq with ⟨r,t⟩ | ⟨r,t,g,u⟩
  · left
    rwa [← r,← t]
  · right
    rw [g,u] at table
    exact ⟨r,t,table⟩

/-- Outside the dense case, no single survives at equality. -/
theorem split_optimum (v : Valid s k) (F : D.Frame) (rank : D.p+F.w+1 = s+k)
    (large : half s k < D.S.b) (order : D.S.b ≤ D.S.a)
    (previous : D.S.a*D.S.b ≤ prior s k) (eq : D.S.a*D.S.b = target s k) :
    (D.a₁ = 1 ∧ D.y = 0 ∧ 2*D.c = s*2^k ∧ D.a₀*D.c = target s (k-1)) ∨
      Reverse D.S s k ∨ (s = 4 ∧ k = 1 ∧ Reverse D.S 3 2) := by
  by_cases low : 4*(2*D.x*D.a₁) ≤ 3*(H s*2^k)
  case neg => exact Or.inr (dense_case v F rank (large.trans_le order) large eq (lt_of_not_ge low))
  left
  have hs := v.big
  have hk := v.pos
  have a := D.a_eq
  have b := D.b_eq
  have c := D.c_eq
  have rr : D.agree.rank+1 = s+k := by rw [← F.rank_eq,rank]
  have largeRank : D.S.rank < D.S.b := by
    rw [← F.full,rr]
    exact (half_lower (by omega) hk).trans_lt large
  have tilt : D.a₁ < D.a₀ := by
    have gram := D.gram largeRank
    have e : D.S.b = D.S.b-1+1 := by omega
    by_contra! no
    have pos : 0 < D.a₀ := D.agree.a_pos
    nlinarith only [gram,Nat.mul_le_mul_left D.S.b no,congrArg (D.S.b*·) a,
      congrArg (· * D.a₀) e,pos]
  have gain : 2*D.a₀*D.c + s*2^k ≤ D.S.a*D.S.b := by
    have cap : D.a₀*D.c ≤ target s (k-1) :=
      all_levels s (k-1) (by omega) D.agree (by omega)
        (show half s k < 2*D.a₀ by omega) (show half s k < 2*D.c by omega)
    nlinarith only [next_product s hk,cap,eq]
  have down : s*2^k < 2*D.a₀ → s*2^k < 2*D.c → 2*D.a₀*D.c ≤ stricter s k := by
    intro ha hb
    have g : threshold (s-1) k = s*2^k := by
      unfold threshold
      rw [Nat.sub_add_cancel (by omega)]
    rw [← down_product (by omega : 2 ≤ s),mul_assoc]
    exact Nat.mul_le_mul_left 2 (all_levels (s-1) k (by omega) D.agree (by omega)
      (by rw [g]; exact ha) (by rw [g]; exact hb))
  have y : D.y = 0 := by
    by_contra! ne
    exact exclude_tight ⟨v,order,large,previous,eq,gain,low,down,by omega,tilt⟩ F rank
  have h₁ : D.a₁ = 1 := by
    have size := F.second_cap
    rw [show F.w = 0 by have := F.enough; omega,pow_zero] at size
    have pos : 0 < D.a₁ := D.change.a_pos
    omega
  have twice : D.S.b = 2*D.c := by omega
  have balance : D.S.a*D.S.b = 2*D.a₀*D.c + D.S.b := by
    rw [a,h₁,twice]; ring
  have exactSize : 2*D.c = s*2^k := by
    by_contra ne
    have gt : s*2^k < 2*D.c := by omega
    have ok : s*2^k < 2*D.a₀ := by omega
    have le := cap_doubled v ((Nat.mul_le_mul_right _ order).trans_eq eq)
      (by have := down ok gt; omega)
    omega
  exact ⟨h₁,y,exactSize,by have := next_product s hk; nlinarith only [this,exactSize,twice,balance,eq]⟩

end SignProjection.Hierarchy
