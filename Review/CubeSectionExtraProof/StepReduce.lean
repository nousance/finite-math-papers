module

public import Review.CubeSectionExtraProof.Cuts
public import Review.CubeSectionExtraProof.AboveHalf

@[expose] public section
/-!
# The common zeros of the shifts of the frequent bits

The sign vectors of a dense space lie, up to a small part, in the subspace on which certain
differences of two coordinates vanish. The numbers of forced bits give the size. If they take few
values, or if the largest is the sum of two others, the size has a short description.
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module Unary
open scoped Classical

variable {n : ℕ}

section Common
variable {I : Type} [Fintype I]

/-- The vectors of `U` at which the chosen differences vanish. -/
def common (U : Submodule ℝ (Fin n → ℝ)) (g : I → Fin n) (J : I → Set (Fin n × ℝ)) :
    Submodule ℝ (Fin n → ℝ) := U ⊓ ⨅ i, ⨅ p ∈ J i, LinearMap.ker (tie p.1 (g i) p.2)

omit [Fintype I] in
lemma mem_common {U : Submodule ℝ (Fin n → ℝ)} {g : I → Fin n} {J : I → Set (Fin n × ℝ)}
    {u : Fin n → ℝ} :
    u ∈ common U g J ↔ u ∈ U ∧ ∀ i, ∀ p ∈ J i, tie p.1 (g i) p.2 u = 0 := by
  simp only [common,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker]

/-- The bits forced at `u`. -/
def marks (g : I → Fin n) (J : I → Set (Fin n × ℝ)) (u : Fin n → ℝ) : Finset I :=
  univ.filter fun i => ∃ p ∈ J i, tie p.1 (g i) p.2 u ≠ 0

end Common

theorem reduce {U : Submodule ℝ (Fin n → ℝ)} {r : ℕ}
    (h : 2^finrank ℝ U ≤ 8*(points U 0).ncard) (hr : 8 < 2^r) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Fin n) (J : I → Set (Fin n × ℝ)),
      (∀ i, ∀ p ∈ J i, Sign p.2) ∧ Fintype.card I = finrank ℝ U ∧
      2^r*(points U 0).ncard ≤ 2^r*(points (common U g J) 0).ncard + 2^finrank ℝ U ∧
      ∃ a ≤ headroom 8 r, ∃ L : Finset ℕ, ∃ w : ℕ → ℕ, (∀ i, w i ≤ 2^headroom 8 r) ∧
        (points U 0).ncard = ∑ i ∈ L, 2^(finrank ℝ U-a-i)*w i ∧
        ∀ l ∈ L, ∃ u ∈ points U 0, #(marks g J u) = l := by
  obtain ⟨c⟩ := exists_chart U
  have h' := h
  rw [c.size,← c.card_univ'] at h'
  obtain ⟨X,_,hX,hu⟩ := bounded_head c.A univ (c.off 0) h'
  let Z := large X (univ \ X) c.A (c.off 0) r
  let E := exceptions Z (univ \ X) c.A (c.off 0)
  have hz : Z.Nonempty := by
    by_contra! he
    have := rare (b := c.off 0) (r := r) hu
    rw [show large X (univ \ X) c.A (c.off 0) r = ∅ from he] at this
    simp only [notMem_empty,not_false_eq_true,filter_true] at this
    rw [card_univ] at h'
    have p : 0 < 2^Fintype.card c.I := by positivity
    have q : 0 < #(solutions univ c.A (c.off 0)) := by
      by_contra! z
      simp [Nat.le_zero.mp z] at h'
    have := Nat.mul_lt_mul_of_pos_right hr q
    omega
  obtain ⟨z,hzz⟩ := hz
  let J : c.I → Set (Fin n × ℝ) := fun i => {p | i ∉ X ∧ i ∉ E ∧ p.2 = c.A p.1 i ∧ p.2 ≠ 0}
  have allows {i : c.I} {j : Fin n} (hi : i ∉ X) (he : i ∉ E) (hj : c.A j i ≠ 0)
      {x : Finset c.I} (hx : x ∈ Z) : Allows (shift c.A (c.off 0) x j) (c.A j i) :=
    outside_all (mem_sdiff.mpr ⟨mem_univ _,hi⟩) hj he hx
  have sg (i) (p) (hp : p ∈ J i) : Sign p.2 := by
    obtain ⟨h1,h2,h3,h4⟩ := hp
    rw [h3] at h4 ⊢
    exact (allows_sign (allows h1 h2 h4 hzz) h4).1
  refine ⟨c.I,inferInstance,c.coord,J,sg,c.card,?_,#X+#E,?_,
    (feasible X (univ \ X) c.A (c.off 0)).image (loss (univ \ X) E c.A (c.off 0)),?_⟩
  · -- most sign vectors lie in the common zeros
    have zero (y) (hy : y ∩ X ∈ Z) (hp : c.up 0 y ∈ points U 0) :
        c.up 0 y ∈ points (common U c.coord J) 0 := by
      refine ⟨?_,hp.2⟩
      rw [sub_zero,mem_common]
      refine ⟨points_mem hp,fun i p hp => ?_⟩
      obtain ⟨h1,h2,h3,h4⟩ := hp
      rw [h3] at h4 ⊢
      exact (tie_zero c hu h1 h4 (allows h1 h2 h4 hy)).2
    have sub : points (common U c.coord J) 0 = {u ∈ points U 0 | u ∈ points (common U c.coord J) 0} := by
      ext u
      refine ⟨fun h => ⟨⟨?_,h.2⟩,h⟩,fun h => h.2⟩
      rw [sub_zero]
      exact (mem_common.mp (points_mem h)).1
    rw [sub,c.size,c.count,← c.card]
    have s := card_filter_add_card_filter_not (s := solutions univ c.A (c.off 0))
      (fun y => c.up 0 y ∈ points (common U c.coord J) 0)
    have sub : #((solutions univ c.A (c.off 0)).filter
          fun y => ¬c.up 0 y ∈ points (common U c.coord J) 0) ≤
        #((solutions univ c.A (c.off 0)).filter fun y => y ∩ X ∉ Z) :=
      card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
        fun k => (mem_filter.mp hy).2 (zero y k (c.up_mem.mpr (mem_filter.mp hy).1))⟩
    have := (Nat.mul_le_mul_left (2^r) sub).trans (rare hu)
    rw [← s,mul_add]
    omega
  · exact Nat.add_le_add hX (exceptions_bound.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) hX)))
  have hE : #X+#E ≤ headroom 8 r := Nat.add_le_add hX (exceptions_bound.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hX)))
  obtain ⟨h1,h2⟩ := grouped (X := X) (b := c.off 0) hu (show E ⊆ univ \ X from exceptions_sub)
  have k : finrank ℝ U = #X + #(univ \ X) := by
    rw [add_comm,card_sdiff_add_card_eq_card (subset_univ X),card_univ,c.card]
  refine ⟨_,fun i => (h1 i).trans (Nat.pow_le_pow_right (by decide) hE),?_,?_⟩
  · rw [c.size,split_count (subset_univ X),h2,k,Nat.add_sub_add_left]
  · intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨hx,w,hw⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := outside (mem_powerset.mp hx) hw
    refine ⟨c.up 0 (x ∪ w),c.up_mem.mpr a,?_⟩
    unfold loss marks
    congr 1
    ext i
    rw [mem_filter,mem_sdiff,forced_iff,mem_sdiff]
    constructor
    · rintro ⟨_,p,⟨p1,p2,p3,p4⟩,hp⟩
      rw [p3] at p4 hp
      refine ⟨⟨⟨mem_univ _,p1⟩,p.1,p4,fun k => hp ?_⟩,p2⟩
      exact (tie_zero c hu p1 p4 (by rwa [b])).2
    · rintro ⟨⟨⟨_,hi⟩,j,hj,hn⟩,he⟩
      refine ⟨mem_univ _,(j,c.A j i),⟨hi,he,rfl,hj⟩,?_⟩
      exact tie_nonzero c hu hi (allows_sign (allows hi he hj hzz) hj).1 (by rwa [b])

/-- The same with a bound that does not depend on the space. -/
theorem reduce_all {r : ℕ} (hr : 8 < 2^r) : ∃ H, ∀ {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)},
    2^finrank ℝ U ≤ 8*(points U 0).ncard →
    ∃ (I : Type) (_ : Fintype I) (g : I → Fin n) (J : I → Set (Fin n × ℝ)),
      (∀ i, ∀ p ∈ J i, Sign p.2) ∧ Fintype.card I = finrank ℝ U ∧
      2^r*(points U 0).ncard ≤ 2^r*(points (common U g J) 0).ncard + 2^finrank ℝ U ∧
      ∃ a ≤ H, ∃ L : Finset ℕ, ∃ w : ℕ → ℕ, (∀ i, w i ≤ 2^H) ∧
        (points U 0).ncard = ∑ i ∈ L, 2^(finrank ℝ U-a-i)*w i ∧
        ∀ l ∈ L, ∃ u ∈ points U 0, #(marks g J u) = l :=
  ⟨headroom 8 r,fun h => reduce h hr⟩

/-! ## Sizes with few classes -/

/-- Sums of four powers of two with bounded coefficients, where the first exponent is almost `K` and
the last is determined by the others. -/
def short3 (K H : ℕ) : Finset ℕ :=
  ((range (H+1) ×ˢ (range (K+1) ×ˢ range (K+1))) ×ˢ
    ((range (2^H+1) ×ˢ range (2^H+1)) ×ˢ (range (2^H+1) ×ˢ range (2^H+1)))).image fun p =>
      2^(K-p.1.1-0)*p.2.1.1 + (2^(K-p.1.1-p.1.2.1)*p.2.1.2 + (2^(K-p.1.1-p.1.2.2)*p.2.2.1 +
        2^(K-p.1.1-(p.1.2.1+p.1.2.2))*p.2.2.2))

lemma short3_card (K H : ℕ) : #(short3 K H) ≤ (H+1)*(2^H+1)^4*(K+1)^2 := by
  refine card_image_le.trans (le_of_eq ?_)
  simp only [card_product,card_range]
  ring

private lemma one_more {B : ℕ} (x : ℕ) (S : Finset ℕ) (G w : ℕ → ℕ) (h : ∀ i, w i ≤ B) :
    ∃ c < B+1, ∑ i ∈ insert x S, G i*w i = G x*c + ∑ i ∈ S, G i*w i := by
  by_cases k : x ∈ S
  · exact ⟨0,Nat.succ_pos _,by rw [insert_eq_of_mem k,mul_zero,zero_add]⟩
  · exact ⟨w x,Nat.lt_succ_of_le (h x),sum_insert k⟩

lemma mem_short3 {K H a N i j : ℕ} (ha : a ≤ H) {L : Finset ℕ} {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 2^H)
    (hN : N = ∑ l ∈ L, 2^(K-a-l)*w l) (hi : i ≤ K) (hj : j ≤ K) (hL : L ⊆ {0,i,j,i+j}) :
    N ∈ short3 K H := by
  let v : ℕ → ℕ := fun l => if l ∈ L then w l else 0
  have hv (l) : v l ≤ 2^H := by unfold v; split; exacts [hw l,Nat.zero_le _]
  have e : N = ∑ l ∈ ({0,i,j,i+j} : Finset ℕ), 2^(K-a-l)*v l := by
    rw [hN,← sum_subset hL fun l _ hl => by simp [v,hl]]
    exact sum_congr rfl fun l hl => by simp [v,hl]
  obtain ⟨c₁,h₁,e₁⟩ := one_more 0 {i,j,i+j} (fun l => 2^(K-a-l)) v hv
  obtain ⟨c₂,h₂,e₂⟩ := one_more i {j,i+j} (fun l => 2^(K-a-l)) v hv
  obtain ⟨c₃,h₃,e₃⟩ := one_more j {i+j} (fun l => 2^(K-a-l)) v hv
  rw [e₁,e₂,e₃,sum_singleton] at e
  exact mem_image.mpr ⟨((a,(i,j)),((c₁,c₂),(c₃,v (i+j)))),mem_product.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ha),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hi),mem_range.mpr (Nat.lt_succ_of_le hj)⟩⟩,
    mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr h₁,mem_range.mpr h₂⟩,mem_product.mpr
      ⟨mem_range.mpr h₃,mem_range.mpr (Nat.lt_succ_of_le (hv _))⟩⟩⟩,e.symm⟩

/-! ## The density of the common zeros -/

/-- The sign vectors of a space, as an affine section of the same dimension. -/
lemma signs_section (W : Submodule ℝ (Fin n → ℝ)) : (points W 0).ncard ∈ sizes (finrank ℝ W) := by
  refine ⟨n,W,fun _ => 1/2,rfl,?_⟩
  apply Set.ncard_congr (fun u _ => fun i => (u i+1)/2)
  · intro u hu
    refine ⟨?_,fun i => ?_⟩
    · have := W.smul_mem (1/2:ℝ) (points_mem hu)
      convert this using 1
      ext i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    · rcases hu.2 i with h|h <;> simp only [h] <;> norm_num
  · intro u v _ _ h
    ext i
    have := congrFun h i
    linarith
  · rintro x ⟨hx,hb⟩
    refine ⟨fun i => 2*x i-1,⟨?_,fun i => ?_⟩,?_⟩
    · rw [sub_zero]
      have := W.smul_mem (2:ℝ) hx
      convert this using 1
      ext i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    · rcases hb i with h|h <;> simp only [h] <;> norm_num [Sign]
    · ext i
      simp only
      ring

private lemma finite_gap (S : Finset ℝ) (β : ℝ) : ∃ ε > 0, ∀ p ∈ S, p < β → p ≤ β-ε := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert a S _ ih =>
    obtain ⟨ε,he,h⟩ := ih
    by_cases ha : a < β
    · refine ⟨min ε (β-a),lt_min he (by linarith),fun p hp hb => ?_⟩
      rcases mem_insert.mp hp with rfl|hp
      · linarith [min_le_right ε (β-p)]
      · linarith [min_le_left ε (β-a),h p hp hb]
    · refine ⟨ε,he,fun p hp hb => ?_⟩
      rcases mem_insert.mp hp with rfl|hp
      · exact (ha hb).elim
      · exact h p hp hb

/-- Above one half the densities of sign vectors do not approach a number from below. -/
theorem density_gap {β : ℝ} (hβ : 1/2 < β) : ∃ ε > 0, ∀ {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)),
    (β-ε)*2^finrank ℝ W < (points W 0).ncard → β*2^finrank ℝ W ≤ (points W 0).ncard := by
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (show 0 < (β-1/2)/2 by linarith)
    (show (1/2:ℝ) < 1 by norm_num)
  let P : Finset ℝ := insert (35/64) (insert 1 ((range t).image fun j => 1/2+(1/2)^j))
  obtain ⟨ε,he,gap⟩ := finite_gap P β
  refine ⟨min ε ((β-1/2)/2),lt_min he (by linarith),fun {n} W h => ?_⟩
  set m := finrank ℝ W
  set N := (points W 0).ncard with hN
  have pm : (0:ℝ) < 2^m := by positivity
  have h1 : (β-ε)*2^m < N ∧ (1/2+(β-1/2)/2)*2^m < N := by
    have a := min_le_left ε ((β-1/2)/2)
    have b := min_le_right ε ((β-1/2)/2)
    constructor <;> refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ pm.le) h <;> linarith
  -- it is enough that the density belongs to the finite list
  have fin (p : ℝ) (hp : p ∈ P) (e : (N:ℝ) = p*2^m) : β*2^m ≤ N := by
    rw [e] at h1 ⊢
    refine mul_le_mul_of_nonneg_right ?_ pm.le
    by_contra! k
    exact absurd (gap p hp k) (not_le.mpr (lt_of_mul_lt_mul_right h1.1 pm.le))
  rcases Nat.eq_zero_or_pos m with m0|m1
  · have : N ≤ 1 := by
      rw [hN]
      obtain ⟨c⟩ := exists_chart W
      have := solutions_le univ c.A (c.off 0)
      rwa [← c.size,c.card_univ',show finrank ℝ W = 0 from m0,pow_zero] at this
    have pos : (0:ℝ) < N := lt_trans (mul_pos (by linarith) pm) h1.2
    have pos : 0 < N := by exact_mod_cast pos
    refine fin 1 (by simp [P]) ?_
    rw [m0,show N = 1 by omega]; norm_num
  have big : 2^(m-1) < N := by
    have : (2:ℝ)^m = 2*2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel m1]
    have : (2:ℝ)^(m-1) < N := by
      refine lt_trans ?_ h1.2
      rw [this]
      have : (0:ℝ) < 2^(m-1) := by positivity
      nlinarith
    exact_mod_cast this
  rcases above_half m1 (signs_section W) big with ⟨i,hi,e⟩|⟨h6,e⟩
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi.le
    have e' : (N:ℝ) = (1/2+(1/2)^j)*2^m := by
      have a : (2:ℝ)^m = 2*2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel m1]
      have b : (1/2:ℝ)^j*2^m = 2^i := by
        rw [hj,pow_add,one_div,inv_pow]
        field_simp
      rw [add_mul,b,a,show N = _ from e]
      push_cast
      ring
    by_cases lt : j < t
    · refine fin _ ?_ e'
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr lt,rfl⟩))
    · exfalso
      have : (1/2:ℝ)^j ≤ (1/2)^t := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have := h1.2
      rw [e'] at this
      have := lt_of_mul_lt_mul_right this pm.le
      linarith
  · refine fin (35/64) (by simp [P]) ?_
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le' h6
    rw [show N = _ from e,hp,Nat.add_sub_cancel,pow_add]
    push_cast
    ring

end CubeSections.Signs
