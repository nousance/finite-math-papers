module

public import Review.ExpansionSuppProof.Terms

@[expose] public section

/-! # First and second moments of the number of witnesses -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

open Module Finset Filter Topology Correction
open scoped Classical

variable {m n d j : ℕ} {ρ δ : ℝ}

def planes (m d : ℕ) : Finset (Plane m) := (strict m d).image perp

theorem mem_planes {H : Plane m} : H ∈ planes m d ↔ H ∈ listed m d := by
  rw [planes, mem_image, mem_listed]
  constructor
  · rintro ⟨V, hV, rfl⟩
    rwa [perp_perp]
  · exact fun h => ⟨_, h, perp_perp H⟩

theorem coe_planes (m d : ℕ) : (planes m d : Set (Plane m)) = listed m d :=
  Set.ext fun _ => mem_planes

theorem finite_list (m d : ℕ) : (listed m d).Finite := by
  rw [← coe_planes]
  exact finite_toSet _

theorem sum_planes (m d : ℕ) (f : Core.Space m → ℝ) :
    ∑ H ∈ planes m d, f (perp H) = ∑ V ∈ strict m d, f V := by
  rw [planes, sum_image perp_injective.injOn]
  exact sum_congr rfl fun V _ => by rw [perp_perp]

/-- The full list as a finite set. -/
def list (d m n : ℕ) : Finset (Witness m n) :=
  (planes m d).disjSum (if m = n then planes n d else ∅)

theorem coe_list (d m n : ℕ) : (list d m n : Set (Witness m n)) = full d m n := by
  ext w
  rw [mem_coe]
  cases w with
  | inl H => exact inl_mem_disjSum.trans mem_planes
  | inr H =>
    refine inr_mem_disjSum.trans ?_
    change _ ↔ m = n ∧ H ∈ listed n d
    split
    · rename_i h
      rw [mem_planes, and_iff_right h]
    · rename_i h
      simp [h]

theorem number_eq (L : Finset (Witness m n)) (x : Draw m n) :
    number (L : Set (Witness m n)) x = ∑ w ∈ L, if Holds w x then 1 else 0 := by
  rw [sum_boole, Nat.cast_id, number, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

theorem holds_inl {H : Plane m} {x : Draw m n} :
    Holds (.inl H) x ↔ occurs (perp H) (flip x) := by
  refine forall_congr' fun j => ?_
  rw [mem_perp, word_apply]
  rfl

theorem holds_inr {H : Plane n} {x : Draw m n} :
    Holds (.inr H) x ↔ occurs (perp H) (transpose (flip x)) := by
  refine forall_congr' fun j => ?_
  rw [mem_perp, word_apply]
  rfl

theorem power_eq (k : ℕ) (H : Plane m) : mass ρ δ H ^ k = power k ρ δ (perp H) := by
  rw [mass_eq, power]

theorem pr_holds (w : Witness m n) : pr ρ δ {x | Holds w x} = weight ρ δ w := by
  cases w with
  | inl H =>
    rw [pr_eq ρ δ _ (occurs (perp H)) fun x => holds_inl, prob_occurs, weight, mass_eq]
  | inr H =>
    rw [pr_eq ρ δ _ (fun x => occurs (perp H) (transpose x)) fun x => holds_inr,
      prob_transpose, prob_occurs, weight, mass_eq]

theorem sum_law (f : Draw m n → ℕ) (L : Finset (Witness m n)) (hf : ∀ x, f x = number L x) :
    ∑ x, law ρ δ x * (f x : ℝ) = ∑ w ∈ L, weight ρ δ w := by
  simp only [hf, number_eq, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← pr_holds, pr]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Holds w x <;> simp [h]

theorem sum_list (f : Witness m n → ℝ) : ∑ w ∈ list d m n, f w =
    (∑ H ∈ planes m d, f (.inl H)) + if m = n then ∑ H ∈ planes n d, f (.inr H) else 0 := by
  rw [list, sum_disjSum]
  split <;> simp

/-- The finite sum in the theorem is the expected number of witnesses. -/
theorem mean_eq (hn : 1 ≤ n) :
    ∑ x : Draw (n-j) n, law ρ δ x * (number (full d (n-j) n) x : ℝ) = terms d j n ρ δ := by
  rw [← coe_list, sum_law _ _ (fun _ => rfl), sum_list, terms,
    finsum_mem_eq_finite_toFinset_sum _ (finite_list _ _)]
  have he : (finite_list (n-j) d).toFinset = planes (n-j) d := by
    ext H
    rw [Set.Finite.mem_toFinset, mem_planes]
  rw [he]
  by_cases h : j = 0
  · subst h
    rw [ite_eq_left (Nat.sub_zero n), ite_eq_left rfl, two_mul]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right h, add_zero, one_mul]
    rfl

theorem terms_eq : terms d j n ρ δ = strictTerms d j (n-j) n ρ δ := by
  rw [terms, finsum_mem_eq_finite_toFinset_sum _ (finite_list _ _), strictTerms, ← sum_planes, c]
  have he : (finite_list (n-j) d).toFinset = planes (n-j) d := by
    ext H
    rw [Set.Finite.mem_toFinset, mem_planes]
  rw [he]
  simp only [power_eq]

theorem pr_target (point : Bool) (d m n : ℕ) : pr ρ δ (target point d m n) =
    prob ρ (pos ρ δ) (neg ρ δ) fun x : Sample m n =>
      if point then (realMat x).rank + d = m else (realMat x).rank + d ≤ m :=
  pr_eq ρ δ _ _ fun x => by
    rw [real_flip]
    rfl

theorem remainder_eq (point : Bool) : remainder point d j n ρ δ =
    if point then pointR d j n ρ δ else tailR d j n ρ δ := by
  rw [remainder, terms_eq, pr_target]
  cases point <;> rfl

theorem two_choose (L : Finset (Witness m n)) (x : Draw m n) :
    2 * ((number (L : Set (Witness m n)) x).choose 2 : ℝ) =
      ∑ w ∈ L, ∑ v ∈ L, if w ≠ v ∧ Holds w x ∧ Holds v x then (1:ℝ) else 0 := by
  have h1 : 2 * ((number (L : Set (Witness m n)) x).choose 2 : ℝ) =
      (number (L : Set (Witness m n)) x : ℝ) ^ 2 - number (L : Set (Witness m n)) x := by
    rw [Nat.cast_choose_two]
    ring
  have h2 : ∑ w ∈ L, (if Holds w x then (1:ℝ) else 0) =
      ∑ w ∈ L, ∑ v ∈ L, if w = v then (if Holds w x then (1:ℝ) else 0) else 0 :=
    sum_congr rfl fun w hw => by rw [sum_ite_eq, ite_eq_left hw]
  rw [h1, number_eq]
  push_cast
  rw [sq, sum_mul_sum]
  rw [h2, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : w = v
  · subst h
    by_cases hw : Holds w x <;> simp [hw]
  · by_cases hw : Holds w x <;> by_cases hv : Holds v x <;> simp [h, hw, hv]

def joint (ρ δ : ℝ) (w v : Witness m n) : ℝ :=
  if w ≠ v then pr ρ δ {x | Holds w x ∧ Holds v x} else 0

theorem joint_comm (w v : Witness m n) : joint ρ δ w v = joint ρ δ v w := by
  unfold joint
  simp only [and_comm, ne_comm]

theorem sum_pairs (L : Finset (Witness m n)) :
    2 * ∑ x, law ρ δ x * ((number (L : Set (Witness m n)) x).choose 2 : ℝ) =
      ∑ w ∈ L, ∑ v ∈ L, joint ρ δ w v := by
  rw [mul_sum]
  simp only [mul_left_comm (2:ℝ), two_choose, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  unfold joint pr
  by_cases h : w = v
  · simp [h]
  · rw [ite_eq_left h]
    refine sum_congr rfl fun x _ => ?_
    simp [h]

theorem joint_inl (H K : Plane m) : joint ρ δ (.inl H : Witness m n) (.inl K) =
    if perp H ≠ perp K then power n ρ δ (perp H ⊓ perp K) else 0 := by
  unfold joint
  refine if_congr ?_ ?_ rfl
  · rw [ne_eq, ne_eq, Sum.inl.injEq, perp_injective.eq_iff]
  · rw [pr_eq ρ δ _ (occurs (perp H ⊓ perp K)), prob_occurs, power]
    intro x
    change Holds _ x ∧ Holds _ x ↔ _
    rw [holds_inl, holds_inl]
    exact forall_and.symm

theorem joint_inr (H K : Plane n) : joint ρ δ (.inr H : Witness m n) (.inr K) =
    if perp H ≠ perp K then power m ρ δ (perp H ⊓ perp K) else 0 := by
  unfold joint
  refine if_congr ?_ ?_ rfl
  · rw [ne_eq, ne_eq, Sum.inr.injEq, perp_injective.eq_iff]
  · rw [pr_eq ρ δ _ (fun x => occurs (perp H ⊓ perp K) (transpose x)), prob_transpose,
      prob_occurs, power]
    intro x
    change Holds _ x ∧ Holds _ x ↔ _
    rw [holds_inr, holds_inr]
    exact forall_and.symm

theorem joint_opposite (H : Plane m) (K : Plane n) :
    joint ρ δ (.inl H : Witness m n) (.inr K) = prob ρ (pos ρ δ) (neg ρ δ)
      fun x : Sample m n => occurs (perp H) x ∧ occurs (perp K) (transpose x) := by
  unfold joint
  rw [ite_eq_left (by simp)]
  refine pr_eq ρ δ _ _ fun x => ?_
  change Holds _ x ∧ Holds _ x ↔ _
  rw [holds_inl, holds_inr]

theorem sum_offdiag (m d k : ℕ) : ∑ H ∈ planes m d, ∑ K ∈ planes m d,
    (if perp H ≠ perp K then power k ρ δ (perp H ⊓ perp K) else 0) = pairs m d k ρ δ := by
  rw [sum_planes m d fun V => ∑ K ∈ planes m d, if V ≠ perp K then power k ρ δ (V ⊓ perp K) else 0]
  unfold pairs
  have he : (strict m d).offDiag = (strict m d ×ˢ strict m d).filter fun p => p.1 ≠ p.2 := by
    ext p
    simp [and_assoc]
  rw [he, sum_filter, sum_product]
  exact sum_congr rfl fun V _ => sum_planes m d fun U => if V ≠ U then power k ρ δ (V ⊓ U) else 0

theorem second_moment (hn : 1 ≤ n) :
    ∑ x : Draw (n-j) n, law ρ δ x * ((number (full d (n-j) n) x).choose 2 : ℝ) =
      c j / 2 * pairs (n-j) d n ρ δ + if j = 0 then cross d n ρ δ else 0 := by
  have h := sum_pairs (ρ := ρ) (δ := δ) (list d (n-j) n)
  rw [coe_list, sum_list] at h
  simp only [sum_list, joint_inl, joint_inr, joint_comm (.inr _) (.inl _), joint_opposite] at h
  by_cases hj : j = 0
  · subst hj
    have e1 : ∀ H ∈ planes (n-0) d, ∀ K ∈ planes n d, (0:ℝ) = 0 := fun _ _ _ _ => rfl
    simp only [ite_eq_left (Nat.sub_zero n), sum_add_distrib] at h
    have e2 : ∑ H ∈ planes (n-0) d, ∑ K ∈ planes n d, prob ρ (pos ρ δ) (neg ρ δ)
        (fun x : Sample (n-0) n => occurs (perp H) x ∧ occurs (perp K) (transpose x)) =
        cross d n ρ δ := by
      unfold cross
      rw [sum_planes (n-0) d fun V => ∑ K ∈ planes n d, prob ρ (pos ρ δ) (neg ρ δ)
        fun x : Sample (n-0) n => occurs V x ∧ occurs (perp K) (transpose x)]
      exact sum_congr rfl fun V _ => sum_planes n d fun U => prob ρ (pos ρ δ) (neg ρ δ)
        fun x : Sample (n-0) n => occurs V x ∧ occurs U (transpose x)
    rw [sum_comm (s := planes n d) (t := planes (n-0) d), sum_offdiag, sum_offdiag] at h
    rw [e2] at h
    rw [ite_eq_left rfl, c, ite_eq_left rfl]
    change 2 * _ = pairs n d n ρ δ + cross d n ρ δ + (cross d n ρ δ + pairs n d n ρ δ) at h
    change _ = 2 / 2 * pairs n d n ρ δ + _
    linarith
  · simp only [ite_eq_right (show ¬ n - j = n by omega), add_zero] at h
    rw [sum_offdiag] at h
    rw [ite_eq_right hj, c, ite_eq_right hj]
    linarith

theorem overlap_le (hn : 1 ≤ n) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) :
    overlap d j n ρ δ ≤ Supp.overlap d j n ρ δ := by
  have hp : 0 ≤ pairs (n-j) d n ρ δ := sum_nonneg fun _ _ => power_nonneg h0 h1 hδ _ _
  have hc : 0 < c j := by unfold c; split <;> norm_num
  have := mul_nonneg hc.le hp
  rw [overlap, Supp.overlap, second_moment hn, pr_target, add_assoc]
  change prob _ _ _ (fun x : Sample (n-j) n => (realMat x).rank + (d+1) ≤ n-j) + _ ≤ _
  linarith

end FiniteMath.Boundary.Expansion.Supp.S
end
