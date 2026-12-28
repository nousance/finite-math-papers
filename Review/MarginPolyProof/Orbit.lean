module

public import Review.MarginPolyProof.Slice

@[expose] public section

/-! # Counting the last dyadic slices

Multiplying by an odd number and translating the coefficients gives at least g²/2
different points with exactly the same admitted words. The point count and this
multiplicity are both needed to obtain a bound of order 1/g. -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginLowRank MarginGain
open scoped Classical

variable {n d s : ℕ} {C : ℝ}

def Balanced (d : ℕ) (w : Lift n) : Prop :=
  (n : OddQ) * w none = d * ∑ i, w (some i)

def Normal (w : Lift n) : Prop :=
  (∃ i, w (some i) = 0) ∧ ∃ i, w (some i) = 1

lemma in_plane {w : Lift n} (hw : Balanced d w) (s : ℕ) : reduce s w ∈ plane n d s := by
  refine mem_points.2 ⟨w, ?_, rfl⟩
  have h := congrArg (fun q : OddQ => (q : ℚ)) hw
  change (n : ℚ) * (w none : ℚ) = d * ∑ i, (w (some i) : ℚ)
  simpa using h

def shift (d a b : ℕ) (w : Lift n) : Lift n
  | none => a * w none + b * d
  | some i => a * w (some i) + b

lemma shift_balanced {w : Lift n} (hw : Balanced d w) (a b : ℕ) : Balanced d (shift d a b w) := by
  simp only [Balanced, shift, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hw ⊢
  linear_combination (a : OddQ) * hw

lemma shift_mod (d a b : ℕ) (w : Lift n) (i : Fin n) :
    reduce s (shift d a b w) (some i) = a * reduce s w (some i) + b := by
  simp [reduce, shift]

lemma admits_shift {a : ℕ} (ha : Odd a) (b : ℕ) (w : Lift n) (x : Fin n → Bool)
    (hx : ∑ i, (x i).toNat = d) :
    admits (reduce s (shift d a b w)) x ↔ admits (reduce s w) x := by
  have unit : IsUnit (a : ZMod (2 ^ s)) :=
    (ZMod.isUnit_iff_coprime _ _).2 ((Nat.coprime_two_right.2 ha).pow_right s)
  have h : (∑ i, if x i then reduce s (shift d a b w) (some i) else 0) =
      a * (∑ i, if x i then reduce s w (some i) else 0) + (b : ZMod (2 ^ s)) * d := by
    rw [← hx, Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h : x i <;> simp [shift_mod]
  unfold admits
  rw [h, show reduce s (shift d a b w) none = a * reduce s w none + b * d by simp [reduce, shift],
    add_left_inj]
  exact ⟨unit.mul_left_cancel, congrArg (_ * ·)⟩

lemma shift_slice {a : ℕ} (ha : Odd a) (b d : ℕ) (w : Lift n) :
    slice d (reduce s (shift d a b w)) = slice d (reduce s w) := by
  ext X
  simp only [slice, mem_filter, mem_univ, true_and]
  exact and_congr_right fun reg => forall_congr' fun j => admits_shift ha b w _ (reg.2 j)

lemma shift_moment {a : ℕ} (ha : Odd a) (b d : ℕ) (w : Lift n) :
    moment d (reduce s (shift d a b w)) = moment d (reduce s w) := by
  have eq : (fun x : Fin n → Bool => if ∑ i, (x i).toNat = d then
      (if admits (reduce s (shift d a b w)) x then (1 : ℝ) else 0) else 0) =
      fun x : Fin n → Bool => if ∑ i, (x i).toNat = d then
        (if admits (reduce s w) x then (1 : ℝ) else 0) else 0 := by
    funext x
    by_cases h : ∑ i, (x i).toNat = d
    · simp [h, admits_shift ha b w x h]
    · simp [h]
  unfold moment
  rw [eq]

def goodPoints (C : ℝ) (n d s : ℕ) : Finset (Point n s) := (plane n d s).filter (Small C d)

/-- A surviving table is counted for at least g²/2 points. -/
theorem orbit {X : Table n n} {w : Lift n} (hw : Balanced d w) (hn : Normal w)
    (small : Small C d (reduce (s + 1) w)) (mem : X ∈ slice d (reduce (s + 1) w)) :
    2 ^ s * 2 ^ (s + 1) ≤ #{u ∈ goodPoints C n d (s + 1) | X ∈ slice d u} := by
  let A := Fin (2 ^ s) × Fin (2 ^ (s + 1))
  let f : A → Point n (s + 1) := fun z => reduce (s + 1) (shift d (2 * z.1.val + 1) z.2.val w)
  have hA : #(univ : Finset A) = 2 ^ s * 2 ^ (s + 1) := by simp [A]
  rw [← hA]
  apply card_le_card_of_injOn f
  · intro z _
    have hodd : Odd (2 * z.1.val + 1) := ⟨_, rfl⟩
    refine mem_filter.2 ⟨mem_filter.2 ⟨in_plane (shift_balanced hw _ _) _, ?_⟩, ?_⟩
    · unfold Small f
      rw [shift_moment hodd]
      exact small
    · unfold f
      rw [shift_slice hodd]
      exact mem
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ eq
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hn
    have h0 := congrFun eq (some p)
    have h1 := congrFun eq (some q)
    simp only [f, shift_mod, reduce, hp, hq, map_zero, map_one, mul_zero, mul_one, zero_add] at h0 h1
    rw [h0, add_left_inj] at h1
    have eqj := congrArg ZMod.val h0
    have eqi := congrArg ZMod.val h1
    have bound (k : Fin (2 ^ s)) : 2 * k.val + 1 < 2 ^ (s + 1) := by rw [pow_succ]; omega
    rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt j'.isLt] at eqj
    rw [ZMod.val_natCast_of_lt (bound i), ZMod.val_natCast_of_lt (bound i')] at eqi
    change 2 * i.val + 1 = 2 * i'.val + 1 at eqi
    exact Prod.ext (Fin.ext (Nat.mul_left_cancel (by decide : 0 < 2) (Nat.add_right_cancel eqi))) (Fin.ext eqj)

/-- The last-modulus event, before division by the count of regular tables. -/
def survivors (C : ℝ) (n d s : ℕ) : Finset (Table n n) :=
  {X | ∃ w : Lift n, Balanced d w ∧ Normal w ∧ Small C d (reduce s w) ∧ X ∈ slice d (reduce s w)}

theorem final_count (hn : 0 < n) (hs : 1 ≤ s) (d : ℕ) (hC : 0 ≤ C) :
    (2 : ℝ) ^ s * #(survivors C n d s) ≤ 2 * C * total n d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  let S := survivors C n d (t + 1)
  let P := goodPoints C n d (t + 1)
  have low : #S * (2 ^ t * 2 ^ (t + 1)) ≤ ∑ u ∈ P, #(slice d u) := by
    calc #S * (2 ^ t * 2 ^ (t + 1)) = ∑ _ ∈ S, 2 ^ t * 2 ^ (t + 1) := by simp
      _ ≤ ∑ X ∈ S, #{u ∈ P | X ∈ slice d u} := by
        apply sum_le_sum
        intro X hX
        obtain ⟨-, w, bal, norm, sm, mem⟩ := mem_filter.1 hX
        exact orbit bal norm sm mem
      _ = ∑ u ∈ P, #{X ∈ S | X ∈ slice d u} := by simp_rw [card_filter]; rw [sum_comm]
      _ ≤ _ := sum_le_sum fun _ _ => card_le_card fun _ h => (mem_filter.1 h).2
  have cnt : (#S : ℝ) * ((2 : ℝ) ^ t * 2 ^ (t + 1)) ≤ ∑ u ∈ P, (#(slice d u) : ℝ) := by
    exact_mod_cast low
  have cardP : (#P : ℝ) ≤ ((2 : ℝ) ^ (t + 1)) ^ n := by
    exact_mod_cast (show #P ≤ (2 ^ (t + 1)) ^ n from
      (card_filter_le _ _).trans (plane_card hn d (t + 1)))
  have hT := total_nonneg n d
  apply le_of_mul_le_mul_left _ (show 0 < ((2 : ℝ) ^ (t + 1)) ^ n * 2 ^ t by positivity)
  change _ * ((2 : ℝ) ^ (t + 1) * (#S : ℝ)) ≤ _
  calc _ = ((2 : ℝ) ^ (t + 1)) ^ n * (#S * (2 ^ t * 2 ^ (t + 1) : ℝ)) := by ring
    _ ≤ ((2 : ℝ) ^ (t + 1)) ^ n * ∑ u ∈ P, (#(slice d u) : ℝ) := by gcongr
    _ ≤ ∑ _ ∈ P, C * 2 ^ (t + 1) * total n d := by
      rw [mul_sum]
      exact sum_le_sum fun _ hu => small_count (mem_filter.1 hu).2
    _ = #P * (C * 2 ^ (t + 1) * total n d) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ (t + 1)) ^ n * (C * 2 ^ (t + 1) * total n d) := by gcongr
    _ = _ := by rw [pow_succ]; ring

end MarginPoly
