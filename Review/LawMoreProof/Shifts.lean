module

public import Review.LawMoreProof.Counts

@[expose] public section

/-! The two changes of order in the section "Zero versus coincidence". -/

noncomputable section
namespace FiniteMath.LawExamples
open Finset Filter Matrix
open scoped Classical Topology

variable {k : ℕ} {a : ℝ}

/-! ## The letters zero and one -/

theorem bit_max (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    max (zmass bit (two a) ^ k) (coll (two a) k) = if 1 / 2 < a then a ^ k else agree a k := by
  rw [bit_zmass, two_coll]
  split_ifs with h
  · exact max_eq_left ((bit_bases ha ha' hk).1.2 h).le
  · exact max_eq_right (not_lt.1 fun h' => h ((bit_bases ha ha' hk).1.1 h'))

theorem bit_rate (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.log (prob (n := n) bit (two a) (atLeast k)) / n) atTop
      (𝓝 (Real.log (if 1 / 2 < a then a ^ k else agree a k))) ∧
    Tendsto (fun n : ℕ => Real.log (prob (n := n) bit (two a) (exactly k)) / n) atTop
      (𝓝 (Real.log (if 1 / 2 < a then a ^ k else agree a k))) := by
  rw [← bit_max ha ha' hk]
  exact log_rate bit_injective (two_pos ha ha') (two_sum a) hk

theorem bit_above (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) (h : 1 / 2 < a) :
    coll (two a) k < zmass bit (two a) ^ k := by
  rw [bit_zmass, two_coll]
  exact (bit_bases ha ha' hk).1.2 h

theorem bit_below (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) (h : a < 1 / 2) :
    zmass bit (two a) ^ k < coll (two a) k := by
  rw [bit_zmass, two_coll]
  exact (bit_bases ha ha' hk).2.2 h

theorem bit_leading (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    (1 / 2 < a →
      Tendsto (fun n : ℕ => prob (n := n) bit (two a) (atLeast k) /
        (2 * (n.choose k : ℝ) * a ^ (k * n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => prob (n := n) bit (two a) (exactly k) /
        (2 * (n.choose k : ℝ) * a ^ (k * n))) atTop (𝓝 1)) ∧
    (a < 1 / 2 →
      Tendsto (fun n : ℕ => prob (n := n) bit (two a) (atLeast k) /
        (2 * (n.choose (k + 1) : ℝ) * agree a k ^ n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => prob (n := n) bit (two a) (exactly k) /
        (2 * (n.choose (k + 1) : ℝ) * agree a k ^ n)) atTop (𝓝 1)) := by
  constructor
  · intro h
    have hl := leading_zero (k := k) bit_injective (two_pos ha ha') (two_sum a) (two_ne h.ne') hk (bit_above ha ha' hk h)
    rwa [bit_zmass] at hl
  · intro h
    have hl := leading_prop (k := k) bit_injective (two_pos ha ha') (two_sum a) (two_ne h.ne) hk (bit_below ha ha' hk h)
    rwa [count_one bit_injective (two_pos ha ha') (bit_symmetries ha'), two_coll, Nat.cast_one, one_pow, mul_one] at hl

theorem bit_zero_share (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    (1 / 2 < a → Tendsto (zeroShare bit (two a) k) atTop (𝓝 1)) ∧
    (a ≤ 1 / 2 → Tendsto (zeroShare bit (two a) k) atTop (𝓝 0)) := by
  refine ⟨fun h => zero_share_one bit_injective (two_pos ha ha') (two_sum a) (two_ne h.ne') hk
    (bit_above ha ha' hk h), fun h => zero_share_zero (two_pos ha ha') (two_sum a) hk ?_⟩
  rw [bit_zmass, two_coll]
  exact not_lt.1 fun h' => absurd ((bit_bases ha ha' hk).1.1 h') (not_lt.2 h)

theorem bit_copy_share (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    (a < 1 / 2 → Tendsto (copyShare {1} bit (two a) k) atTop (𝓝 1)) ∧
    (1 / 2 < a → Tendsto (copyShare {1} bit (two a) k) atTop (𝓝 0)) := by
  have e : copyShare {1} bit (two a) k = fun n =>
      prob (n := n) bit (two a) (props (two a) bit k) / prob (n := n) bit (two a) (atLeast k) :=
    funext fun n => copyShare_eq
      ((symmetries_eq bit_injective (two_pos ha ha')).symm.trans (bit_symmetries ha')) (by simp) (by simp) (by simp) n
  rw [e]
  exact ⟨fun h => prop_share_one bit_injective (two_pos ha ha') (two_sum a) (two_ne h.ne) hk (bit_below ha ha' hk h),
    fun h => prop_share_zero bit_injective (two_pos ha ha') (two_sum a) (two_ne h.ne') hk (bit_above ha ha' hk h)⟩

/-! ## The letters minus one, zero and one -/

theorem three_coll (a : ℝ) (k : ℕ) : coll (three a) k = base a k := (base_eq a k).symm

theorem trit_max (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    max (zmass trit (three a) ^ k) (coll (three a) k) = if 1 / 3 < a then a ^ k else base a k := by
  rw [trit_zmass, three_coll]
  split_ifs with h
  · exact max_eq_left ((trit_bases ha ha' hk).1.2 h).le
  · exact max_eq_right (not_lt.1 fun h' => h ((trit_bases ha ha' hk).1.1 h'))

theorem trit_rate (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.log (prob (n := n) trit (three a) (atLeast k)) / n) atTop
      (𝓝 (Real.log (if 1 / 3 < a then a ^ k else base a k))) ∧
    Tendsto (fun n : ℕ => Real.log (prob (n := n) trit (three a) (exactly k)) / n) atTop
      (𝓝 (Real.log (if 1 / 3 < a then a ^ k else base a k))) := by
  rw [← trit_max ha ha' hk]
  exact log_rate trit_injective (three_pos ha ha') (three_sum a) hk

theorem trit_above (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) (h : 1 / 3 < a) :
    coll (three a) k < zmass trit (three a) ^ k := by
  rw [trit_zmass, three_coll]
  exact (trit_bases ha ha' hk).1.2 h

theorem trit_below (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) (h : a < 1 / 3) :
    zmass trit (three a) ^ k < coll (three a) k := by
  rw [trit_zmass, three_coll]
  exact (trit_bases ha ha' hk).2.2 h

theorem trit_leading (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    (1 / 3 < a →
      Tendsto (fun n : ℕ => prob (n := n) trit (three a) (atLeast k) /
        (2 * (n.choose k : ℝ) * a ^ (k * n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => prob (n := n) trit (three a) (exactly k) /
        (2 * (n.choose k : ℝ) * a ^ (k * n))) atTop (𝓝 1)) ∧
    (a < 1 / 3 →
      Tendsto (fun n : ℕ => prob (n := n) trit (three a) (atLeast k) /
        (2 * 2 ^ k * (n.choose (k + 1) : ℝ) * base a k ^ n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => prob (n := n) trit (three a) (exactly k) /
        (2 * 2 ^ k * (n.choose (k + 1) : ℝ) * base a k ^ n)) atTop (𝓝 1)) := by
  constructor
  · intro h
    have hl := leading_zero (k := k) trit_injective (three_pos ha ha') (three_sum a) (three_ne h.ne') hk
      (trit_above ha ha' hk h)
    rwa [trit_zmass] at hl
  · intro h
    have hl := leading_prop (k := k) trit_injective (three_pos ha ha') (three_sum a) (three_ne h.ne) hk
      (trit_below ha ha' hk h)
    rwa [trit_count ha ha', three_coll, Nat.cast_ofNat] at hl

theorem trit_zero_share (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    (1 / 3 < a → Tendsto (zeroShare trit (three a) k) atTop (𝓝 1)) ∧
    (a ≤ 1 / 3 → Tendsto (zeroShare trit (three a) k) atTop (𝓝 0)) := by
  refine ⟨fun h => zero_share_one trit_injective (three_pos ha ha') (three_sum a) (three_ne h.ne') hk
    (trit_above ha ha' hk h), fun h => zero_share_zero (three_pos ha ha') (three_sum a) hk ?_⟩
  rw [trit_zmass, three_coll]
  exact not_lt.1 fun h' => absurd ((trit_bases ha ha' hk).1.1 h') (not_lt.2 h)

theorem trit_copy_share (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) :
    (a < 1 / 3 → Tendsto (copyShare {1, -1} trit (three a) k) atTop (𝓝 1)) ∧
    (1 / 3 < a → Tendsto (copyShare {1, -1} trit (three a) k) atTop (𝓝 0)) := by
  have e : copyShare {1, -1} trit (three a) k = fun n =>
      prob (n := n) trit (three a) (props (three a) trit k) / prob (n := n) trit (three a) (atLeast k) :=
    funext fun n => copyShare_eq
      ((symmetries_eq trit_injective (three_pos ha ha')).symm.trans (trit_symmetries ha')) (by simp) (by simp)
      (by rintro s (rfl | rfl) t (rfl | rfl) <;> norm_num) n
  rw [e]
  exact ⟨fun h => prop_share_one trit_injective (three_pos ha ha') (three_sum a) (three_ne h.ne) hk
      (trit_below ha ha' hk h),
    fun h => prop_share_zero trit_injective (three_pos ha ha') (three_sum a) (three_ne h.ne') hk
      (trit_above ha ha' hk h)⟩

end FiniteMath.LawExamples
