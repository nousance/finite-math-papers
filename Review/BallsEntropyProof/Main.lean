module

public import Review.BallsEntropyProof.Step

@[expose] public section

/-! The entropy inequality on binary words, with the loss outside the equality case. -/

noncomputable section
namespace BallsEnt
open Finset Module
open scoped Classical
open BallsFill (words mem_words card_words mean)

variable {ι : Type} [Fintype ι]

/-- U consists of all zero-sum vectors supported on J. -/
def Full (U : Submodule ℝ (ι → ℝ)) (J : Finset ι) : Prop :=
  ∀ u, u ∈ U ↔ (∑ i, u i = 0) ∧ ∀ i, i ∉ J → u i = 0

lemma full_num {U : Submodule ℝ (ι → ℝ)} {J : Finset ι} (h : Full U J) (x : ι → Bool) :
    num U x = (#J).choose (wgt (res J x)) := by
  rw [← count_on]
  unfold num
  congr 1; ext y
  simp only [mem_filter, mem_univ, true_and, h (dif y x), sum_dif, dif_eq_zero, sub_eq_zero, Nat.cast_inj]

lemma full_mean {U : Submodule ℝ (ι → ℝ)} {J : Finset ι} (h : Full U J) (p : ℝ) : meanLog U p = mean (#J) p := by
  rw [← mean_on p J]
  unfold meanLog
  simp only [full_num h]

lemma meanLog_bot (p : ℝ) : meanLog (⊥ : Submodule ℝ (ι → ℝ)) p = 0 := by
  unfold meanLog; simp [num_bot]

/-! ### The loss when the coset sees something outside J -/

def isBit (r : ℝ) : Prop := r = 0 ∨ r = 1

def bv (b : Bool) : ℝ := if b then 1 else 0

def miss (p t : ℝ) : ℝ := ∑ v : Bool, if isBit (bv v + t) then 0 else bit p v

lemma miss_pair {p t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ht : t ≠ 0) : 1 ≤ miss p t + miss p (-t) := by
  have hq : 0 ≤ 1 - p := by linarith
  unfold miss isBit bv bit
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, zero_add]
  by_cases h2 : t = 1
  · subst h2; norm_num
  by_cases h3 : t = -1
  · subst h3; norm_num
  have a1 : ¬ (1 + t = 0 ∨ 1 + t = 1) := by rintro (h | h); exacts [h3 (by linarith), ht (by linarith)]
  have a2 : ¬ (t = 0 ∨ t = 1) := by rintro (h | h); exacts [ht h, h2 h]
  rw [ite_eq_right a1, ite_eq_right a2]
  have b1 : 0 ≤ if (1 + -t = 0 ∨ 1 + -t = 1) then 0 else p := by split_ifs <;> linarith
  have b2 : 0 ≤ if (-t = 0 ∨ -t = 1) then 0 else 1 - p := by split_ifs <;> linarith
  linarith

lemma miss_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℝ) : 0 ≤ miss p t := by
  unfold miss
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact le_rfl
  · exact bit_nonneg h0 h1 v

/-- At least j - 1 of the pairs differ. -/
lemma miss_total {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (J : Finset ι) (c : ι → ℝ) {i0 i1 : ι} (hi0 : i0 ∈ J) (hi1 : i1 ∈ J)
    (hc0 : c i0 = 0) (hc1 : c i1 ≠ 0) : (#J : ℝ) - 1 ≤ ∑ i ∈ J, ∑ k ∈ J, miss p (c k - c i) := by
  set Z := J.filter fun i => c i = 0 with hZ
  set N := J.filter fun i => ¬ c i = 0 with hN
  have hs : #Z + #N = #J := Finset.card_filter_add_card_filter_not _
  have hz : 1 ≤ #Z := card_pos.2 ⟨i0, mem_filter.2 ⟨hi0, hc0⟩⟩
  have hn : 1 ≤ #N := card_pos.2 ⟨i1, mem_filter.2 ⟨hi1, hc1⟩⟩
  have hsplit : ∀ F : ι → ℝ, ∑ i ∈ J, F i = ∑ i ∈ Z, F i + ∑ i ∈ N, F i := fun F =>
    (Finset.sum_filter_add_sum_filter_not J (fun i => c i = 0) F).symm
  have nn : ∀ (A B : Finset ι), 0 ≤ ∑ i ∈ A, ∑ k ∈ B, miss p (c k - c i) := fun A B =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => miss_nonneg h0 h1 _
  have e1 : ∑ i ∈ J, ∑ k ∈ J, miss p (c k - c i) = (∑ i ∈ Z, ∑ k ∈ Z, miss p (c k - c i) + ∑ i ∈ Z, ∑ k ∈ N, miss p (c k - c i)) +
      (∑ i ∈ N, ∑ k ∈ Z, miss p (c k - c i) + ∑ i ∈ N, ∑ k ∈ N, miss p (c k - c i)) := by
    rw [hsplit, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [hsplit]
  have e2 : (#Z : ℝ) * #N ≤ ∑ i ∈ Z, ∑ k ∈ N, miss p (c k - c i) + ∑ i ∈ N, ∑ k ∈ Z, miss p (c k - c i) := by
    rw [Finset.sum_comm (s := N) (t := Z), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    have : ∑ i ∈ Z, ∑ k ∈ N, (1 : ℝ) = (#Z : ℝ) * #N := by simp
    rw [← this]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
    have a := (mem_filter.1 hi).2
    have b := (mem_filter.1 hk).2
    have := miss_pair h0 h1 (t := c k - c i) (by rw [a, sub_zero]; exact b)
    rwa [neg_sub] at this
  have e3 : (#J : ℝ) - 1 ≤ #Z * #N := by
    have hs' : (#J : ℝ) = #Z + #N := by exact_mod_cast hs.symm
    have hz' : (1 : ℝ) ≤ #Z := by exact_mod_cast hz
    have hn' : (1 : ℝ) ≤ #N := by exact_mod_cast hn
    rw [hs']; nlinarith
  have := nn Z Z; have := nn N N
  linarith

/-- The logarithm of a proportion M / j. -/
lemma log_ratio {j M : ℕ} (hj : 2 ≤ j) (hM : 1 ≤ M) (hMj : M ≤ j) :
    ((j : ℝ) - M) * Real.log (j / (j - 1)) ≤ Real.log (j / M) := by
  have hj0 : (0 : ℝ) < j := by positivity
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by have : (2 : ℝ) ≤ j := by exact_mod_cast hj
                                         linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ((j : ℝ) - M) = ((j - M : ℕ) : ℝ) := by rw [Nat.cast_sub hMj]
  rw [e, ← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  have h1 := one_add_mul_le_pow (a := -(1 / j : ℝ)) (by
    have : (1 / j : ℝ) ≤ 1 := by rw [div_le_one hj0]; linarith
    linarith) (j - M)
  have h2 : (1 : ℝ) + ((j - M : ℕ) : ℝ) * -(1 / j) = M / j := by rw [← e]; field_simp; ring
  have h3 : (1 : ℝ) + -(1 / j) = (j - 1) / j := by field_simp; ring
  rw [h2, h3] at h1
  have h4 : ((j : ℝ) / (j - 1)) ^ (j - M) = ((((j : ℝ) - 1) / j) ^ (j - M))⁻¹ := by rw [← inv_pow, inv_div]
  rw [h4, show (j : ℝ) / M = ((M : ℝ) / j)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by positivity) h1

lemma log_unit {j : ℕ} (hj : 2 ≤ j) : Real.log 2 ≤ ((j : ℝ) - 1) * Real.log (j / (j - 1)) := by
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by have : (2 : ℝ) ≤ j := by exact_mod_cast hj
                                         linarith
  have e : ((j : ℝ) - 1) = ((j - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
  nth_rewrite 1 [e]
  rw [← Real.log_pow]
  refine Real.log_le_log (by norm_num) ?_
  have hpos : 0 < (1 / (j - 1) : ℝ) := by positivity
  have h1 := one_add_mul_le_pow (a := (1 / (j - 1) : ℝ)) (by linarith) (j - 1)
  rw [← e] at h1
  have h2 : (1 : ℝ) + (j - 1) * (1 / (j - 1)) = 2 := by field_simp; ring
  have h3 : (1 : ℝ) + 1 / (j - 1) = j / (j - 1) := by field_simp; ring
  rw [h2, h3] at h1; exact h1

/-- The word with a single one at i in J, and letter v at m. -/
lemma prob_single (p : ℝ) (J : Finset ι) (i m : ι) (hi : i ∈ J) (hm : m ∉ J) (v : Bool) :
    ∑ x : ι → Bool with (∀ a ∈ J, x a = decide (a = i)) ∧ x m = v, wt p x = p * (1 - p) ^ (#J - 1) * bit p v := by
  let g : ι → Bool → ℝ := fun a b => if a ∈ J then (if b = decide (a = i) then bit p b else 0) else if a = m then (if b = v then bit p b else 0) else bit p b
  have h1 : ∀ x : ι → Bool, (if (∀ a ∈ J, x a = decide (a = i)) ∧ x m = v then wt p x else 0) = ∏ a, g a (x a) := by
    intro x
    split_ifs with h
    · refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a ∈ J
      · simp [g, ha, h.1 a ha]
      · by_cases hma : a = m
        · subst hma; simp [g, ha, h.2]
        · simp [g, ha, hma]
    · symm
      rw [Finset.prod_eq_zero_iff]
      by_cases h2 : ∀ a ∈ J, x a = decide (a = i)
      · have h3 : x m ≠ v := fun h3 => h ⟨h2, h3⟩
        exact ⟨m, mem_univ _, by simp [g, hm, h3]⟩
      · push Not at h2
        obtain ⟨a, ha, h3⟩ := h2
        exact ⟨a, mem_univ _, by simp only [g, ha, ite_true, ite_eq_right h3]⟩
  rw [Finset.sum_filter, Finset.sum_congr rfl fun x _ => h1 x, sum_prod]
  have h2 : ∀ a, ∑ b, g a b = if a ∈ J then (if a = i then p else 1 - p) else if a = m then bit p v else 1 := by
    intro a
    by_cases ha : a ∈ J
    · by_cases hai : a = i <;> simp [g, ha, hai, bit]
    · by_cases hma : a = m
      · simp only [g, ha, hma, ite_false, ite_true]; cases v <;> simp [bit, ← hma, ha]
      · simp [g, ha, hma, bit]
  simp only [h2]
  rw [← Finset.prod_mul_prod_compl J]
  have h3 : ∏ a ∈ J, (if a ∈ J then (if a = i then p else 1 - p) else if a = m then bit p v else 1) = p * (1 - p) ^ (#J - 1) := by
    rw [Finset.prod_congr rfl (g := fun a => if a = i then p else 1 - p) (fun a ha => by rw [ite_eq_left ha]),
      ← Finset.mul_prod_erase _ _ hi, ite_eq_left rfl,
      Finset.prod_congr rfl (g := fun _ => 1 - p) (fun a ha => by rw [ite_eq_right (mem_erase.1 ha).1]), prod_const, card_erase_of_mem hi]
  have h4 : ∏ a ∈ Jᶜ, (if a ∈ J then (if a = i then p else 1 - p) else if a = m then bit p v else 1) = bit p v := by
    rw [Finset.prod_congr rfl (g := fun a => if a = m then bit p v else 1) (fun a ha => by rw [ite_eq_right (mem_compl.1 ha)])]
    rw [Finset.prod_ite_eq' Jᶜ m]; simp [hm]
  rw [h3, h4]

end BallsEnt
