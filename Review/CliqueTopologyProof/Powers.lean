module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Sums of powers of two

If a sum of few powers of two has a long run of binary digits zero, then the powers can be cut there. -/

namespace CliqueTopology

open Finset

variable {ι : Type*} {s : Finset ι} {f : ι → ℕ}

/-- The terms from `2^p` on do not change the remainder modulo `2^p`. -/
lemma low_mod (s : Finset ι) (f : ι → ℕ) (p : ℕ) :
    (∑ i ∈ s with f i < p, 2^f i) % 2^p = (∑ i ∈ s, 2^f i) % 2^p := by
  rw [← sum_filter_add_sum_filter_not s (fun i => f i < p)]
  have h : 2^p ∣ ∑ i ∈ s with ¬f i < p, 2^f i :=
    dvd_sum fun i hi => pow_dvd_pow 2 (not_lt.mp (mem_filter.mp hi).2)
  obtain ⟨c, hc⟩ := h
  rw [hc, Nat.add_mul_mod_self_left]

/-- Digits zero do not change the remainder. -/
lemma mod_zeros {k a : ℕ} : ∀ {ℓ : ℕ}, (∀ j, a ≤ j → j < a+ℓ → k.testBit j = false) → k % 2^(a+ℓ) = k % 2^a
  | 0, _ => rfl
  | ℓ+1, h => by
    rw [← add_assoc, Nat.mod_pow_succ, ← Nat.toNat_testBit, h (a+ℓ) (by omega) (by omega),
      mod_zeros fun j h1 h2 => h j h1 (by omega)]
    simp

/-- The lemma on cutting a sum of powers of two, for a family over a finite set. -/
theorem cut_set [DecidableEq ι] {a ℓ : ℕ} (long : #s ≤ ℓ+1)
    (zero : ∀ j, a ≤ j → j < a+ℓ → (∑ i ∈ s, 2^f i).testBit j = false) :
    ∃ p, a ≤ p ∧ p ≤ a+ℓ ∧ ∑ i ∈ s with f i < p, 2^f i = (∑ i ∈ s, 2^f i) % 2^a := by
  by_contra! no
  have form : ∀ j ≤ ℓ, ∃ u, 1 ≤ u ∧
      ∑ i ∈ s with f i < a+j, 2^f i = (∑ i ∈ s, 2^f i) % 2^a + 2^(a+j)*u := by
    intro j hj
    have h1 := low_mod s f (a+j)
    rw [mod_zeros (a := a) (ℓ := j) fun i h1 h2 => zero i h1 (by omega)] at h1
    have h2 := Nat.mod_add_div (∑ i ∈ s with f i < a+j, 2^f i) (2^(a+j))
    rw [h1] at h2
    refine ⟨_, Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, h2.symm⟩
    rw [h0, mul_zero, add_zero] at h2
    exact no (a+j) (by omega) (by omega) h2.symm
  have main : ∀ j ≤ ℓ, ∀ u, 1 ≤ u →
      ∑ i ∈ s with f i < a+j, 2^f i = (∑ i ∈ s, 2^f i) % 2^a + 2^(a+j)*u →
      j+1+u ≤ #(s.filter fun i => f i < a+j) := by
    intro j
    induction j with
    | zero =>
      intro _ u hu h
      have h2 : 2 * ∑ i ∈ s with f i < a+0, 2^f i ≤ #(s.filter fun i => f i < a+0) * 2^a := by
        rw [mul_sum, ← smul_eq_mul (#_)]
        refine sum_le_card_nsmul _ _ _ fun i hi => ?_
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hi).2
      rw [h, add_zero] at h2
      have h3 : (2*u) * 2^a ≤ #(s.filter fun i => f i < a) * 2^a := by
        refine le_trans ?_ h2
        rw [mul_add, show 2*(2^a*u) = 2*u*2^a by ring]
        exact Nat.le_add_left _ _
      have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.two_pow_pos a)
      rw [add_zero]
      omega
    | succ j ih =>
      intro hj u' hu' h'
      obtain ⟨u, hu, h⟩ := form j (by omega)
      have hc := ih (by omega) u hu h
      have split : s.filter (fun i => f i < a+(j+1)) =
          s.filter (fun i => f i < a+j) ∪ s.filter (fun i => f i = a+j) := by
        rw [← filter_or]
        exact filter_congr fun i _ => by omega
      have dis : Disjoint (s.filter fun i => f i < a+j) (s.filter fun i => f i = a+j) :=
        disjoint_filter.mpr fun i _ h1 h2 => by omega
      have same : ∑ i ∈ s with f i = a+j, 2^f i = #(s.filter fun i => f i = a+j) * 2^(a+j) := by
        rw [← smul_eq_mul]
        exact sum_const_nat (fun i hi => by rw [(mem_filter.mp hi).2]) |>.trans (smul_eq_mul ..).symm
      rw [split, sum_union dis, h, same] at h'
      rw [split, card_union_of_disjoint dis]
      have h5 : (u + #(s.filter fun i => f i = a+j)) * 2^(a+j) = (2*u') * 2^(a+j) := by
        rw [show a+(j+1) = a+j+1 by omega, pow_succ] at h'
        linarith
      have h6 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h5
      omega
  obtain ⟨u, hu, h⟩ := form ℓ le_rfl
  have h1 := main ℓ le_rfl u hu h
  have h2 := card_filter_le s fun i => f i < a+ℓ
  omega

/-- If powers of two add up to `2^e`, then no exponent is much smaller than `e`. -/
theorem powers_set [DecidableEq ι] {e : ℕ} (sum : ∑ i ∈ s, 2^f i = 2^e) {i : ι} (hi : i ∈ s) :
    e+1 ≤ f i + #s ∧ f i ≤ e := by
  have pos := card_pos.mpr ⟨i, hi⟩
  constructor
  · by_contra! h
    obtain ⟨p, h1, -, h3⟩ := cut_set (s := s) (f := f) (a := f i + 1) (ℓ := #s-1) (by omega) (by
      intro j h1 h2
      rw [sum, Nat.testBit_two_pow]
      simp; omega)
    rw [sum, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega)), sum_eq_zero_iff] at h3
    exact (Nat.two_pow_pos (f i)).ne' (h3 i (mem_filter.mpr ⟨hi, by omega⟩))
  · have h := single_le_sum (f := fun i => 2^f i) (fun _ _ => Nat.zero_le _) hi
    rw [sum] at h
    exact (Nat.pow_le_pow_iff_right (by decide)).mp h

/-- Cut off the terms of the highest digit. -/
theorem cut_top [DecidableEq ι] {R a ℓ t : ℕ} (sum : ∑ i ∈ s, 2^f i = R + 2^t) (hR : R < 2^a) (ht : a+ℓ ≤ t)
    (long : #s ≤ ℓ+1) : ∃ s₁ ⊆ s, ∑ i ∈ s₁, 2^f i = R ∧ ∑ i ∈ s \ s₁, 2^f i = 2^t := by
  obtain ⟨p, -, -, h⟩ := cut_set (s := s) (f := f) (a := a) (ℓ := ℓ) long (by
    intro j h1 h2
    rw [sum, add_comm, Nat.testBit_two_pow_add_gt (by omega)]
    exact Nat.testBit_lt_two_pow (hR.trans_le (Nat.pow_le_pow_right (by decide) h1)))
  rw [sum, Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show a ≤ t by omega)), add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt hR] at h
  refine ⟨_, filter_subset _ _, h, ?_⟩
  have h2 := sum_sdiff (f := fun i => 2^f i) (filter_subset (fun i => f i < p) s)
  rw [h, sum] at h2
  omega

lemma sum_lt {r : ℕ} (t : Fin (r+1) → ℕ) (gap : ∀ i j, i < j → t i < t j) :
    ∑ j, 2^t j < 2^(t (Fin.last r) + 1) := by
  induction r with
  | zero => simp [pow_succ]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j => t j.castSucc) fun i j h => gap _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)
    have h2 : 2^(t (Fin.last r).castSucc + 1) ≤ 2^t (Fin.last (r+1)) :=
      Nat.pow_le_pow_right (by decide) (gap _ _ (Fin.castSucc_lt_last _))
    rw [pow_succ]
    omega

/-- Cut the powers into groups, one for each digit of the sum. -/
theorem groups [DecidableEq ι] {ℓ r : ℕ} (t : Fin (r+1) → ℕ) (gap : ∀ i j, i < j → t i + ℓ + 1 ≤ t j)
    (long : #s ≤ ℓ+1) (sum : ∑ i ∈ s, 2^f i = ∑ j, 2^t j) :
    ∃ c : ι → Fin (r+1), ∀ j, ∑ i ∈ s with c i = j, 2^f i = 2^t j := by
  induction r generalizing s with
  | zero =>
    refine ⟨fun _ => 0, fun j => ?_⟩
    rw [Fin.fin_one_eq_zero j, filter_true_of_mem fun _ _ => rfl, sum]; simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc] at sum
    have small := sum_lt (fun j : Fin (r+1) => t j.castSucc) fun i j h =>
      (by omega : t i.castSucc < t i.castSucc + ℓ + 1).trans_le
        (gap _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
    have last := gap (Fin.last r).castSucc (Fin.last (r+1)) (Fin.castSucc_lt_last _)
    obtain ⟨s₁, hs, h1, h2⟩ := cut_top (ℓ := ℓ) sum small (by omega) long
    obtain ⟨c, hc⟩ := ih (s := s₁) (fun j => t j.castSucc)
      (fun i j h => gap _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) ((card_le_card hs).trans long) h1
    refine ⟨fun i => if i ∈ s₁ then (c i).castSucc else Fin.last (r+1), fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      rw [← h2]
      refine sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [mem_filter, mem_sdiff]
      refine and_congr_right fun _ => ?_
      by_cases h : i ∈ s₁ <;> simp [h]
    | cast j =>
      rw [← hc j]
      refine sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [mem_filter]
      by_cases h : i ∈ s₁
      · simp [h, hs h]
      · simp only [h, ite_false, false_and, iff_false, not_and]
        exact fun _ => (Fin.castSucc_lt_last j).ne'

/-- The groups are not empty, and so none of them has many members. Their exponents are near to the
place of the digit. -/
theorem groups_near [DecidableEq ι] {ℓ r : ℕ} (t : Fin (r+1) → ℕ) (gap : ∀ i j, i < j → t i + ℓ + 1 ≤ t j)
    (long : #s ≤ ℓ+1) (sum : ∑ i ∈ s, 2^f i = ∑ j, 2^t j) :
    ∃ c : ι → Fin (r+1), (∀ j, ∑ i ∈ s with c i = j, 2^f i = 2^t j) ∧ (∀ j, ∃ i ∈ s, c i = j) ∧
      ∀ i ∈ s, f i ≤ t (c i) ∧ t (c i) + r + 1 ≤ f i + #s := by
  obtain ⟨c, hc⟩ := groups t gap long sum
  have ne : ∀ j, (s.filter fun i => c i = j).Nonempty := by
    intro j
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hc j
    rw [h, sum_empty] at this
    exact (Nat.two_pow_pos _).ne this
  refine ⟨c, hc, fun j => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi⟩ := ne j
    exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  · have h := powers_set (hc (c i)) (mem_filter.mpr ⟨hi, rfl⟩)
    have h1 := card_eq_sum_card_fiberwise (s := s) (t := univ) (f := c) fun _ _ => mem_coe.mpr (mem_univ _)
    rw [← add_sum_erase _ _ (mem_univ (c i))] at h1
    have h2 := card_nsmul_le_sum (univ.erase (c i)) (fun j => #(s.filter fun i => c i = j)) 1
      fun j _ => card_pos.mpr (ne j)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega

end CliqueTopology
