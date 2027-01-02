module

public import Review.ExpansionTermsProof.CountsDefs

@[expose] public section

/-! # The joint law of two signed sums -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsCounts

open Finset
open scoped Classical

variable {m : ℕ}

/-- The probability of an event under fair signs. -/
def pr (P : (Fin m → Bool) → Prop) : ℝ := (univ.filter P).card / 2 ^ m

theorem pr_eq (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    pr P = ((univ.filter P).card : ℝ) / 2 ^ m := by
  unfold pr
  congr!

def Local (C : Finset (Fin m)) (P : (Fin m → Bool) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ C, x i = y i) → (P x ↔ P y)

def mix (C : Finset (Fin m)) (x y : Fin m → Bool) : Fin m → Bool := fun i => if i ∈ C then x i else y i

theorem mix_mix (C : Finset (Fin m)) (x y : Fin m → Bool) : mix C (mix C x y) (mix C y x) = x := by
  funext i
  by_cases h : i ∈ C <;> simp [mix, h]

/-- Events on disjoint sets of labels are independent. -/
theorem pr_and {C E : Finset (Fin m)} (hd : Disjoint C E) {P Q : (Fin m → Bool) → Prop}
    (hP : Local C P) (hQ : Local E Q) : pr (fun x => P x ∧ Q x) = pr P * pr Q := by
  have hc : (univ.filter P ×ˢ univ.filter Q).card =
      (univ.filter (fun x => P x ∧ Q x) ×ˢ (univ : Finset (Fin m → Bool))).card := by
    refine card_nbij' (fun p => (mix C p.1 p.2, mix C p.2 p.1))
      (fun p => (mix C p.1 p.2, mix C p.2 p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at h ⊢
      refine ⟨(hP _ _ fun i hi => ?_).mp h.1, (hQ _ _ fun i hi => ?_).mp h.2⟩
      · simp [mix, hi]
      · simp [mix, disjoint_right.mp hd hi]
    · rintro ⟨x, y⟩ h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at h ⊢
      refine ⟨(hP _ _ fun i hi => ?_).mp h.1, (hQ _ _ fun i hi => ?_).mp h.2⟩
      · simp [mix, hi]
      · simp [mix, disjoint_right.mp hd hi]
    · rintro ⟨x, y⟩ -
      simp only [mix_mix]
    · rintro ⟨x, y⟩ -
      simp only [mix_mix]
  rw [card_product, card_product, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hc
  have hc' : ((univ.filter P).card : ℝ) * (univ.filter Q).card =
      (univ.filter fun x => P x ∧ Q x).card * 2 ^ m := by exact_mod_cast hc
  rw [pr_eq fun x => P x ∧ Q x, pr, pr, div_mul_div_comm, hc', mul_div_mul_right _ _ (by positivity)]

theorem pr_or {P Q : (Fin m → Bool) → Prop} (h : ∀ x, P x → ¬ Q x) :
    pr (fun x => P x ∨ Q x) = pr P + pr Q := by
  rw [pr_eq fun x => P x ∨ Q x, filter_or, card_union_of_disjoint (disjoint_filter.mpr fun x _ => h x)]
  push_cast
  rw [add_div]
  rfl

theorem pr_congr {P Q : (Fin m → Bool) → Prop} (h : ∀ x, P x ↔ Q x) : pr P = pr Q := by
  rw [show P = Q from funext fun x => propext (h x)]

/-- Sum over the values of a statistic. -/
theorem pr_sum {ι : Type} (I : Finset ι) (P : (Fin m → Bool) → Prop) (Q : ι → (Fin m → Bool) → Prop)
    (h : ∀ x, ∃ i ∈ I, Q i x) (hu : ∀ x, ∀ i ∈ I, ∀ j ∈ I, Q i x → Q j x → i = j) :
    pr P = ∑ i ∈ I, pr fun x => Q i x ∧ P x := by
  have he : univ.filter P = I.biUnion fun i => univ.filter fun x => Q i x ∧ P x := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun hx => let ⟨i, hi, hq⟩ := h x; ⟨i, hi, hq, hx⟩, fun ⟨_, _, _, hx⟩ => hx⟩
  rw [pr, he, card_biUnion]
  · push_cast
    rw [sum_div]
    exact sum_congr rfl fun i _ => (pr_eq fun x => Q i x ∧ P x).symm
  · intro i hi j hj hij
    refine disjoint_filter.mpr fun x _ h1 h2 => hij (hu x i hi j hj h1.1 h2.1)

def count (C : Finset (Fin m)) (x : Fin m → Bool) : ℤ := ∑ i ∈ C, if x i then 1 else -1

theorem form_eq (C : Finset (Fin m)) (x : Fin m → Bool) : form C x = count C x := by
  rw [form, count, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> simp [sign]

theorem count_local (C : Finset (Fin m)) (P : ℤ → Prop) : Local C fun x => P (count C x) := by
  intro x y h
  have : count C x = count C y := sum_congr rfl fun i hi => by rw [h i hi]
  change P _ ↔ P _
  rw [this]

theorem count_abs (C : Finset (Fin m)) (x : Fin m → Bool) : count C x ∈ Icc (-(C.card : ℤ)) C.card := by
  have h : |count C x| ≤ C.card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun i _ => by cases x i <;> simp]
    simp
  exact mem_Icc.mpr (abs_le.mp h)

theorem D_succ (l : ℕ) (s : ℤ) : D (l + 1) s = (D l (s - 1) + D l (s + 1)) / 2 := by
  by_cases he : Even ((l : ℤ) + 1 + s)
  · obtain ⟨t, ht⟩ := he
    obtain rfl : s = t + t - l - 1 := by omega
    rcases lt_trichotomy t 0 with h | rfl | h
    · simp only [D]
      rw [ite_eq_right (by push_cast; omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    · simp only [D]
      rw [ite_eq_left ⟨⟨0, by push_cast; ring⟩, by push_cast; omega⟩, ite_eq_right (by push_cast; omega),
        ite_eq_left ⟨⟨0, by push_cast; ring⟩, by push_cast; omega⟩]
      have h1 : (((l + 1 : ℕ) : ℤ) + (0 + 0 - l - 1)) / 2 = 0 := by push_cast; omega
      have h2 : ((l : ℤ) + (0 + 0 - l - 1 + 1)) / 2 = 0 := by omega
      rw [h1, h2, pow_succ]
      simp
      ring
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, t = q + 1 := ⟨(t - 1).toNat, by omega⟩
      simp only [D]
      rw [ite_eq_left ⟨⟨(q : ℤ) + 1, by push_cast; ring⟩, by push_cast; omega⟩,
        ite_eq_left ⟨⟨(q : ℤ), by ring⟩, by omega⟩,
        ite_eq_left ⟨⟨(q : ℤ) + 1, by ring⟩, by omega⟩]
      have h1 : ((((l + 1 : ℕ) : ℤ) + ((q : ℤ) + 1 + (q + 1) - l - 1)) / 2).toNat = q + 1 := by
        push_cast; omega
      have h2 : (((l : ℤ) + ((q : ℤ) + 1 + (q + 1) - l - 1 - 1)) / 2).toNat = q := by omega
      have h3 : (((l : ℤ) + ((q : ℤ) + 1 + (q + 1) - l - 1 + 1)) / 2).toNat = q + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
      push_cast
      ring
  · have h1 : ¬ Even ((l : ℤ) + (s - 1)) := fun ⟨a, h⟩ => he ⟨a + 1, by omega⟩
    have h2 : ¬ Even ((l : ℤ) + (s + 1)) := fun ⟨a, h⟩ => he ⟨a, by omega⟩
    simp only [D]
    rw [ite_eq_right (by push_cast; tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]
    simp

theorem pr_bit (i : Fin m) (b : Bool) : pr (fun x => x i = b) = 1/2 := by
  have h1 : pr (fun x : Fin m → Bool => x i = b) = pr fun x => x i = !b := by
    rw [pr, pr]
    congr 2
    refine card_nbij' (fun x => Function.update x i (!(x i))) (fun x => Function.update x i (!(x i))) ?_ ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x hx; simpa using hx
    · intro x _; simp
    · intro x _; simp
  have h2 : pr (fun x : Fin m → Bool => x i = b ∨ x i = !b) = 1 := by
    rw [pr_eq fun x : Fin m → Bool => x i = b ∨ x i = !b,
      filter_true_of_mem (fun x _ => by cases x i <;> cases b <;> simp)]
    simp
  rw [pr_or (fun x h h' => by rw [h] at h'; cases b <;> simp at h'), ← h1] at h2
  linarith

/-- The law of one signed sum. -/
theorem pr_count (C : Finset (Fin m)) (s : ℤ) : pr (fun x => count C x = s) = D C.card s := by
  induction C using Finset.induction_on generalizing s with
  | empty =>
    simp only [count, sum_empty, card_empty, D, Nat.cast_zero, zero_add, pow_zero, div_one]
    by_cases h : s = 0
    · subst h
      simp [pr]
    · have : ¬ (0 = s) := fun h' => h h'.symm
      by_cases h' : Even s ∧ 0 ≤ s
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, (s / 2).toNat = q + 1 := ⟨(s / 2).toNat - 1, by
          obtain ⟨⟨a, ha⟩, h0⟩ := h'; omega⟩
        rw [ite_eq_left h', hq]
        simp [pr, this]
      · rw [ite_eq_right h']
        simp [pr, this]
  | insert i C hi ih =>
    have hd : Disjoint {i} C := disjoint_singleton_left.mpr hi
    have hl (b : Bool) : Local ({i} : Finset (Fin m)) fun x => x i = b := fun x y h => by
      change x i = b ↔ y i = b
      rw [h i (mem_singleton_self i)]
    have he : pr (fun x => count (insert i C) x = s) =
        pr fun x => (x i = true ∧ count C x = s - 1) ∨ (x i = false ∧ count C x = s + 1) := by
      refine pr_congr fun x => ?_
      rw [count, sum_insert hi]
      change (if x i then (1 : ℤ) else -1) + count C x = s ↔ _
      cases x i <;> simp <;> omega
    rw [he, pr_or (fun x h h' => by rw [h.1] at h'; simp at h'),
      pr_and hd (hl true) (count_local C (· = s - 1)), pr_and hd (hl false) (count_local C (· = s + 1)),
      pr_bit, pr_bit, ih, ih, card_insert_of_notMem hi, D_succ]
    ring

theorem pr_sign (C : Finset (Fin m)) (s : ℤ) :
    pr (fun x => count C x = 1 - s ∨ count C x = -1 - s) = T C.card s := by
  rw [pr_or (fun x h h' => by omega), pr_count, pr_count, T]

theorem count_split (A B : Finset (Fin m)) (x : Fin m → Bool) :
    count A x = count (A ∩ B) x + count (A \ B) x := by
  exact (sum_inter_add_sum_sdiff A B _).symm

theorem joint_eq (A B : Finset (Fin m)) :
    joint A B = ∑ s ∈ Icc (-((A ∩ B).card : ℤ)) (A ∩ B).card,
      D (A ∩ B).card s * T (A.card - (A ∩ B).card) s * T (B.card - (A ∩ B).card) s := by
  have h0 : joint A B = pr fun x => (count A x = 1 ∨ count A x = -1) ∧
      (count B x = 1 ∨ count B x = -1) := by
    rw [joint, pr]
    congr 3
    ext x
    simp only [mem_filter, mem_univ, true_and, form_eq]
    norm_cast
  rw [h0, pr_sum (Icc (-((A ∩ B).card : ℤ)) (A ∩ B).card) _ (fun s x => count (A ∩ B) x = s)
    (fun x => ⟨_, count_abs _ x, rfl⟩) (fun x i _ j _ h1 h2 => h1.symm.trans h2)]
  refine sum_congr rfl fun s _ => ?_
  have hA : (A \ B).card = A.card - (A ∩ B).card := by rw [card_sdiff, inter_comm]
  have hB : (B \ A).card = B.card - (A ∩ B).card := by rw [card_sdiff]
  have h1 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h2 : Disjoint (A ∩ B) (A \ B ∪ B \ A) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_inter, mem_union, mem_sdiff] at hi hi'
    tauto
  have hl : Local (A \ B ∪ B \ A) fun x => (count (A \ B) x = 1 - s ∨ count (A \ B) x = -1 - s) ∧
      (count (B \ A) x = 1 - s ∨ count (B \ A) x = -1 - s) := fun x y h =>
    and_congr (count_local (A \ B) (fun t => t = 1 - s ∨ t = -1 - s) x y fun i hi => h i (mem_union_left _ hi))
      (count_local (B \ A) (fun t => t = 1 - s ∨ t = -1 - s) x y fun i hi => h i (mem_union_right _ hi))
  rw [← hA, ← hB, ← pr_count, ← pr_sign, ← pr_sign, mul_assoc,
    ← pr_and h1 (count_local (A \ B) fun t => t = 1 - s ∨ t = -1 - s)
      (count_local (B \ A) fun t => t = 1 - s ∨ t = -1 - s),
    ← pr_and h2 (count_local (A ∩ B) (· = s)) hl]
  refine pr_congr fun x => and_congr_right fun h => ?_
  rw [count_split A B, count_split B A, inter_comm B A, h]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩ <;> constructor <;> omega
  · rintro ⟨h1 | h1, h2 | h2⟩ <;> constructor <;> omega

end FiniteMath.Verification.ExpansionTermsCounts
end
