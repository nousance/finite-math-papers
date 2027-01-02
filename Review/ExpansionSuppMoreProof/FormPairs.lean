module

public import Review.ExpansionSuppMoreProof.SpacesDefs
public import Review.ExpansionTermsProof.FormsTable

@[expose] public section

/-! # The table of pairs of forms -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore

open Module Finset FiniteMath.Verification.ExpansionSuppSpaces
open scoped Classical

variable {m : ℕ}

local notation "Old" => FiniteMath.Verification.ExpansionTermsCounts.joint

theorem mem_support {a : Fin m → ℝ} {i : Fin m} : i ∈ support a ↔ a i ≠ 0 := by simp [support]

theorem sign_eqv (a b : Bool) : sign (a == b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

theorem exists_sign {r : ℝ} (h : r = 1 ∨ r = -1) : ∃ e, sign e = r := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

theorem sign_square (a : Bool) : sign a * sign a = 1 := by cases a <;> simp [sign]

/-- After sign changes on the coordinates both forms have positive coefficients. -/
theorem joint_support {a b : Fin m → ℝ} (ha : Form a) (hb : Form b) (c : Bool)
    (hab : ∀ i ∈ support a ∩ support b, b i = sign c * a i) :
    joint a b = Old (support a) (support b) := by
  have he : ∀ i, ∃ e, (a i ≠ 0 → sign e = a i) ∧ (b i ≠ 0 → sign e = sign c * b i) := by
    intro i
    by_cases h : a i = 0
    · by_cases h' : b i = 0
      · exact ⟨true, fun h1 => (h1 h).elim, fun h1 => (h1 h').elim⟩
      · obtain ⟨e, he⟩ := exists_sign (r := sign c * b i) (by
          rcases (hb i).resolve_left h' with h1 | h1 <;> rw [h1] <;> cases c <;> simp [sign])
        exact ⟨e, fun h1 => (h1 h).elim, fun _ => he⟩
    · obtain ⟨e, he⟩ := exists_sign ((ha i).resolve_left h)
      refine ⟨e, fun _ => he, fun h' => ?_⟩
      rw [hab i (mem_inter.mpr ⟨mem_support.mpr h, mem_support.mpr h'⟩), ← mul_assoc, sign_square,
        one_mul, he]
  choose e h1 h2 using he
  have s1 : ∀ x : Fin m → Bool, ∑ i, a i * sign (e i == x i) = ∑ i ∈ support a, sign (x i) := by
    intro x
    rw [support, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : a i = 0
    · simp [h]
    · rw [ite_eq_left h, sign_eqv, ← h1 i h, ← mul_assoc, sign_square, one_mul]
  have s2 : ∀ x : Fin m → Bool, ∑ i, b i * sign (e i == x i) =
      sign c * ∑ i ∈ support b, sign (x i) := by
    intro x
    rw [support, sum_filter, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : b i = 0
    · simp [h]
    · have hs : b i = sign c * sign (e i) := by rw [h2 i h, ← mul_assoc, sign_square, one_mul]
      rw [ite_eq_left h, sign_eqv, hs]
      linear_combination sign c * sign (x i) * sign_square (e i)
  have key : ∀ x : Fin m → Bool, Succeeds a (fun i => e i == x i) ∧ Succeeds b (fun i => e i == x i) ↔
      ((∑ i ∈ support a, sign (x i) = 1 ∨ ∑ i ∈ support a, sign (x i) = -1) ∧
        (∑ i ∈ support b, sign (x i) = 1 ∨ ∑ i ∈ support b, sign (x i) = -1)) := by
    intro x
    unfold Succeeds
    rw [s1, s2]
    refine and_congr_right fun _ => ?_
    cases c
    · simp only [sign, Bool.false_eq_true, ite_false, neg_mul, one_mul]
      constructor <;> rintro (h | h)
      · right; linarith
      · left; linarith
      · right; linarith
      · left; linarith
    · simp only [sign, ite_true, one_mul]
  have inv : ∀ x : Fin m → Bool, (fun i => e i == (e i == x i)) = x := by
    intro x
    funext i
    cases e i <;> cases x i <;> rfl
  rw [joint, FiniteMath.Verification.ExpansionTermsCounts.joint]
  congr 2
  symm
  refine card_nbij' (fun x i => e i == x i) (fun x i => e i == x i) ?_ ?_ ?_ ?_
  · intro x hx
    have := (mem_filter.mp (mem_coe.mp hx)).2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (key x).mpr this⟩)
  · intro x hx
    have := (mem_filter.mp (mem_coe.mp hx)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (key _).mp ?_⟩)
    rw [inv x]
    exact this
  · exact fun x _ => inv x
  · exact fun x _ => inv x

theorem formula {a b : Fin m → ℝ} (ha : Form a) (hb : Form b) (c : Bool)
    (hab : ∀ i ∈ support a ∩ support b, b i = sign c * a i) :
    let u := (support a).card
    let v := (support b).card
    let h := (support a ∩ support b).card
    joint a b = ∑ z ∈ Icc (-(h : ℤ)) h, D h z * T (u - h) z * T (v - h) z := by
  intro u v h
  rw [joint_support ha hb c hab]
  exact FiniteMath.Verification.ExpansionTermsCounts.joint_eq _ _

/-- The table with rational entries. -/
def table : ℕ → ℕ → List ℚ
  | 3, 3 => [9/16, 9/16, 5/8]
  | 3, 5 => [15/32, 15/32, 1/2, 9/16]
  | 3, 7 => [105/256, 105/256, 55/128, 15/32]
  | 5, 5 => [25/64, 25/64, 13/32, 7/16, 1/2]
  | 5, 7 => [175/512, 175/512, 45/128, 95/256, 13/32, 15/32]
  | 7, 7 => [1225/4096, 1225/4096, 625/2048, 325/1024, 173/512, 95/256, 55/128]
  | _, _ => []

theorem table_values : ∀ p ∈ lengths, ∀ h ∈ range (if p.1 = p.2 then p.1 else p.1 + 1),
    (table p.1 p.2)[h]? = some (FiniteMath.Verification.ExpansionTermsCounts.jointq p.1 p.2 h) := by
  decide +kernel

theorem entries_cast : ∀ p ∈ lengths, entries p.1 p.2 = (table p.1 p.2).map (Rat.cast (K := ℝ)) := by
  intro p hp
  simp only [lengths, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [entries, table]

theorem pairs {a b : Fin m → ℝ} (ha : Form a) (hb : Form b) (c : Bool)
    (hab : ∀ i ∈ support a ∩ support b, b i = sign c * a i) (hne : support a ≠ support b)
    (hl : ((support a).card, (support b).card) ∈ lengths) :
    (entries (support a).card (support b).card)[(support a ∩ support b).card]? =
      some (joint a b) := by
  rw [joint_support ha hb c hab, FiniteMath.Verification.ExpansionTermsCounts.joint_cast]
  generalize support a = A at *
  generalize support b = B at *
  have hle : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  have hlt : (A ∩ B).card < A.card ∨ A.card ≠ B.card := by
    rcases hle.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · have h2 : A ⊆ B := inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h1.ge)
      exact Or.inr (card_lt_card (h2.ssubset_of_ne hne)).ne
  have h := table_values _ hl (A ∩ B).card (by
    rw [mem_range]
    split <;> omega)
  rw [entries_cast _ hl, List.getElem?_map, h]
  rfl

theorem occurring (u v h : ℕ) (hl : (u, v) ∈ lengths) (hh : h < (entries u v).length) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), Form a ∧ Form b ∧ (∀ i ∈ support a ∩ support b, b i = a i) ∧
      support a ≠ support b ∧ (support a).card = u ∧ (support b).card = v ∧
      (support a ∩ support b).card = h := by
  have key : ∃ A B : Finset (Fin 14), A ≠ B ∧ A.card = u ∧ B.card = v ∧ (A ∩ B).card = h := by
    refine ⟨univ.filter fun i => i.val < u, univ.filter fun i => u - h ≤ i.val ∧ i.val < u - h + v, ?_⟩
    simp only [lengths, mem_insert, mem_singleton, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [entries, List.length_cons, List.length_nil] at hh <;> interval_cases h <;> decide
  obtain ⟨A, B, h1, h2, h3, h4⟩ := key
  have hs : ∀ A : Finset (Fin 14), support (fun i => if i ∈ A then (1:ℝ) else 0) = A := by
    intro A
    ext i
    simp [mem_support]
  refine ⟨14, fun i => if i ∈ A then 1 else 0, fun i => if i ∈ B then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split <;> simp
  · intro i; dsimp only; split <;> simp
  · intro i hi
    rw [hs, hs, mem_inter] at hi
    simp [hi.1, hi.2]
  · rw [hs, hs]
    exact ⟨h1, h2, h3, h4⟩

end FiniteMath.Boundary.Expansion.SuppMore
end
