module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Counting arrays of bits whose columns all satisfy one condition, and disjoint pairs of equal rows. -/

noncomputable section
namespace FiniteMath.LawPairs
open Finset
open scoped Classical Nat

variable {n k : ℕ}

abbrev Bits (n : ℕ) := Fin n → Fin n → Bool

/-- Arrays whose columns all satisfy `P`. -/
def allColumns (P : (Fin n → Bool) → Prop) (X : Bits n) : Prop := ∀ j, P fun i => X i j

theorem card_allColumns (P : (Fin n → Bool) → Prop) :
    #{X : Bits n | allColumns P X} = #{c : Fin n → Bool | P c} ^ n := by
  have h : #{X : Bits n | allColumns P X} =
      #(Fintype.piFinset fun _ : Fin n => ({c : Fin n → Bool | P c} : Finset (Fin n → Bool))) := by
    refine card_bij' (fun X _ => fun j i => X i j) (fun Y _ => fun i j => Y j i) ?_ ?_ ?_ ?_
    · intro X hX
      exact Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2 j⟩
    · intro Y hY
      exact mem_filter.2 ⟨mem_univ _, fun j => (mem_filter.1 (Fintype.mem_piFinset.1 hY j)).2⟩
    · intros; rfl
    · intros; rfl
  rw [h, Fintype.card_piFinset]
  simp

/-- If the values outside `D` determine a solution, there are at most `2^(n-|D|)` solutions. -/
theorem card_determined (P : (Fin n → Bool) → Prop) (D : Finset (Fin n))
    (h : ∀ c c', P c → P c' → (∀ i ∉ D, c i = c' i) → c = c') :
    #{c : Fin n → Bool | P c} ≤ 2 ^ (n - #D) := by
  have hc : Fintype.card ({i : Fin n // i ∉ D} → Bool) = 2 ^ (n - #D) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  rw [← hc, ← Finset.card_univ]
  refine card_le_card_of_injOn (fun c i => c i.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro c hc c' hc' he
  refine h c c' (by simpa using hc) (by simpa using hc') fun i hi => ?_
  exact congrFun he ⟨i, hi⟩

theorem card_columns_le (P : (Fin n → Bool) → Prop) (D : Finset (Fin n))
    (h : ∀ c c', P c → P c' → (∀ i ∉ D, c i = c' i) → c = c') :
    (#{X : Bits n | allColumns P X} : ℝ) ≤ 2 ^ (n * n) * (1 / 2) ^ (#D * n) := by
  have hD : #D ≤ n := by simpa using D.card_le_univ
  have h1 : (#{X : Bits n | allColumns P X} : ℝ) ≤ ((2 : ℝ) ^ (n - #D)) ^ n := by
    rw [card_allColumns]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_determined P D h) n
  refine h1.trans (le_of_eq ?_)
  have h2 : (2 : ℝ) ^ (n * n) = (2 ^ (n - #D)) ^ n * 2 ^ (#D * n) := by
    rw [← pow_mul, ← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hD]
  rw [h2, mul_assoc, ← mul_pow]
  norm_num

/-! ## Labelled disjoint pairs -/

abbrev Label (n k : ℕ) := Fin k × Bool ↪ Fin n

def good (e : Label n k) (c : Fin n → Bool) : Prop := ∀ i, c (e (i, false)) = c (e (i, true))

def ends (e : Label n k) : Finset (Fin n) := univ.image fun i => e (i, true)

theorem card_ends (e : Label n k) : #(ends e) = k := by
  rw [ends, card_image_of_injective _ fun i j h => (Prod.ext_iff.1 (e.injective h)).1]
  simp

theorem start_not_end (e : Label n k) (i : Fin k) : e (i, false) ∉ ends e := by
  simp [ends]

/-- The first element of the pair of `x`, or `x` itself when it is in no pair. -/
def rep (e : Label n k) (x : Fin n) : Fin n :=
  if h : ∃ i, e (i, true) = x then e (h.choose, false) else x

theorem rep_end (e : Label n k) (i : Fin k) : rep e (e (i, true)) = e (i, false) := by
  have h : ∃ j, e (j, true) = e (i, true) := ⟨i, rfl⟩
  have h' : h.choose = i := (Prod.ext_iff.1 (e.injective h.choose_spec)).1
  rw [rep, dite_eq_left h, h']

theorem rep_other (e : Label n k) {x : Fin n} (h : x ∉ ends e) : rep e x = x := by
  rw [rep, dite_eq_right]
  simpa [ends] using h

theorem rep_not_end (e : Label n k) (x : Fin n) : rep e x ∉ ends e := by
  by_cases h : x ∈ ends e
  · obtain ⟨i, -, rfl⟩ := mem_image.1 h
    rw [rep_end]
    exact start_not_end e i
  · rwa [rep_other e h]

theorem good_rep {e : Label n k} {c : Fin n → Bool} (h : good e c) (x : Fin n) :
    c (rep e x) = c x := by
  by_cases hx : x ∈ ends e
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [rep_end]
    exact h i
  · rw [rep_other e hx]

theorem card_good (e : Label n k) : #{c : Fin n → Bool | good e c} = 2 ^ (n - k) := by
  have hc : Fintype.card ({i : Fin n // i ∉ ends e} → Bool) = 2 ^ (n - k) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, card_ends]
  rw [← hc, ← Finset.card_univ]
  refine card_bij' (fun c _ => fun i => c i.1)
    (fun f _ => fun x => f ⟨rep e x, rep_not_end e x⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro f _
    refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
    simp only [rep_end, rep_other e (start_not_end e i)]
  · intro c hc
    funext x
    exact good_rep (mem_filter.1 hc).2 x
  · intro f _
    funext x
    simp only [rep_other e x.2]

def paired (e : Label n k) (X : Bits n) : Prop := allColumns (good e) X

theorem size_le (e : Label n k) : k ≤ n := by
  rw [← card_ends e]
  simpa using (ends e).card_le_univ

theorem card_paired (e : Label n k) :
    (#{X : Bits n | paired e X} : ℝ) = 2 ^ (n * n) * (1 / 2) ^ (k * n) := by
  have hk : k ≤ n := size_le e
  have h1 : #{X : Bits n | paired e X} = (2 ^ (n - k)) ^ n := by
    rw [← card_good e]
    exact card_allColumns (good e)
  have h2 : (2 : ℝ) ^ (n * n) = (2 ^ (n - k)) ^ n * 2 ^ (k * n) := by
    rw [← pow_mul, ← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hk]
  rw [h1, h2, mul_assoc, ← mul_pow]
  norm_num

/-! ## Relabelling a set of pairs -/

abbrev Relabel (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool)

def relabel (g : Relabel k) (e : Label n k) : Label n k where
  toFun p := e (g.1 p.1, xor p.2 (g.2 p.1))
  inj' := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have h' := e.injective h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
    obtain ⟨rfl, h2⟩ := h'
    simp_all

theorem relabel_injective (e : Label n k) : Function.Injective fun g : Relabel k => relabel g e := by
  rintro ⟨p, s⟩ ⟨q, t⟩ h
  have h' (i : Fin k) (b : Bool) : p i = q i ∧ xor b (s i) = xor b (t i) := by
    have := e.injective (DFunLike.congr_fun h (i, b))
    simpa using this
  refine Prod.ext (Equiv.ext fun i => (h' i false).1) (funext fun i => ?_)
  simpa using (h' i false).2

theorem card_relabel : Fintype.card (Relabel k) = 2 ^ k * k ! := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun]
  simp [mul_comm]

theorem good_relabel (g : Relabel k) {e : Label n k} {c : Fin n → Bool} (h : good e c) :
    good (relabel g e) c := by
  intro i
  have := h (g.1 i)
  cases hs : g.2 i <;> simp [relabel, hs, this]

/-- Two labels that are not relabellings of each other: some pair of the second is no pair of the first. -/
theorem exists_new_pair {e f : Label n k} (h : ∀ g, relabel g e ≠ f) :
    ∃ i, ∀ j b, ¬(f (i, false) = e (j, b) ∧ f (i, true) = e (j, !b)) := by
  by_contra! hc
  choose p b hp using hc
  have hinj : Function.Injective p := by
    intro i j hij
    by_cases hb : b i = b j
    · have : f (i, false) = f (j, false) := by rw [(hp i).1, (hp j).1, hij, hb]
      simpa using f.injective this
    · have hb' : b i = !(b j) := by cases h1 : b i <;> cases h2 : b j <;> simp_all
      have : f (i, false) = f (j, true) := by rw [(hp i).1, (hp j).2, hij, hb']
      simpa using f.injective this
  refine h (Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj), b) ?_
  ext ⟨i, c⟩
  cases c
  · simpa [relabel] using congrArg Fin.val (hp i).1.symm
  · simpa [relabel] using congrArg Fin.val (hp i).2.symm

/-- Two different sets of pairs lose at least one more dimension. -/
theorem card_two {e f : Label n k} (h : ∀ g, relabel g e ≠ f) :
    (#{X : Bits n | paired e X ∧ paired f X} : ℝ) ≤ 2 ^ (n * n) * (1 / 2) ^ ((k + 1) * n) := by
  obtain ⟨i, hi⟩ := exists_new_pair h
  set a := f (i, false) with ha
  set b := f (i, true) with hb
  have hab : a ≠ b := by simp [ha, hb]
  have hrep : rep e a ≠ rep e b := by
    intro he
    by_cases h1 : a ∈ ends e <;> by_cases h2 : b ∈ ends e
    · obtain ⟨p, -, hp⟩ := mem_image.1 h1
      obtain ⟨q, -, hq⟩ := mem_image.1 h2
      rw [← hp, ← hq, rep_end, rep_end] at he
      have : p = q := by simpa using e.injective he
      exact hab (by rw [← hp, ← hq, this])
    · obtain ⟨p, -, hp⟩ := mem_image.1 h1
      rw [rep_other e h2, ← hp, rep_end] at he
      exact hi p true ⟨hp.symm, he.symm⟩
    · obtain ⟨q, -, hq⟩ := mem_image.1 h2
      rw [rep_other e h1, ← hq, rep_end] at he
      exact hi q false ⟨he, hq.symm⟩
    · rw [rep_other e h1, rep_other e h2] at he
      exact hab he
  let D := insert (rep e a) (ends e)
  have hD : #D = k + 1 := by
    rw [card_insert_of_notMem (rep_not_end e a), card_ends]
  have hcol := card_columns_le (fun c => good e c ∧ good f c) D (by
    intro c c' hc hc' hag
    have hb1 : c (rep e b) = c' (rep e b) := hag _ (by
      simp only [D, mem_insert, not_or]
      exact ⟨hrep.symm, rep_not_end e b⟩)
    have ha1 : c (rep e a) = c' (rep e a) := by
      rw [good_rep hc.1, good_rep hc'.1, ha, hc.2 i, hc'.2 i, ← hb, ← good_rep hc.1,
        ← good_rep hc'.1, hb1]
    funext x
    rw [← good_rep hc.1 x, ← good_rep hc'.1 x]
    by_cases hx : rep e x = rep e a
    · rw [hx, ha1]
    · exact hag _ (by simp only [D, mem_insert, not_or]; exact ⟨hx, rep_not_end e x⟩))
  rw [hD] at hcol
  refine le_trans (le_of_eq ?_) hcol
  congr 2
  refine filter_congr fun X _ => ?_
  simp only [paired, allColumns, forall_and]

theorem card_label : Fintype.card (Label n k) = n.descFactorial (2 * k) := by
  rw [Fintype.card_embedding_eq]
  simp [mul_comm]

/-! ## The union -/

def some_paired (k : ℕ) (X : Bits n) : Prop := ∃ e : Label n k, paired e X

/-- The number of labels, up to a sum over two different sets of pairs, is the number of
relabellings times the indicator of the union. -/
theorem union_bounds (k n : ℕ) :
    ((2 ^ k * k ! : ℕ) : ℝ) * #{X : Bits n | some_paired k X} ≤
        n.descFactorial (2 * k) * (2 ^ (n * n) * (1 / 2) ^ (k * n)) ∧
    (n.descFactorial (2 * k) : ℝ) * (2 ^ (n * n) * (1 / 2) ^ (k * n)) -
        (n.descFactorial (2 * k) : ℝ) ^ 3 * (2 ^ (n * n) * (1 / 2) ^ ((k + 1) * n)) ≤
      ((2 ^ k * k ! : ℕ) : ℝ) * #{X : Bits n | some_paired k X} := by
  set L := n.descFactorial (2 * k) with hL
  let N : Bits n → ℕ := fun X => #{e : Label n k | paired e X}
  let two : Label n k → Label n k → Prop := fun e f => ∀ g, relabel g e ≠ f
  let B : Bits n → ℕ := fun X => #{p : Label n k × Label n k | two p.1 p.2 ∧ paired p.1 X ∧ paired p.2 X}
  have hsum : ∑ X, (N X : ℝ) = L * (2 ^ (n * n) * (1 / 2) ^ (k * n)) := by
    have : ∑ X, (N X : ℝ) = ∑ e : Label n k, (#{X : Bits n | paired e X} : ℝ) := by
      simp only [N, card_filter]
      push_cast
      exact sum_comm
    rw [this]
    simp_rw [card_paired]
    rw [sum_const, card_univ, card_label, nsmul_eq_mul]
  have hBsum : ∑ X, (B X : ℝ) ≤ (L : ℝ) ^ 2 * (2 ^ (n * n) * (1 / 2) ^ ((k + 1) * n)) := by
    have : ∑ X, (B X : ℝ) = ∑ p : Label n k × Label n k,
        (#{X : Bits n | two p.1 p.2 ∧ paired p.1 X ∧ paired p.2 X} : ℝ) := by
      simp only [B, card_filter]
      push_cast
      exact sum_comm
    rw [this]
    calc _ ≤ ∑ _p : Label n k × Label n k, ((2 : ℝ) ^ (n * n) * (1 / 2) ^ ((k + 1) * n)) := by
          refine sum_le_sum fun p _ => ?_
          by_cases h : two p.1 p.2
          · simpa only [h, true_and] using card_two h
          · simp only [h, false_and, filter_false, card_empty, Nat.cast_zero]
            positivity
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_prod, card_label, nsmul_eq_mul]
          push_cast
          ring
  have hU : ((2 ^ k * k ! : ℕ) : ℝ) * #{X : Bits n | some_paired k X} =
      ∑ X : Bits n, if some_paired k X then ((2 ^ k * k ! : ℕ) : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hlow (X : Bits n) : (if some_paired k X then ((2 ^ k * k ! : ℕ) : ℝ) else 0) ≤ N X := by
    split_ifs with h
    · obtain ⟨e, he⟩ := h
      rw [← card_relabel, ← Finset.card_univ]
      refine Nat.cast_le.2 (card_le_card_of_injOn (fun g => relabel g e) ?_
        (relabel_injective e).injOn)
      intro g _
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      exact fun j => good_relabel g (he j)
    · positivity
  have hNL (X : Bits n) : N X ≤ L := by
    rw [hL, ← card_label, ← Finset.card_univ]
    exact card_le_card (filter_subset _ _)
  have hhigh (X : Bits n) :
      (N X : ℝ) ≤ (if some_paired k X then ((2 ^ k * k ! : ℕ) : ℝ) else 0) + L * B X := by
    by_cases h : ∃ e : Label n k, paired e X
    · have h' : some_paired k X := h
      rw [ite_eq_left h']
      obtain ⟨e, he⟩ := h
      by_cases h2 : ∃ f, paired f X ∧ two e f
      · obtain ⟨f, hf, htwo⟩ := h2
        have hB : 1 ≤ B X := card_pos.2 ⟨(e, f), by simp [htwo, he, hf]⟩
        have : (N X : ℝ) ≤ L * B X := by
          exact_mod_cast (hNL X).trans (Nat.le_mul_of_pos_right _ hB)
        have : (0 : ℝ) ≤ ((2 ^ k * k ! : ℕ) : ℝ) := by positivity
        linarith
      · have : N X ≤ 2 ^ k * k ! := by
          rw [← card_relabel, ← Finset.card_univ]
          refine card_le_card_of_surjOn (fun g => relabel g e) ?_
          intro f hf
          have hf' : paired f X := by simpa using hf
          by_contra hno
          refine h2 ⟨f, hf', fun g hg => hno ⟨g, by simp, hg⟩⟩
        have : (N X : ℝ) ≤ ((2 ^ k * k ! : ℕ) : ℝ) := by exact_mod_cast this
        have : (0 : ℝ) ≤ L * B X := by positivity
        linarith
    · have : N X = 0 := by
        simp only [N, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
        exact fun e he => h ⟨e, he⟩
      rw [this]
      have : (0 : ℝ) ≤ if some_paired k X then ((2 ^ k * k ! : ℕ) : ℝ) else 0 := by
        split_ifs <;> positivity
      push_cast
      positivity
  constructor
  · rw [hU, ← hsum]
    exact sum_le_sum fun X _ => hlow X
  · have h1 := sum_le_sum fun X (_ : X ∈ (univ : Finset (Bits n))) => hhigh X
    rw [sum_add_distrib, ← hU, ← mul_sum, hsum] at h1
    have h2 := mul_le_mul_of_nonneg_left hBsum (by positivity : (0 : ℝ) ≤ L)
    have h3 : (L : ℝ) * ((L : ℝ) ^ 2 * (2 ^ (n * n) * (1 / 2) ^ ((k + 1) * n))) =
        (L : ℝ) ^ 3 * (2 ^ (n * n) * (1 / 2) ^ ((k + 1) * n)) := by ring
    linarith

end FiniteMath.LawPairs
