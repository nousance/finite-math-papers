module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Two sign products with few errors agree off the bad lines. Counts of products of lists. -/

noncomputable section
namespace BallsSigns
open Finset
open scoped Classical

def Sgn (x : ℝ) : Prop := x = 1 ∨ x = -1

theorem Sgn.sq {x : ℝ} (h : Sgn x) : x * x = 1 := by rcases h with rfl | rfl <;> norm_num
theorem Sgn.ne_zero {x : ℝ} (h : Sgn x) : x ≠ 0 := by rcases h with rfl | rfl <;> norm_num
theorem Sgn.neg {x : ℝ} (h : Sgn x) : Sgn (-x) := by rcases h with rfl | rfl <;> simp [Sgn]
theorem Sgn.mul {x y : ℝ} (h : Sgn x) (h' : Sgn y) : Sgn (x * y) := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Sgn]
theorem Sgn.of_ne {x y : ℝ} (h : Sgn x) (h' : Sgn y) (ne : x ≠ y) : x = -y := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp_all

variable {n : ℕ}

/-- Disagreements of the product of two sign lists with S. -/
def dis (S : Fin n → Fin n → ℝ) (σ τ : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  {p | σ p.1 * τ p.2 ≠ S p.1 p.2}
def disRow (S : Fin n → Fin n → ℝ) (σ τ : Fin n → ℝ) (i : Fin n) : Finset (Fin n) := {j | σ i * τ j ≠ S i j}
def disCol (S : Fin n → Fin n → ℝ) (σ τ : Fin n → ℝ) (j : Fin n) : Finset (Fin n) := {i | σ i * τ j ≠ S i j}

theorem agree_line {S : Fin n → Fin n → ℝ} (hS : ∀ i j, Sgn (S i j)) {σ τ σ₀ τ₀ : Fin n → ℝ}
    (hσ : ∀ i, Sgn (σ i)) (hτ : ∀ i, Sgn (τ i)) (hσ₀ : ∀ i, Sgn (σ₀ i)) (hτ₀ : ∀ i, Sgn (τ₀ i))
    (row : ∀ i, 2 * #(disRow S σ₀ τ₀ i) ≤ n) (i : Fin n) (hi : σ i ≠ σ₀ i)
    (few : 4 * #{j | τ j ≠ τ₀ j} ≤ n) : n ≤ 32 * #(disRow S σ τ i) := by
  have cover : (univ : Finset (Fin n)) ⊆ disRow S σ₀ τ₀ i ∪ (disRow S σ τ i ∪ ({j | τ j ≠ τ₀ j} : Finset (Fin n))) := by
    intro j _
    simp only [disRow, mem_union, mem_filter, mem_univ, true_and]
    by_cases h : τ j = τ₀ j
    · by_cases h' : σ₀ i * τ₀ j = S i j
      · right; left
        rw [(hσ i).of_ne (hσ₀ i) hi, h, ← h']
        rcases hσ₀ i with e | e <;> rcases hτ₀ j with f | f <;> rw [e, f] <;> norm_num
      · exact .inl h'
    · exact .inr (.inr h)
  have h1 := card_le_card cover
  have h2 := card_union_le (disRow S σ₀ τ₀ i) (disRow S σ τ i ∪ ({j | τ j ≠ τ₀ j} : Finset (Fin n)))
  have h3 := card_union_le (disRow S σ τ i) ({j | τ j ≠ τ₀ j} : Finset (Fin n))
  have h4 := row i
  rw [card_univ, Fintype.card_fin] at h1
  omega

theorem agree_core {S : Fin n → Fin n → ℝ} (hS : ∀ i j, Sgn (S i j)) {σ τ σ₀ τ₀ : Fin n → ℝ}
    (hσ : ∀ i, Sgn (σ i)) (hτ : ∀ i, Sgn (τ i)) (hσ₀ : ∀ i, Sgn (σ₀ i)) (hτ₀ : ∀ i, Sgn (τ₀ i))
    (row : ∀ i, 2 * #(disRow S σ₀ τ₀ i) ≤ n) (col : ∀ j, 2 * #(disCol S σ₀ τ₀ j) ≤ n)
    (min : #(dis S σ₀ τ₀) ≤ #(dis S σ τ)) (few : 16 * #(dis S σ τ) ≤ n * n)
    (half : 2 * #{i | σ i ≠ σ₀ i} ≤ n) :
    (∀ i, σ i ≠ σ₀ i → n ≤ 32 * #(disRow S σ τ i)) ∧ (∀ j, τ j ≠ τ₀ j → n ≤ 32 * #(disCol S σ τ j)) := by
  set P : Finset (Fin n) := {i | σ i ≠ σ₀ i} with hP
  set Q : Finset (Fin n) := {j | τ j ≠ τ₀ j} with hQ
  have cells : P ×ˢ Qᶜ ∪ Pᶜ ×ˢ Q ⊆ dis S σ τ ∪ dis S σ₀ τ₀ := by
    rintro ⟨i, j⟩ h
    simp only [mem_union, mem_product, mem_compl, hP, hQ, mem_filter, mem_univ, true_and, not_not, dis] at h ⊢
    by_contra c
    push Not at c
    have e : σ i * τ j = σ₀ i * τ₀ j := c.1.trans c.2.symm
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b] at e; exact a (mul_right_cancel₀ (hτ₀ j).ne_zero e)
    · rw [a] at e; exact b (mul_left_cancel₀ (hσ₀ i).ne_zero e)
  have disj : Disjoint (P ×ˢ Qᶜ) (Pᶜ ×ˢ Q) := by
    rw [disjoint_left]; rintro ⟨i, j⟩ h h'
    simp only [mem_product, mem_compl] at h h'; exact h'.1 h.1
  have h1 := (card_le_card cells).trans (card_union_le _ _)
  rw [card_union_of_disjoint disj, card_product, card_product, card_compl, card_compl, Fintype.card_fin] at h1
  have pn : #P ≤ n := by simpa using card_le_univ P
  have qn : #Q ≤ n := by simpa using card_le_univ Q
  obtain ⟨p', hp'⟩ := Nat.exists_eq_add_of_le pn
  obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le qn
  have hp2 : n - #P = p' := by omega
  have hq2 : n - #Q = q' := by omega
  rw [hp2, hq2] at h1
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  have key : 8 * (#P * q' + p' * #Q) ≤ n * n := by omega
  have hq : 4 * #Q ≤ n := by
    by_contra c; push Not at c
    nlinarith [Nat.zero_le (#P * q'), mul_le_mul_right (show n ≤ 2 * p' by omega) #Q]
  have hp : 4 * #P ≤ n := by
    by_contra c; push Not at c
    nlinarith [Nat.zero_le (p' * #Q), Nat.mul_le_mul_left #P (show 3 * n ≤ 4 * q' by omega)]
  refine ⟨fun i hi => agree_line hS hσ hτ hσ₀ hτ₀ row i hi hq, fun j hj => ?_⟩
  have := agree_line (S := fun j i => S i j) (fun j i => hS i j) hτ hσ hτ₀ hσ₀
    (by intro j; simpa only [disRow, disCol, mul_comm] using col j) j hj hp
  simpa only [disRow, disCol, mul_comm] using this

theorem agree {S : Fin n → Fin n → ℝ} (hS : ∀ i j, Sgn (S i j)) {σ τ σ₀ τ₀ : Fin n → ℝ}
    (hσ : ∀ i, Sgn (σ i)) (hτ : ∀ i, Sgn (τ i)) (hσ₀ : ∀ i, Sgn (σ₀ i)) (hτ₀ : ∀ i, Sgn (τ₀ i))
    (row : ∀ i, 2 * #(disRow S σ₀ τ₀ i) ≤ n) (col : ∀ j, 2 * #(disCol S σ₀ τ₀ j) ≤ n)
    (min : #(dis S σ₀ τ₀) ≤ #(dis S σ τ)) (few : 16 * #(dis S σ τ) ≤ n * n) (i j : Fin n)
    (hi : 32 * #(disRow S σ τ i) < n) (hj : 32 * #(disCol S σ τ j) < n) :
    σ i * τ j = σ₀ i * τ₀ j := by
  by_cases half : 2 * #{i | σ i ≠ σ₀ i} ≤ n
  · obtain ⟨a, b⟩ := agree_core hS hσ hτ hσ₀ hτ₀ row col min few half
    have ea : σ i = σ₀ i := by by_contra c; exact absurd (a i c) (by omega)
    have eb : τ j = τ₀ j := by by_contra c; exact absurd (b j c) (by omega)
    rw [ea, eb]
  · have flip : 2 * #{i | σ i ≠ -σ₀ i} ≤ n := by
      have e : ({i | σ i ≠ -σ₀ i} : Finset (Fin n)) ⊆ ({i | σ i ≠ σ₀ i} : Finset (Fin n))ᶜ := by
        intro i; simp only [mem_filter, mem_univ, true_and, mem_compl, not_not]
        intro h; by_contra c; exact h ((hσ i).of_ne (hσ₀ i) c)
      have := card_le_card e
      rw [card_compl, Fintype.card_fin] at this; omega
    obtain ⟨a, b⟩ := agree_core (σ₀ := fun i => -σ₀ i) (τ₀ := fun i => -τ₀ i) hS hσ hτ
      (fun i => (hσ₀ i).neg) (fun i => (hτ₀ i).neg)
      (by simpa only [disRow, neg_mul_neg] using row) (by simpa only [disCol, neg_mul_neg] using col)
      (by simpa only [dis, neg_mul_neg] using min) few flip
    have ea : σ i = -σ₀ i := by by_contra c; exact absurd (a i c) (by omega)
    have eb : τ j = -τ₀ j := by by_contra c; exact absurd (b j c) (by omega)
    rw [ea, eb, neg_mul_neg]

/-- Few bad rows give few disagreements. -/
theorem few_dis {S : Fin n → Fin n → ℝ} {σ τ : Fin n → ℝ}
    (few : 32 * #{i | n ≤ 32 * #(disRow S σ τ i)} < n) : 16 * #(dis S σ τ) ≤ n * n := by
  set Z : Finset (Fin n) := {i | n ≤ 32 * #(disRow S σ τ i)} with hZ
  have e : #(dis S σ τ) = ∑ i, #(disRow S σ τ i) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
    refine sum_congr rfl fun i _ => ?_
    refine card_nbij' Prod.snd (fun j => (i, j)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp only [dis, disRow, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
      rw [← h.2]; exact h.1
    · intro b h; simp only [dis, disRow, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
      exact ⟨h, trivial⟩
    · rintro ⟨a, b⟩ h; simp only [dis, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
      rw [← h.2]
    · intro b _; rfl
  have bound : ∀ i, 32 * #(disRow S σ τ i) ≤ n + if i ∈ Z then 32 * n else 0 := by
    intro i; split_ifs with h
    · have : #(disRow S σ τ i) ≤ n := by simpa using card_le_univ (disRow S σ τ i)
      omega
    · simp only [hZ, mem_filter, mem_univ, true_and] at h; omega
  have h := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => bound i
  rw [← mul_sum, ← e, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_mem, univ_inter, sum_const,
    smul_eq_mul, smul_eq_mul] at h
  nlinarith

variable {V : Type}

/-- A product of lists of length at most a, with shorter lists on M. -/
theorem pi_card (F : Fin n → Finset V) {a K m : ℕ} (ha : 1 ≤ a) (haK : a ≤ K) (le : ∀ i, #(F i) ≤ a)
    (M : Finset (Fin n)) (lt : ∀ i ∈ M, #(F i) < a) (hm : m ≤ #M) :
    ∏ i, (#(F i) : ℝ) ≤ (a : ℝ) ^ n * (1 - 1 / (K : ℝ)) ^ m := by
  have a0 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have K0 : (a : ℝ) ≤ K := by exact_mod_cast haK
  have r0 : 0 ≤ 1 - 1 / (a : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact a0
  have rq : 1 - 1 / (a : ℝ) ≤ 1 - 1 / (K : ℝ) := by
    have := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < a) K0; linarith
  have q1 : 1 - 1 / (K : ℝ) ≤ 1 := by linarith [show 0 ≤ 1 / (K : ℝ) by positivity]
  calc ∏ i, (#(F i) : ℝ) ≤ ∏ i, ((a : ℝ) * if i ∈ M then 1 - 1 / (a : ℝ) else 1) := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        intro i _; split_ifs with h
        · have h1 : (#(F i) : ℝ) + 1 ≤ a := by exact_mod_cast lt i h
          have h2 : (a : ℝ) * (1 - 1 / a) = a - 1 := by
            rw [mul_sub, mul_one_div_cancel (by linarith), mul_one]
          rw [h2]; linarith
        · rw [mul_one]; exact_mod_cast le i
    _ = (a : ℝ) ^ n * (1 - 1 / (a : ℝ)) ^ #M := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem, univ_inter, prod_const]
    _ ≤ (a : ℝ) ^ n * (1 - 1 / (K : ℝ)) ^ #M := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (r0.trans rq) q1 hm) (by positivity)

/-- Choose the first list, then the second. -/
theorem count_pair {X Y : Type} (T : Finset (X × (Fin n → Y))) (L : Finset X) (first : ∀ p ∈ T, p.1 ∈ L)
    (F : X → Fin n → Finset Y) (second : ∀ p ∈ T, ∀ j, p.2 j ∈ F p.1 j) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ p ∈ T, ∏ j, (#(F p.1 j) : ℝ) ≤ c) : (#T : ℝ) ≤ #L * c := by
  have e := card_eq_sum_card_fiberwise (s := T) (f := Prod.fst) (t := L) first
  rw [e]; push_cast
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  rcases (T.filter (fun p => p.1 = x)).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h]; simpa using hc
  · obtain ⟨hq, rfl⟩ := mem_filter.mp hp
    refine le_trans ?_ (bound p hq)
    have : #(T.filter (fun p' => p'.1 = p.1)) ≤ #(Fintype.piFinset (F p.1)) := by
      apply card_le_card_of_injOn Prod.snd
      · intro p' h; obtain ⟨h, h'⟩ := mem_filter.mp h
        rw [mem_coe, Fintype.mem_piFinset]; intro j; rw [← h']; exact second p' h j
      · intro p' h p'' h' eq
        exact Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm) eq
    rw [Fintype.card_piFinset] at this
    exact_mod_cast this

end BallsSigns
