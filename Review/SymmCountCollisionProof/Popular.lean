module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # A dense graph has a large vertex set joined by many paths of length two -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {α : Type}

/-- In a symmetric relation on `A` with at least `|A|²/K` pairs there is a set `B` of size
at least `|A|/(4K)` such that any two members have at least `|A|/(4K)` common partners, each
joined to both by at least `|A|/(32K²)` paths of length two. -/
theorem path_set (A : Finset α) (hA : A.Nonempty) (E : α → α → Prop) (K : ℝ) (hK : 1 ≤ K)
    (hE : (A.card:ℝ)^2 / K ≤ (((A ×ˢ A).filter fun p => E p.1 p.2).card : ℝ)) :
    ∃ B ⊆ A, (A.card:ℝ) / (4*K) ≤ B.card ∧ ∀ a ∈ B, ∀ a' ∈ B,
      (A.card:ℝ) / (4*K) ≤ ((A.filter fun c =>
        (A.card:ℝ)/(32*K^2) ≤ ((A.filter fun b => E a b ∧ E c b).card : ℝ) ∧
        (A.card:ℝ)/(32*K^2) ≤ ((A.filter fun b => E a' b ∧ E c b).card : ℝ)).card : ℝ) := by
  set n : ℝ := (A.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hA.card_pos
  let N : α → Finset α := fun b => A.filter fun a => E a b
  let bad : α → α → Prop := fun a a' => ((A.filter fun b => E a b ∧ E a' b).card : ℝ) < n/(32*K^2)
  let D : α → Finset (α × α) := fun b => (N b ×ˢ N b).filter fun p => bad p.1 p.2
  have s1 : n^2/K ≤ ∑ b ∈ A, ((N b).card : ℝ) := by
    refine hE.trans (le_of_eq ?_)
    rw [card_filter, sum_product_right]
    push_cast
    refine sum_congr rfl fun b _ => ?_
    simp only [N, card_filter]; push_cast; rfl
  have s2 : n^3/K^2 ≤ ∑ b ∈ A, ((N b).card : ℝ)^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := A) (f := fun b => ((N b).card : ℝ))
    have h1 : (n^2/K)^2 ≤ (∑ b ∈ A, ((N b).card : ℝ))^2 := by gcongr
    have h2 := h1.trans h
    rw [← hn] at h2
    have h3 : n * (n^3/K^2) ≤ n * ∑ b ∈ A, ((N b).card : ℝ)^2 := by
      refine le_trans (le_of_eq ?_) h2; field_simp
    exact le_of_mul_le_mul_left h3 hn0
  have s3 : ∑ b ∈ A, ((D b).card : ℝ) ≤ n^3/(32*K^2) := by
    have e : ∑ b ∈ A, ((D b).card : ℝ) = ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2),
        ((A.filter fun b => E p.1 b ∧ E p.2 b).card : ℝ) := by
      have h1 : ∀ b, ((D b).card : ℝ) = ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2),
          if E p.1 b ∧ E p.2 b then (1:ℝ) else 0 := by
        intro b
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext p
        simp only [D, N, mem_filter, mem_product]; tauto
      simp only [h1]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [card_filter]; push_cast; rfl
    rw [e]
    calc _ ≤ ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), n/(32*K^2) :=
          sum_le_sum fun p hp => (mem_filter.1 hp).2.le
      _ = ((A ×ˢ A).filter (fun p => bad p.1 p.2)).card * (n/(32*K^2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ n^2 * (n/(32*K^2)) := by
          gcongr
          have : ((A ×ˢ A).filter (fun p => bad p.1 p.2)).card ≤ A.card * A.card := by
            rw [← card_product]; exact card_filter_le _ _
          have h' : (((A ×ˢ A).filter (fun p => bad p.1 p.2)).card : ℝ) ≤ (A.card : ℝ) * A.card := by
            exact_mod_cast this
          exact h'.trans (le_of_eq (by rw [hn, sq]))
      _ = _ := by ring
  obtain ⟨b, hb, h⟩ : ∃ b ∈ A, n^2/(2*K^2) ≤ ((N b).card:ℝ)^2 - 16 * (D b).card := by
    refine exists_le_of_sum_le hA ?_
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hn]
    have : n * (n^2/(2*K^2)) = n^3/K^2 - 16 * (n^3/(32*K^2)) := by field_simp; ring
    rw [this]
    linarith
  set m : ℝ := ((N b).card : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hD0 : (0:ℝ) ≤ (D b).card := by positivity
  have hmn : n/(2*K) ≤ m := by
    refine (sq_le_sq₀ (by positivity) hm0).1 ?_
    have : (n/(2*K))^2 ≤ n^2/(2*K^2) := by
      rw [div_pow]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  have hmp : 0 < m := lt_of_lt_of_le (by positivity) hmn
  have hDm : ((D b).card : ℝ) ≤ m^2/16 := by
    have : 0 ≤ n^2/(2*K^2) := by positivity
    linarith
  let B := (N b).filter fun a => (((N b).filter fun a' => bad a a').card : ℝ) ≤ m/4
  have hsplit : (B.card : ℝ) + ((N b).filter fun a => ¬ (((N b).filter fun a' => bad a a').card : ℝ)
      ≤ m/4).card = m := by
    rw [hm]; exact_mod_cast card_filter_add_card_filter_not (s := N b) _
  have hrest : (((N b).filter fun a => ¬ (((N b).filter fun a' => bad a a').card : ℝ)
      ≤ m/4).card : ℝ) ≤ m/4 := by
    set Z := (N b).filter fun a => ¬ (((N b).filter fun a' => bad a a').card : ℝ) ≤ m/4
    have h1 : (Z.card : ℝ) * (m/4) ≤ (D b).card := by
      have e : ((D b).card : ℝ) = ∑ a ∈ N b, (((N b).filter fun a' => bad a a').card : ℝ) := by
        simp only [D]
        rw [card_filter, sum_product]
        push_cast
        refine sum_congr rfl fun a _ => ?_
        rw [card_filter]; push_cast; rfl
      rw [e, ← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun a ha => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
      exact (not_le.1 (mem_filter.1 ha).2).le
    by_contra hcon
    have : m/4 * (m/4) < Z.card * (m/4) := by
      have := not_le.1 hcon; gcongr
    nlinarith
  have hsub : n/(4*K) ≤ m/2 := by
    have : n/(4*K) = (n/(2*K))/2 := by ring
    rw [this]; linarith
  refine ⟨B, (filter_subset _ _).trans (filter_subset _ _), by linarith, fun a ha a' ha' => ?_⟩
  have h1 := (mem_filter.1 ha).2
  have h2 := (mem_filter.1 ha').2
  have hu : (N b).card ≤ ((N b).filter fun c => bad a c).card + ((N b).filter fun c => bad a' c).card +
      ((A.filter fun c => n/(32*K^2) ≤ ((A.filter fun b => E a b ∧ E c b).card : ℝ) ∧
        n/(32*K^2) ≤ ((A.filter fun b => E a' b ∧ E c b).card : ℝ))).card := by
    refine le_trans (card_le_card fun c hc => ?_) ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_union, mem_filter, bad]
    have : c ∈ A := (mem_filter.1 hc).1
    by_cases q1 : ((A.filter fun b => E a b ∧ E c b).card : ℝ) < n/(32*K^2)
    · exact Or.inl (Or.inl ⟨hc, q1⟩)
    by_cases q2 : ((A.filter fun b => E a' b ∧ E c b).card : ℝ) < n/(32*K^2)
    · exact Or.inl (Or.inr ⟨hc, q2⟩)
    · exact Or.inr ⟨this, not_lt.1 q1, not_lt.1 q2⟩
  have hu' : m ≤ (((N b).filter fun c => bad a c).card : ℝ) + ((N b).filter fun c => bad a' c).card +
      ((A.filter fun c => n/(32*K^2) ≤ ((A.filter fun b => E a b ∧ E c b).card : ℝ) ∧
        n/(32*K^2) ≤ ((A.filter fun b => E a' b ∧ E c b).card : ℝ))).card := by
    rw [hm]; exact_mod_cast hu
  linarith

end FiniteMath.SymmCount
