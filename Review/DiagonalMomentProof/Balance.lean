module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # Exponential moments of balanced signs

A balanced sign vector on I is a subset A of I with half its elements. One element u of I is paired with every element
of the opposite sign, which reduces the sum over I to the sums over I without u and v. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalMoment
open Finset

variable {ι : Type} [DecidableEq ι]

lemma cosh_le (x : ℝ) : Real.exp x + Real.exp (-x) ≤ 2 * Real.exp (x ^ 2 / 2) := by
  have := Real.cosh_le_exp_half_sq x
  rw [Real.cosh_eq] at this; linarith

/-- The halves of I that separate u and v. -/
lemma separate {I : Finset ι} {k : ℕ} {u v : ι} (hu : u ∈ I) (hv : v ∈ I) (uv : v ≠ u) (f : Finset ι → ℝ) :
    ∑ A ∈ (I.powersetCard (k + 1)).filter (fun A => ¬(u ∈ A ↔ v ∈ A)), f A =
      ∑ A ∈ ((I.erase u).erase v).powersetCard k, (f (insert u A) + f (insert v A)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not _ (fun A => u ∈ A)]
  have key : ∀ a b : ι, a ∈ I → b ∈ I → b ≠ a →
      ∑ A ∈ ((I.powersetCard (k + 1)).filter (fun A => ¬(u ∈ A ↔ v ∈ A))).filter (fun A => a ∈ A ∧ b ∉ A), f A =
      ∑ A ∈ ((I.erase a).erase b).powersetCard k, f (insert a A) ∨ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
    intro a b ha hb ab
    by_cases c : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · left
      symm
      apply sum_bij (fun A _ => insert a A)
      · intro A hA
        obtain ⟨h1, h2⟩ := mem_powersetCard.1 hA
        have aA : a ∉ A := fun h => by simpa using h1 h
        have bA : b ∉ A := fun h => by simpa using h1 h
        simp only [mem_filter, mem_powersetCard]
        refine ⟨⟨⟨insert_subset ha fun x hx => mem_of_mem_erase (mem_of_mem_erase (h1 hx)), by rw [card_insert_of_notMem aA, h2]⟩, ?_⟩,
          mem_insert_self _ _, by simp [ab, bA]⟩
        rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ab, bA]
      · intro A hA A' hA' h
        have aA : a ∉ A := fun h => by simpa using (mem_powersetCard.1 hA).1 h
        have aA' : a ∉ A' := fun h => by simpa using (mem_powersetCard.1 hA').1 h
        rw [← erase_insert aA, h, erase_insert aA']
      · intro A hA
        simp only [mem_filter, mem_powersetCard] at hA
        obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := hA
        refine ⟨A.erase a, mem_powersetCard.2 ⟨fun x hx => ?_, by rw [card_erase_of_mem h3, h2]; rfl⟩, insert_erase h3⟩
        obtain ⟨x1, x2⟩ := mem_erase.1 hx
        exact mem_erase.2 ⟨fun e => h4 (e ▸ x2), mem_erase.2 ⟨x1, h1 x2⟩⟩
      · intro A _; rfl
    · right; exact c
  congr 1
  · refine Eq.trans ?_ ((key u v hu hv uv).resolve_right (by simp))
    congr 1; ext A; simp only [mem_filter]; tauto
  · refine Eq.trans ?_ (((key v u hv hu uv.symm).resolve_right (by simp)).trans ?_)
    · congr 1; ext A; simp only [mem_filter]; tauto
    · rw [erase_right_comm]

/-- Every half separates u from half of the elements. -/
lemma split_sum {I : Finset ι} {k : ℕ} (hI : #I = 2 * (k + 1)) {u : ι} (hu : u ∈ I) (f : Finset ι → ℝ) :
    ((k : ℝ) + 1) * ∑ A ∈ I.powersetCard (k + 1), f A =
      ∑ v ∈ I.erase u, ∑ A ∈ ((I.erase u).erase v).powersetCard k, (f (insert u A) + f (insert v A)) := by
  rw [sum_congr rfl fun v hv => (separate hu (mem_of_mem_erase hv) (ne_of_mem_erase hv) f).symm]
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro A hA
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hA
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have : #{v ∈ I.erase u | ¬(u ∈ A ↔ v ∈ A)} = k + 1 := by
    by_cases c : u ∈ A
    · have : {v ∈ I.erase u | ¬(u ∈ A ↔ v ∈ A)} = I \ A := by
        ext v; simp only [mem_filter, mem_erase, mem_sdiff, c, true_iff]
        constructor
        · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨⟨fun e => h' (e ▸ c), h⟩, h'⟩
      rw [this, card_sdiff_of_subset h1]; omega
    · have : {v ∈ I.erase u | ¬(u ∈ A ↔ v ∈ A)} = A := by
        ext v; simp only [mem_filter, mem_erase, c, false_iff, not_not]
        constructor
        · rintro ⟨_, h'⟩; exact h'
        · intro h; exact ⟨⟨fun e => c (e ▸ h), h1 h⟩, h⟩
      rw [this, h2]
  rw [this]; push_cast; ring

/-- Balanced signs on I have the exponential moment exp |c|^2. -/
theorem balanced (c : ι → ℝ) : ∀ (k : ℕ) (I : Finset ι), #I = 2 * k →
    ∑ A ∈ I.powersetCard k, Real.exp (∑ l ∈ A, c l - ∑ l ∈ I \ A, c l) ≤
      #(I.powersetCard k) * Real.exp (∑ l ∈ I, c l ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro I hI
    have : I = ∅ := by rw [← card_eq_zero]; omega
    subst this; simp
  | succ k ih =>
    intro I hI
    obtain ⟨u, hu⟩ : I.Nonempty := card_pos.1 (by omega)
    have k0 : (0 : ℝ) < k + 1 := by positivity
    apply le_of_mul_le_mul_left _ k0
    have s1 := split_sum hI hu fun A => Real.exp (∑ l ∈ A, c l - ∑ l ∈ I \ A, c l)
    have s2 := split_sum hI hu fun _ => (1 : ℝ)
    simp only [sum_const, nsmul_eq_mul, mul_one] at s2
    rw [s1, ← mul_assoc, s2, sum_mul]
    apply sum_le_sum
    intro v hv
    have vu := ne_of_mem_erase hv
    have vI := mem_of_mem_erase hv
    set J := (I.erase u).erase v with hJ
    have cJ : #J = 2 * k := by rw [hJ, card_erase_of_mem hv, card_erase_of_mem hu, hI]; omega
    have IJ : ∀ g : ι → ℝ, ∑ l ∈ I, g l = ∑ l ∈ J, g l + g v + g u := by
      intro g; rw [hJ, sum_erase_add _ _ hv, sum_erase_add _ _ hu]
    have e : ∀ A ∈ J.powersetCard k, ∀ a b : ι, (a = u ∧ b = v) ∨ (a = v ∧ b = u) →
        ∑ l ∈ insert a A, c l - ∑ l ∈ I \ insert a A, c l = (∑ l ∈ A, c l - ∑ l ∈ J \ A, c l) + (c a - c b) := by
      intro A hA a b h
      have h1 := (mem_powersetCard.1 hA).1
      have uA : u ∉ A := fun h => by simpa [hJ] using h1 h
      have vA : v ∉ A := fun h => by simpa [hJ] using h1 h
      have aI : insert a A ⊆ I := by
        apply insert_subset
        · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
        · exact fun x hx => mem_of_mem_erase (mem_of_mem_erase (h1 hx))
      have aA : a ∉ A := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
      have t1 := sum_sdiff (f := c) aI
      have t2 := sum_sdiff (f := c) h1
      rw [IJ c, sum_insert aA] at t1
      rw [sum_insert aA]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    have p : ∀ A ∈ J.powersetCard k, Real.exp (∑ l ∈ insert u A, c l - ∑ l ∈ I \ insert u A, c l) +
        Real.exp (∑ l ∈ insert v A, c l - ∑ l ∈ I \ insert v A, c l) ≤
        Real.exp (∑ l ∈ A, c l - ∑ l ∈ J \ A, c l) * (2 * Real.exp (c u ^ 2 + c v ^ 2)) := by
      intro A hA
      rw [e A hA u v (Or.inl ⟨rfl, rfl⟩), e A hA v u (Or.inr ⟨rfl, rfl⟩), Real.exp_add, Real.exp_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have := cosh_le (c u - c v)
      rw [neg_sub] at this
      refine this.trans ?_
      have : (c u - c v) ^ 2 / 2 ≤ c u ^ 2 + c v ^ 2 := by nlinarith [sq_nonneg (c u + c v)]
      gcongr
    refine (sum_le_sum p).trans ?_
    have e2 : Real.exp (∑ l ∈ I, c l ^ 2) = Real.exp (∑ l ∈ J, c l ^ 2) * Real.exp (c u ^ 2 + c v ^ 2) := by
      rw [← Real.exp_add, IJ fun l => c l ^ 2]; congr 1; ring
    rw [← sum_mul, e2]
    have := mul_le_mul_of_nonneg_right (ih J cJ) (show 0 ≤ 2 * Real.exp (c u ^ 2 + c v ^ 2) by positivity)
    refine this.trans (le_of_eq ?_)
    push_cast; ring

end DiagonalMoment
