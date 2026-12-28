module

public import Review.ExpansionProof.CoarseRank
public import Review.ExpansionProof.SquareDefs

@[expose] public section

/-!
# Dependence on a fixed set of rows

A nonzero relation among pair-free ternary rows uses at least three
coefficients. For the union bound we record the set of observed columns
restricted to the head. Every possible column with one of these restrictions
satisfies the same scalar equation.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l : ℕ}

private theorem two_entry_relation {a b : ℝ} {s t : Fin 3}
    (ha : a ≠ 0) (hs : letter s ≠ 0)
    (h : (letter s : ℝ) * a + (letter t : ℝ) * b = 0) :
    a = b ∨ a = -b := by
  fin_cases s <;> norm_num [letter] at hs <;> fin_cases t <;> norm_num [letter] at h <;>
    first | exact False.elim (ha h) | left; linarith | right; linarith

private theorem pairFree_no_two_relation {x : Sample m l} (hx : pairFree x)
    {i j : Fin m} (hij : i ≠ j) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ k, (vector (x k) i : ℝ) * a + (vector (x k) j : ℝ) * b = 0) : False := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (hx.2.1 i)
  have he : a = b ∨ a = -b := two_entry_relation (s := x k i) (t := x k j) ha hk (h k)
  rcases he with rfl | rfl
  · apply (hx.2.2 i j hij).2
    funext t
    change vector (x t) i = -vector (x t) j
    have h' : (vector (x t) i : ℝ) = -(vector (x t) j : ℝ) := by
      apply mul_right_cancel₀ ha
      linarith [h t]
    exact_mod_cast h'
  · apply (hx.2.2 i j hij).1
    funext t
    change vector (x t) i = vector (x t) j
    have h' : (vector (x t) i : ℝ) = (vector (x t) j : ℝ) := by
      apply mul_right_cancel₀ hb
      linarith [h t]
    exact_mod_cast h'

/-- Any nonzero real left relation on a pair-free sample has at least
three nonzero coefficients, whether or not it is minimal. -/
theorem pairFree_three_coeffs {x : Sample m l} (hx : pairFree x) (v : Fin m → ℝ)
    (hv : ∃ i, v i ≠ 0)
    (hker : ∀ j, (∑ i, (vector (x j) i : ℝ) * v i) = 0) :
    ∃ S : Finset (Fin m), S.card = 3 ∧ ∀ i ∈ S, v i ≠ 0 := by
  let A := univ.filter fun i => v i ≠ 0
  have hA (i : Fin m) : i ∈ A ↔ v i ≠ 0 := by simp [A]
  have hkerA (j : Fin l) : (∑ i ∈ A, (vector (x j) i : ℝ) * v i) = 0 := by
    refine (sum_subset (subset_univ A) ?_).trans (hker j)
    intro i _ hi
    simp [not_not.mp (mt (hA i).mpr hi)]
  have hcard : 3 ≤ A.card := by
    obtain ⟨r, hr⟩ := hv
    have hpos := card_pos.mpr (show A.Nonempty from ⟨r, (hA r).mpr hr⟩)
    by_contra! hsmall
    by_cases h1 : A.card = 1
    · obtain ⟨i, hi⟩ := card_eq_one.mp h1
      have hvi : v i ≠ 0 := (hA i).mp (by simp [hi])
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (hx.2.1 i)
      change vector (x j) i ≠ 0 at hj
      have hzero := hkerA j
      rw [hi, sum_singleton] at hzero
      exact mul_ne_zero (by exact_mod_cast hj) hvi hzero
    · obtain ⟨i, j, hij, he⟩ := card_eq_two.mp (show A.card = 2 by omega)
      refine pairFree_no_two_relation hx hij ((hA i).mp (by simp [he]))
        ((hA j).mp (by simp [he])) (fun k => ?_)
      simpa [he, hij] using hkerA k
  obtain ⟨S, hSA, hS⟩ := exists_subset_card_eq hcard
  exact ⟨S, hS, fun i hi => (hA i).mp (hSA hi)⟩

/-- A relation can be selected for an entire set of restricted words.
Its coefficients need not be coded or counted individually. -/
theorem dependent_head_words (I : Finset (Fin m)) (x : Sample m l) (hx : pairFree x)
    (hdep : ¬independentRows I x) :
    ∃ R : Finset (↥I → Fin 3),
      (∀ j, (fun i : ↥I => x j i.val) ∈ R) ∧
      ∃ (v : Fin m → ℝ) (S : Finset (Fin m)), S.card = 3 ∧ (∀ i ∈ S, v i ≠ 0) ∧
        ∀ y : Word m, (fun i : ↥I => y i.val) ∈ R →
          (∑ i, (vector y i : ℝ) * v i) = 0 := by
  obtain ⟨u, hu, r, hr⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let v : Fin m → ℝ := fun i => if h : i ∈ I then u ⟨i,h⟩ else 0
  have hv : ∃ i, v i ≠ 0 := ⟨r.val, by simpa [v, r.property] using hr⟩
  have hs (y : Word m) : (∑ i, (vector y i : ℝ) * v i) =
      ∑ i : ↥I, u i * (vector y i.val : ℝ) := by
    rw [← sum_subset (subset_univ I) (fun i _ hi => by simp [v, hi]), ← sum_coe_sort]
    exact sum_congr rfl fun i _ => by simp [v, i.property, mul_comm]
  have hker (j : Fin l) : (∑ i, (vector (x j) i : ℝ) * v i) = 0 := by
    rw [hs]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hu j
  obtain ⟨S, hS, hvS⟩ := pairFree_three_coeffs hx v hv hker
  let R := univ.image fun j => fun i : ↥I => x j i.val
  refine ⟨R, fun j => mem_image_of_mem _ (mem_univ j), v, S, hS, hvS, ?_⟩
  intro y hy
  obtain ⟨j, _, hj⟩ := mem_image.mp hy
  refine Eq.trans ?_ (hker j)
  rw [hs, hs]
  exact sum_congr rfl fun i _ => by simp only [vector, show x j i.val = y i.val from congrFun hj i]

end FiniteMath.Boundary
end
