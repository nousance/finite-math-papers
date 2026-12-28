module

public import Review.ExpansionProof.CoreFair
public import Review.ExpansionProof.Law
public import Review.ExpansionProof.LocalDefs
public import Review.ExpansionProof.SquareDefs

@[expose] public section

/-! # Counting square and rectangular sign arrays

The first index of a Boolean array here is the row. The sample law stores
columns first. This file proves the exact normalization for the change of
convention, including the contribution of all words with zero mass.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

abbrev SignArray (m l : ℕ) := Fin m → Fin l → Bool

variable {m l : ℕ}

def signSample (x : SignArray m l) : Sample m l :=
  fun j => Core.asWord (fun i => x i j)

def signMatrix (x : SignArray m l) : Matrix (Fin m) (Fin l) ℝ :=
  Matrix.of fun i j => if x i j then (1 : ℝ) else -1

theorem realMat_signSample (x : SignArray m l) :
    realMat (signSample x) = signMatrix x := by
  ext i j
  change (letter (if x i j then 1 else 2) : ℝ) = if x i j then 1 else -1
  cases x i j <;> norm_num [letter]

theorem signSample_injective : Function.Injective (signSample (m := m) (l := l)) := by
  intro x y h
  funext i j
  exact congrFun (Core.asWord_injective (congrFun h j)) i

theorem weight_signSample (x : SignArray m l) :
    weight 0 (1/2) (1/2) (signSample x) = 1 / (2 : ℝ)^(m*l) := by
  simp only [weight, signSample, Core.asWord_weight, prod_const, card_univ, Fintype.card_fin,
    div_pow, one_pow, pow_mul]

theorem exists_signSample_of_nonzero {x : Sample m l} (h : weight 0 (1/2) (1/2) x ≠ 0) :
    ∃ y : SignArray m l, signSample y = x := by
  have hm (j : Fin l) : colMass 0 (1/2) (1/2) (x j) ≠ 0 :=
    fun he => h (prod_eq_zero (mem_univ j) he)
  choose c hc using fun j => Core.asWord_of_mass (hm j)
  exact ⟨fun i j => c j i, funext hc⟩

/-- No conditional law enters this identity. The denominator counts all
Boolean arrays once. The predicate may depend on the entire matrix. -/
theorem prob_fair_eq_card (E : Sample m l → Prop) :
    prob 0 (1/2) (1/2) E =
      (((univ : Finset (SignArray m l)).filter fun x => E (signSample x)).card : ℝ) /
        2 ^ (m*l) := by
  unfold prob
  let S := (univ : Finset (SignArray m l)).image signSample
  rw [← sum_subset (s₁ := S) (subset_univ _) (by
    intro x _ hx
    have h : weight 0 (1/2) (1/2) x = 0 := by
      by_contra hn
      obtain ⟨y, rfl⟩ := exists_signSample_of_nonzero hn
      exact hx (mem_image_of_mem _ (mem_univ y))
    rw [h, ite_self])]
  rw [show S = _ from rfl, sum_image signSample_injective.injOn]
  simp only [weight_signSample, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]

theorem signSample_transpose (x : SignArray m l) :
    transpose (signSample x) = signSample (fun j i => x i j) := rfl

private theorem signSample_cols_free (x : SignArray m l) (hm : 0 < m) :
    colsPairFree (signSample x) ↔
      ∀ j k : Fin l, j ≠ k →
        (∃ i, x i j ≠ x i k) ∧ (∃ i, x i j = x i k) := by
  have hv (j : Fin l) (i : Fin m) :
      vector (signSample x j) i = if x i j then (1 : ℤ) else -1 := by
    change letter (if x i j then 1 else 2) = _
    cases x i j <;> rfl
  constructor
  · rintro ⟨_, h⟩ j k hjk
    constructor
    · by_contra! hn
      exact (h j k hjk).1 (by funext i; rw [hv, hv, hn i])
    · by_contra! hn
      apply (h j k hjk).2
      funext i
      rw [Pi.neg_apply, hv, hv]
      specialize hn i
      cases hj : x i j <;> cases hk : x i k <;> simp_all
  · intro h
    constructor
    · intro j hzero
      have he := congrFun hzero ⟨0,hm⟩
      rw [hv, Pi.zero_apply] at he
      split at he <;> norm_num at he
    · intro j k hjk
      obtain ⟨⟨i, hi⟩, ⟨u, hu⟩⟩ := h j k hjk
      constructor
      · intro he
        have hh := congrFun he i
        rw [hv, hv] at hh
        cases hj : x i j <;> cases hk : x i k <;> simp_all
      · intro he
        have hh := congrFun he u
        rw [Pi.neg_apply, hv, hv, hu] at hh
        split at hh <;> norm_num at hh

/-- A distinct pair is neither equal nor opposite precisely when it has
both an agreement and a disagreement. -/
theorem pairFree_signSample (x : SignArray m l) (hm : 0 < m) (hl : 0 < l) :
    pairFree (signSample x) ↔
      (∀ j k : Fin l, j ≠ k → (∃ i, x i j ≠ x i k) ∧ (∃ i, x i j = x i k)) ∧
      (∀ i k : Fin m, i ≠ k → (∃ j, x i j ≠ x k j) ∧ (∃ j, x i j = x k j)) :=
  and_congr (signSample_cols_free x hm) (signSample_cols_free (fun j i => x i j) hl)

end FiniteMath.Boundary
end
