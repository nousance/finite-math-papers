module

public import Review.ExpansionMainProof.FoldFails
public import Review.ExpansionMainProof.RowCount
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Intermediate claims about folds and sign vectors

The first part concerns (22) of Blinovsky, arXiv:1511.05283v7. The second concerns (2.18)
and the identification of events in (3.13) of Irmatov, arXiv:2405.05082v1. These examples
do not contradict either paper's proposed main asymptotic. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionObjections

open Filter Finset
open scoped Classical

abbrev Signs (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def sign (a : Signs n) : Fin n → ℝ := fun i => if a i then 1 else -1

/-! ## Folding a normal vector -/

/-- `P((a,v) = 0)` for a uniform `a ∈ {-1,1}^n`. -/
def atom (v : Fin n → ℝ) : ℝ :=
  ((univ.filter fun a : Signs n => ∑ i, sign a i * v i = 0).card : ℝ) / 2^n

/-- The vector of display (21) before it is normalized, which does not change the event
`(a,v) = 0`. The first `r-1` coordinates are kept, the tail with signs `b` is added to coordinate
`r`, and the tail is set to zero. The signs of `b` at the first `r` places play no role. This takes
the last retained nonzero coordinate as the place of the fold, which is `r` for a vector of full
support. The display before (24) has this index, while (21) prints `n-q` for it. -/
def fold (r : ℕ) (b : Signs n) (v : Fin n → ℝ) : Fin n → ℝ := fun i =>
  if i.val + 1 < r then v i
  else if i.val + 1 = r then v i + ∑ j with r ≤ j.val, sign b j * v j
  else 0

/-- The signs of `c` relative to its coordinate `r`: equal to `+` where `c` agrees with it. -/
def relative (r : ℕ) (c : Signs n) : Signs n := fun j => decide (∀ i : Fin n, i.val + 1 = r → c j = c i)

/-- The original atom is the average of the folded atoms. -/
theorem fold_average (r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) (v : Fin n → ℝ) :
    atom v = (∑ b : Signs n, atom (fold r b v)) / 2^n := by
  exact Boundary.Objection.fold_average r hr hn v

#print axioms fold_average

/-- If `c` is orthogonal to `v`, fold with the tail signs of `c` relative to its coordinate `r`. Then the first `r` signs of `c`, and their negatives, solve the folded equation. -/
theorem fold_prefix (r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) (v : Fin n → ℝ) (c : Signs n)
    (hc : ∑ i, sign c i * v i = 0) :
    (1/2)^(r-1) ≤ atom (fold r (relative r c) v) := by
  exact Boundary.Objection.fold_prefix r hr hn v c hc

#print axioms fold_prefix

/-- What holds for `n-1` sampled rows `x`: up to a factor they have a single normal, and the unit
normal `v` has full support and atom at most `0.55^n`. For `r = ⌊0.7n⌋` the tail signs of each
sampled row give a folded atom that is larger than the original one. -/
def Obstructed (n : ℕ) (x : Fin (n-1) → Signs n) : Prop :=
  ∃ v : Fin n → ℝ, ∑ i, v i ^ 2 = 1 ∧ (∀ i, v i ≠ 0) ∧
    (∀ u : Fin n → ℝ, (∀ k, ∑ i, sign (x k) i * u i = 0) ↔ ∃ t : ℝ, u = t • v) ∧
    0 < atom v ∧ atom v ≤ 0.55^n ∧ atom v < (1/2)^(7*n/10-1) ∧
    ∀ k, (1/2)^(7*n/10-1) ≤ atom (fold (7*n/10) (relative (7*n/10) (x k)) v)

/-- With probability tending to one, at an exponential rate, the sampled rows are of this kind. -/
theorem fold_obstruction :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ n : ℕ in atTop,
      1 - κ^n ≤ ((univ.filter (Obstructed n)).card : ℝ) / 2^((n-1)*n) := by
  exact Boundary.Objection.fold_obstruction

#print axioms fold_obstruction

/-- For every large `n` there are a singular sign matrix and a normal `v` in the range of display
(22), that is of full support and with atom at most `0.51^(n/2)`, for which the first inequality
`P((a, v̄_b) = 0) ≤ P((a, v) = 0)` fails for some `b`. -/
theorem first_inequality_fails :
    ∀ᶠ n : ℕ in atTop, ∃ (A : Fin n → Signs n) (v : Fin n → ℝ),
      ∑ i, v i ^ 2 = 1 ∧ (∀ i, v i ≠ 0) ∧
      (∀ u : Fin n → ℝ, (∀ k, ∑ i, sign (A k) i * u i = 0) ↔ ∃ t : ℝ, u = t • v) ∧
      atom v ≤ (0.51:ℝ)^((n:ℝ)/2) ∧ ∃ b, atom v < atom (fold (7*n/10) b v) := by
  exact Boundary.Objection.first_inequality_fails

#print axioms first_inequality_fails

/-- A small illustration, outside that range: the normal `(1,1,1,1)/2` with `r = 2`. -/
theorem fold_four :
    atom (fun _ : Fin 4 => (1/2:ℝ)) = 3/8 ∧
      atom (fold 2 ![true, true, true, false] (fun _ : Fin 4 => (1/2:ℝ))) = 1/2 := by
  exact Boundary.Objection.fold_four

#print axioms fold_four

/-! ## Three rows with an extra sign vector in their span -/

/-- The vertex `(1, b_1, …, b_n)`, as in display (2.9). -/
def point (b : Signs n) : Fin (n+1) → ℝ := Fin.cons 1 (sign b)

/-- The set counted in display (2.18): `n` linearly independent vertices, in order, whose span
contains a sign vector other than these vertices and their negatives. -/
def extra (n : ℕ) : Finset (Fin n → Signs n) :=
  univ.filter fun w => LinearIndependent ℝ (fun i => point (w i)) ∧
    ∃ z : Fin (n+1) → ℝ, (∀ j, z j = 1 ∨ z j = -1) ∧
      z ∈ Submodule.span ℝ (Set.range fun i => point (w i)) ∧
      ∀ i, z ≠ point (w i) ∧ z ≠ -point (w i)

/-- For three independent uniform vertices, `v₁ + v₂ - v₃` is a sign vector with probability
`(3/4)^n`. Among these triples a share of at most `2(2/3)^n` is dependent. -/
theorem three_vertices (n : ℕ) :
    let S := univ.filter fun w : Fin 3 → Signs n =>
      ∀ j, (point (w 0) + point (w 1) - point (w 2)) j = 1 ∨
        (point (w 0) + point (w 1) - point (w 2)) j = -1
    (S.card : ℝ) / 2^(3*n) = (3/4)^n ∧
      ((S.filter fun w => ¬ LinearIndependent ℝ fun i => point (w i)).card : ℝ) / S.card ≤
        2 * (2/3)^n := by
  intro S
  have h1 : S.card = 6^n := by
    rw [← Boundary.Objection.card_triples (n := n)]
    congr 1
    ext w
    simp only [S, mem_filter]
    rfl
  have h2 : (S.filter fun w => ¬ LinearIndependent ℝ fun i => point (w i)).card ≤ 2 * 4^n := by
    refine le_trans (card_le_card fun w hw => ?_) (Boundary.Objection.card_dependent (n := n))
    simp only [S, mem_filter, mem_univ, true_and] at hw ⊢
    exact hw
  constructor
  · rw [h1, pow_mul]
    push_cast
    rw [← div_pow]
    norm_num
  · rw [h1, div_le_iff₀ (by positivity)]
    calc _ ≤ ((2 * 4^n : ℕ) : ℝ) := Nat.cast_le.mpr h2
      _ = 2 * (2/3)^n * 6^n := by
        rw [mul_assoc, ← mul_pow]
        push_cast
        norm_num
      _ = _ := by push_cast; rfl

#print axioms three_vertices

/-- The lower bound for the left side of (2.18). -/
theorem extra_lower (n : ℕ) (hn : 3 ≤ n) :
    (3/4)^n * (1 - 2*(2/3)^n) / 2 ≤ ((extra n).card : ℝ) / 2^(n^2) := by
  exact Boundary.Objection.extra_lower n hn

#print axioms extra_lower

/-- It exceeds the bound `n²/2^(n-1)` stated in (2.18) for every `n ≥ 18`. -/
theorem extra_exceeds (n : ℕ) (hn : 18 ≤ n) :
    (n:ℝ)^2 / 2^(n-1) < ((extra n).card : ℝ) / 2^(n^2) := by
  exact Boundary.Objection.extra_exceeds n hn

#print axioms extra_exceeds

/-- Four independent normalized rows with an extra sign vector. Every real combination
giving signs has a zero coefficient on the second or fourth row. This separates the
two events identified in (3.13) of Irmatov, arXiv:2405.05082v1. -/
theorem strict_support :
    let w : Fin 4 → Signs 4 := ![![true, true, true, true], ![true, false, false, false],
      ![true, true, true, false], ![false, true, false, true]]
    w ∈ extra 4 ∧ ∀ c : Fin 4 → ℝ,
      (∀ j, (∑ i, c i * point (w i) j) = 1 ∨ (∑ i, c i * point (w i) j) = -1) →
        c 1 = 0 ∨ c 3 = 0 := by
  intro w
  -- The leading coordinate is built into point.
  let u : Fin 4 → Fin 5 → ℝ := ![![1, 1, 1, 1, 1], ![1, 1, -1, -1, -1],
    ![1, 1, 1, 1, -1], ![1, -1, 1, -1, 1]]
  have rows (i : Fin 4) : point (w i) = u i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · refine Fintype.linearIndependent_iff.mpr fun c h => ?_
      rw [Fin.sum_univ_four] at h
      have h₁ := congrFun h 0
      have h₂ := congrFun h 1
      have h₃ := congrFun h 2
      have h₅ := congrFun h 4
      change c 0 * 1 + c 1 * 1 + c 2 * 1 + c 3 * 1 = 0 at h₁
      change c 0 * 1 + c 1 * 1 + c 2 * 1 + c 3 * (-1) = 0 at h₂
      change c 0 * 1 + c 1 * (-1) + c 2 * 1 + c 3 * 1 = 0 at h₃
      change c 0 * 1 + c 1 * (-1) + c 2 * (-1) + c 3 * 1 = 0 at h₅
      intro i
      fin_cases i <;> simp <;> linarith
    · let z := point (w 0) + point (w 1) - point (w 2)
      have hz : z = ![1, 1, -1, -1, 1] := by
        ext j
        fin_cases j <;> norm_num [z, rows, u]
      refine ⟨z, ?_, ?_, ?_⟩
      · rw [hz]
        intro j
        fin_cases j <;> simp
      · let V := Submodule.span ℝ (Set.range fun i => point (w i))
        have mem (i) : point (w i) ∈ V := Submodule.subset_span ⟨i, rfl⟩
        exact V.sub_mem (V.add_mem (mem 0) (mem 1)) (mem 2)
      · rw [hz]
        intro i
        constructor
        · intro h
          have ha := congrFun h 1
          have hb := congrFun h 2
          have hc := congrFun h 4
          fin_cases i
          · norm_num [rows, u] at hb
          · norm_num [rows, u] at hc
          · norm_num [rows, u] at hb
          · norm_num [rows, u] at ha
        · intro h
          have : (1 : ℝ) = -1 := congrFun h 0
          norm_num at this
  · intro c h
    by_cases hd : c 3 = 0
    · exact Or.inr hd
    left
    -- A nonzero fourth coefficient separates each pair of signs, so its average is zero.
    have pair (a d : ℝ) (ne : d ≠ 0) (hp : a + d = 1 ∨ a + d = -1)
        (hm : a - d = 1 ∨ a - d = -1) : a = 0 := by
      rcases hp with hp | hp <;> rcases hm with hm | hm
      · exact (ne (by linarith)).elim
      · linarith
      · linarith
      · exact (ne (by linarith)).elim
    have h₁ := h 0
    have h₂ := h 1
    have h₃ := h 2
    have h₄ := h 3
    simp only [rows] at h₁ h₂ h₃ h₄
    norm_num [Fin.sum_univ_four, u] at h₁ h₂ h₃ h₄
    have a := pair (c 0 + c 1 + c 2) (c 3) hd h₁ (by simpa [sub_eq_add_neg] using h₂)
    have b := pair (c 0 - c 1 + c 2) (c 3) hd (by simpa [sub_eq_add_neg] using h₃)
      (by simpa [sub_eq_add_neg] using h₄)
    linarith

#print axioms strict_support

end FiniteMath.Verification.ExpansionObjections
end
