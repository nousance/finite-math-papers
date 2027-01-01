module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
A finite tree bound for compatible columns. Branches need not share
an alphabet of positive weights. Even a nonempty subtree can have
zero mass. The proof never divides by an outgoing sum.
-/

namespace PrefixMass

open Finset

noncomputable section

inductive Tree (I : Type*)
  | leaf
  | node (choices : Finset I) (weight : I → ℝ) (next : I → Tree I)

variable {I : Type*}

def mass : Tree I → ℝ
  | .leaf => 1
  | .node A w next => ∑ i ∈ A, w i * mass (next i)

def allowed : Tree I → Prop
  | .leaf => True
  | .node A w next => ∀ i ∈ A, 0 ≤ w i ∧ allowed (next i)

/-- A path of positive edge weights. Its cost multiplies the full
outgoing sums at its visited nodes. -/
inductive Path : Tree I → ℝ → Prop
  | leaf : Path .leaf 1
  | step {A : Finset I} {w : I → ℝ} {next : I → Tree I} {i : I} {v : ℝ}
      (hi : i ∈ A) (hw : 0 < w i) (tail : Path (next i) v) :
      Path (.node A w next) ((∑ j ∈ A, w j) * v)

theorem mass_nonneg (t : Tree I) (ha : allowed t) : 0 ≤ mass t := by
  induction t with
  | leaf => simp [mass]
  | node A w next ih =>
    rw [mass]
    exact sum_nonneg fun i hi => mul_nonneg (ha i hi).1 (ih i (ha i hi).2)

/-- If the total mass is positive, a single positive path suffices
to bound it, even with zero outgoing sums at other nodes. -/
theorem witness (t : Tree I) (ha : allowed t) (hp : 0 < mass t) :
    ∃ v, Path t v ∧ mass t ≤ v := by
  induction t with
  | leaf => exact ⟨1, .leaf, le_rfl⟩
  | node A w next ih =>
    classical
    rw [mass] at hp ⊢
    have some : ∃ j ∈ A, 0 < w j * mass (next j) := by
      by_contra h
      have zero : ∑ i ∈ A, w i * mass (next i) ≤ 0 := by
        exact sum_nonpos fun i hi => le_of_not_gt fun pos => h ⟨i, hi, pos⟩
      exact (not_lt.mpr zero) hp
    obtain ⟨j, hj, hjp⟩ := some
    have hwj : 0 < w j := pos_of_mul_pos_left hjp (mass_nonneg _ (ha j hj).2)
    have hmj : 0 < mass (next j) := pos_of_mul_pos_right hjp (ha j hj).1
    let B := A.filter fun i => 0 < w i
    have hb : j ∈ B := mem_filter.mpr ⟨hj, hwj⟩
    obtain ⟨i, hi, greatest⟩ := exists_max_image B
      (fun k => mass (next k)) ⟨j, hb⟩
    obtain ⟨hiA, hwi⟩ := mem_filter.mp hi
    obtain ⟨v, hpath, hbound⟩ :=
      ih i (ha i hiA).2 (hmj.trans_le (greatest j hb))
    refine ⟨_, Path.step hiA hwi hpath, ?_⟩
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    rcases (ha k hk).1.eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left
        ((greatest k (mem_filter.mpr ⟨hk, h⟩)).trans hbound) h.le

theorem bound (t : Tree I) (ha : allowed t) {M : ℝ} (hm : 0 ≤ M)
    (control : ∀ v, Path t v → v ≤ M) : mass t ≤ M := by
  rcases le_or_gt (mass t) 0 with h | h
  · exact h.trans hm
  obtain ⟨v, hp, hv⟩ := witness t ha h
  exact hv.trans (control v hp)

end

end PrefixMass
