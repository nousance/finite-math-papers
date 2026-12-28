module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The two linear optimisation problems -/

namespace ChangingBlocks

theorem abs_split (a : ℝ) : |a| = a ∧ 0 ≤ a ∨ |a| = -a ∧ a ≤ 0 := by
  rcases le_total 0 a with h | h
  · exact Or.inl ⟨abs_of_nonneg h, h⟩
  · exact Or.inr ⟨abs_of_nonpos h, h⟩

theorem lost_program_pos {x y z u v w s D : ℝ} (hx : x + y + z = s) (hu : u + v + w = s)
    (hs : 0 ≤ s) (h1 : |x| + |x-s| + |u| + |s-u| ≤ 2*D) (h2 : |y| + |y-s| + |v| + |s-v| ≤ 2*D)
    (h3 : |z| + |z-s| + |w| + |s-w| ≤ 2*D) :
    |x| + |y| + |z| + |u| + |v| + |w| ≤ 10/3 * D := by
  have a1 := le_abs_self (x-s); have b1 := neg_le_abs (x-s)
  have a2 := le_abs_self (y-s); have b2 := neg_le_abs (y-s)
  have a3 := le_abs_self (z-s); have b3 := neg_le_abs (z-s)
  have a4 := le_abs_self (s-u); have b4 := neg_le_abs (s-u)
  have a5 := le_abs_self (s-v); have b5 := neg_le_abs (s-v)
  have a6 := le_abs_self (s-w); have b6 := neg_le_abs (s-w)
  rcases abs_split x with ⟨e1, g1⟩ | ⟨e1, g1⟩ <;> rcases abs_split y with ⟨e2, g2⟩ | ⟨e2, g2⟩ <;>
  rcases abs_split z with ⟨e3, g3⟩ | ⟨e3, g3⟩ <;> rcases abs_split u with ⟨e4, g4⟩ | ⟨e4, g4⟩ <;>
  rcases abs_split v with ⟨e5, g5⟩ | ⟨e5, g5⟩ <;> rcases abs_split w with ⟨e6, g6⟩ | ⟨e6, g6⟩ <;>
  linarith

theorem lost_program {x y z u v w s D : ℝ} (hx : x + y + z = s) (hu : u + v + w = s)
    (h1 : |x| + |x-s| + |u| + |s-u| ≤ 2*D) (h2 : |y| + |y-s| + |v| + |s-v| ≤ 2*D)
    (h3 : |z| + |z-s| + |w| + |s-w| ≤ 2*D) :
    |x| + |y| + |z| + |u| + |v| + |w| ≤ 10/3 * D := by
  rcases le_total 0 s with hs | hs
  · exact lost_program_pos hx hu hs h1 h2 h3
  · have f : ∀ a b : ℝ, |-a - -b| = |a - b| := fun a b => by rw [← abs_neg]; congr 1; ring
    have := lost_program_pos (x := -x) (y := -y) (z := -z) (u := -u) (v := -v) (w := -w)
      (s := -s) (D := D) (by linarith) (by linarith) (by linarith) (by simpa only [f, abs_neg])
      (by simpa only [f, abs_neg]) (by simpa only [f, abs_neg])
    simpa only [abs_neg] using this

theorem pool_program {x y z u v w s D : ℝ} (hx : x + y + z = s) (hu : u + v + w = s)
    (h1 : |x| + |s-u| + |x+u-s| ≤ 2*D) (h2 : |y| + |s-v| + |y+v-s| ≤ 2*D)
    (h3 : |z| + |s-w| + |z+w-s| ≤ 2*D) :
    |x| + |y| + |z| + |u| + |v| + |w| ≤ 5 * D := by
  have a1 := le_abs_self (x+u-s); have b1 := neg_le_abs (x+u-s)
  have a2 := le_abs_self (y+v-s); have b2 := neg_le_abs (y+v-s)
  have a3 := le_abs_self (z+w-s); have b3 := neg_le_abs (z+w-s)
  have a4 := le_abs_self (s-u); have b4 := neg_le_abs (s-u)
  have a5 := le_abs_self (s-v); have b5 := neg_le_abs (s-v)
  have a6 := le_abs_self (s-w); have b6 := neg_le_abs (s-w)
  rcases abs_split x with ⟨e1, g1⟩ | ⟨e1, g1⟩ <;> rcases abs_split y with ⟨e2, g2⟩ | ⟨e2, g2⟩ <;>
  rcases abs_split z with ⟨e3, g3⟩ | ⟨e3, g3⟩ <;> rcases abs_split u with ⟨e4, g4⟩ | ⟨e4, g4⟩ <;>
  rcases abs_split v with ⟨e5, g5⟩ | ⟨e5, g5⟩ <;> rcases abs_split w with ⟨e6, g6⟩ | ⟨e6, g6⟩ <;>
  linarith

end ChangingBlocks
