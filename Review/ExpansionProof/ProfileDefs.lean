module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Tactic

@[expose] public section

/-! # The finite polynomial in (18.1)

The argument `l` is the mean number of zeros per row. Coefficients in
the last family are indexed by the deficit and the active size.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology Asymptotics

def sizes (d : ℕ) : Finset ℕ :=
  (range (2*d+3)).filter fun s => d+2 ≤ s

def poly (P : ℕ → ℕ → ℝ) (d : ℕ) (z : ℝ) : ℝ :=
  ∑ s ∈ sizes d, P d s * z^s

def x (n : ℕ) (l : ℝ) : ℝ := (n : ℝ) * exp (-l)

def L (d : ℕ) : ℝ :=
  if 2 ≤ d then 2 / (3 * ((d-2).factorial : ℝ)) else 0

def U (d : ℕ) : ℝ :=
  2 / (3 * ((d-1).factorial : ℝ))

def large (d n : ℕ) (l : ℝ) : ℝ :=
  L d * x n l ^ (2*d+4)

def middle (d n : ℕ) (l : ℝ) : ℝ :=
  U d * x n l ^ (2*d+3) * exp (3*l/2)

def piece (P : ℕ → ℕ → ℝ) (d s n : ℕ) (l : ℝ) : ℝ :=
  exp (2*l) * (P d s * x n l ^ s)

def last (P : ℕ → ℕ → ℝ) (d n : ℕ) (l : ℝ) : ℝ :=
  exp (2*l) * poly P d (x n l)

def value (P : ℕ → ℕ → ℝ) (d n : ℕ) (l : ℝ) : ℝ :=
  large d n l + middle d n l + last P d n l

variable {P : ℕ → ℕ → ℝ} {d s n : ℕ} {l z : ℝ}

@[simp] theorem mem_sizes : s ∈ sizes d ↔ d+2 ≤ s ∧ s ≤ 2*d+2 := by
  simp only [sizes, mem_filter, mem_range]
  omega

theorem top_mem (d : ℕ) : 2*d+2 ∈ sizes d := mem_sizes.mpr (by omega)

theorem bottom_mem (d : ℕ) : d+2 ∈ sizes d := mem_sizes.mpr (by omega)

theorem last_eq_sum (P : ℕ → ℕ → ℝ) (d n : ℕ) (l : ℝ) :
    last P d n l = ∑ s ∈ sizes d, piece P d s n l := by
  rw [last, poly, mul_sum]
  rfl

theorem x_eq_exp (hn : 0 < n) (l : ℝ) : x n l = exp (log n - l) := by
  rw [x, sub_eq_add_neg, exp_add, exp_log (by positivity)]

theorem x_pos (hn : 0 < n) (l : ℝ) : 0 < x n l := by
  rw [x_eq_exp hn]
  exact exp_pos _

theorem L_nonneg (d : ℕ) : 0 ≤ L d := by
  unfold L
  split <;> positivity

theorem L_pos (hd : 2 ≤ d) : 0 < L d := by
  rw [L, ite_eq_left hd]
  positivity

theorem U_pos (d : ℕ) : 0 < U d := by
  unfold U
  positivity

@[simp] theorem large_one (n : ℕ) (l : ℝ) : large 1 n l = 0 := by
  norm_num [large, L]

theorem large_pos (hd : 2 ≤ d) (hn : 0 < n) (l : ℝ) : 0 < large d n l :=
  mul_pos (L_pos hd) (pow_pos (x_pos hn l) _)

theorem middle_pos (d : ℕ) (hn : 0 < n) (l : ℝ) : 0 < middle d n l :=
  mul_pos (mul_pos (U_pos d) (pow_pos (x_pos hn l) _)) (exp_pos _)

theorem piece_pos (hp : 0 < P d s) (hn : 0 < n) (l : ℝ) :
    0 < piece P d s n l :=
  mul_pos (exp_pos _) (mul_pos hp (pow_pos (x_pos hn l) _))

theorem poly_pos (hp : ∀ s ∈ sizes d, 0 < P d s) (hz : 0 < z) :
    0 < poly P d z :=
  sum_pos (fun s hs => mul_pos (hp s hs) (pow_pos hz _)) ⟨_, top_mem d⟩

theorem last_pos (hp : ∀ s ∈ sizes d, 0 < P d s) (hn : 0 < n) (l : ℝ) :
    0 < last P d n l :=
  mul_pos (exp_pos _) (poly_pos hp (x_pos hn l))

theorem value_pos (hp : ∀ s ∈ sizes d, 0 < P d s) (hn : 0 < n) (l : ℝ) :
    0 < value P d n l :=
  add_pos (add_pos_of_nonneg_of_pos (mul_nonneg (L_nonneg d) (pow_pos (x_pos hn l) _).le)
    (middle_pos d hn l)) (last_pos hp hn l)

end FiniteMath.Boundary.Expansion.Profile
end
