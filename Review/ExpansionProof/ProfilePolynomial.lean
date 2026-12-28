module

public import Review.ExpansionProof.ProfileScale
public import Review.ExpansionProof.Marked
public import Review.ExpansionProof.WindowMarked

@[expose] public section

/-! # The three profiles for the marked-block polynomial in (18.1) -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology

variable {d : ℕ} {l R : ℕ → ℝ} {y c b : ℝ}

theorem poly_marked (d : ℕ) (z : ℝ) : poly Marked.coeff d z = Marked.P d z :=
  Expansion.Window.sizes_sum_range d (fun s => Marked.coeff d s * z^s)

theorem marked_pos (hd : 0 < d) : ∀ s ∈ sizes d, 0 < Marked.coeff d s :=
  fun _ hs => Marked.coeff_pos hd (mem_sizes.mp hs).1 (mem_sizes.mp hs).2

theorem marked_sharp_limit :
    Tendsto (fun n : ℕ => value Marked.coeff 2 n ((2/3)*log n) / (n:ℝ)^(10/3:ℝ))
      atTop (𝓝 (8/3)) :=
  sharp_limit (by norm_num [Marked.coeff_top (d := 2) (by decide), Nat.factorial])

theorem marked_first_limit
    (he : Tendsto (fun n => (R n / (c * b^n)) / value Marked.coeff d n (l n)) atTop (𝓝 1))
    (hw : Tendsto (offset (2/5) l) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => R n / (c * b^n * (n:ℝ)^((6*(d:ℝ)+12)/5)))
      atTop (𝓝 (L d * exp ((-(2*(d:ℝ)+4))*y) + U d * exp ((-2*(d:ℝ)-3/2)*y))) := by
  simpa only [div_div] using transfer he (first_limit Marked.coeff d hw)

theorem marked_second_limit (hd : 0 < d)
    (he : Tendsto (fun n => (R n / (c * b^n)) / value Marked.coeff d n (l n)) atTop (𝓝 1))
    (hw : Tendsto (offset (2/3) l) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => R n / (c * b^n * (n:ℝ)^((2*(d:ℝ)+6)/3)))
      atTop (𝓝 (U d * exp ((-2*(d:ℝ)-3/2)*y) +
        (2 / ((d-1).factorial:ℝ)) * exp ((-2*(d:ℝ))*y))) := by
  simpa only [div_div, Marked.coeff_top hd] using transfer he (second_limit Marked.coeff d hw)

theorem marked_limit
    (he : Tendsto (fun n => (R n / (c * b^n)) / value Marked.coeff d n (l n)) atTop (𝓝 1))
    (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => R n / (c * b^n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * Marked.P d (exp (-y)))) := by
  rw [← poly_marked]
  exact normalized_limit he hw

theorem marked_limit_two
    (he : Tendsto (fun n => (R n / (c * b^n)) / value Marked.coeff 2 n (l n)) atTop (𝓝 1))
    (hw : Tendsto (fun n : ℕ => l n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => R n / (c * b^n * (n:ℝ)^2))
      atTop (𝓝 (4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y))) :=
  normalized_limit_two (fun z => (poly_marked 2 z).trans (Marked.P_two z)) he hw

end FiniteMath.Boundary.Expansion.Profile
end
