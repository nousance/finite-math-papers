module

public import Review.ExpansionProof.Window

@[expose] public section

/-! # The first two transition profiles with bounded offsets -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Filter Topology Real Correction

variable {d j : ℕ}

/-- At 2/5 log n the largest support and 21111 both contribute for d ≥ 2.
For d = 1 the coefficient of the first family is zero. -/
theorem first (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - (2/5)*log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (c j * cutoff d ^ n * (n:ℝ)^((6*(d:ℝ)+12)/5)))
      atTop (𝓝 (Profile.L d * exp ((-(2*(d:ℝ)+4))*y) + Profile.U d * exp ((-2*(d:ℝ)-3/2)*y))) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (c j * cutoff d ^ n * (n:ℝ)^((6*(d:ℝ)+12)/5)))
      atTop (𝓝 (Profile.L d * exp ((-(2*(d:ℝ)+4))*y) + Profile.U d * exp ((-2*(d:ℝ)-3/2)*y))) := by
  obtain ⟨hr,hl⟩ := law_of_offset (by norm_num : (0:ℝ) < 2/5) hw
  obtain ⟨ht,hp⟩ := profile hd hj hr hl
  exact ⟨Profile.marked_first_limit ht hw,Profile.marked_first_limit hp hw⟩

/-- At 2/3 log n the 21111 lifts and the largest gain-two support both contribute. -/
theorem second (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - (2/3)*log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (c j * cutoff d ^ n * (n:ℝ)^((2*(d:ℝ)+6)/3)))
      atTop (𝓝 (Profile.U d * exp ((-2*(d:ℝ)-3/2)*y) +
        (2 / ((d-1).factorial:ℝ)) * exp ((-2*(d:ℝ))*y))) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (c j * cutoff d ^ n * (n:ℝ)^((2*(d:ℝ)+6)/3)))
      atTop (𝓝 (Profile.U d * exp ((-2*(d:ℝ)-3/2)*y) +
        (2 / ((d-1).factorial:ℝ)) * exp ((-2*(d:ℝ))*y))) := by
  obtain ⟨hr,hl⟩ := law_of_offset (by norm_num : (0:ℝ) < 2/3) hw
  obtain ⟨ht,hp⟩ := profile hd hj hr hl
  exact ⟨Profile.marked_second_limit hd ht hw,Profile.marked_second_limit hd hp hw⟩

#print axioms first
#print axioms second

end FiniteMath.Boundary.Expansion.Window
end
