module

public import Review.ExpansionProof.ProfileRatios

@[expose] public section

/-! # Rank remainders inside and outside the three windows

Both rank events have the same profiles. A convergent scaled bias
changes the coefficients through exponential sums over orientations.
Bounded bias suffices for the comparisons between the windows.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology Asymptotics Core Correction

variable {d j : ℕ} {ρ δ : ℕ → ℝ} {y ξ : ℝ}

/-- Subtract the strict terms and divide out the multiplicity of the
principal side. True selects the tail and false selects the point. -/
def remainder (tail : Bool) (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if tail then tailR d j n (ρ n) (δ n) else pointR d j n (ρ n) (δ n)) / c j

theorem Logarithmic.remainder_equivalent (h : Logarithmic ρ δ) (hd : 0 < d)
    (hj : 2 ≤ d+j) (tail : Bool) :
    remainder tail d j ρ δ ~[atTop] total d j ρ δ := by
  obtain ⟨M, hw⟩ := h.width
  obtain ⟨_, ht, hp⟩ := Expansion.Window.relative.sequence hd hj
    (Expansion.Window.density_small h.nonneg hw) h.nonneg h.bias
  apply isEquivalent_of_tendsto_one
  cases tail
  · exact hp.congr fun n => by rw [Pi.div_apply, remainder, div_div, main_eq]; rfl
  · exact ht.congr fun n => by rw [Pi.div_apply, remainder, div_div, main_eq]; rfl

/-- Single statement transferring any family equivalent, including the
four regimes and the bounded windows in ProfileRegimes, to either event. -/
theorem Logarithmic.rank_iff (h : Logarithmic ρ δ) (hd : 0 < d) (hj : 2 ≤ d+j)
    (tail : Bool) (F : ℕ → ℝ) :
    remainder tail d j ρ δ ~[atTop] F ↔ total d j ρ δ ~[atTop] F := by
  have he := h.remainder_equivalent hd hj tail
  exact ⟨he.symm.trans, he.trans⟩

theorem rank_first (hd : 0 < d) (hj : 2 ≤ d+j) (tail : Bool)
    (hw : Tendsto (offset (2/5) (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => remainder tail d j ρ δ n /
      (cutoff d ^ n * (n:ℝ)^((6*(d:ℝ)+12)/5))) atTop
      (𝓝 (largeCoeff d ξ * exp (-(2*(d:ℝ)+4)*y) +
        middleCoeff d ξ * exp ((-2*(d:ℝ)-3/2)*y))) := by
  have h := Logarithmic.of_centered (by norm_num : 0 < (2/5:ℝ)) hw hb
  have he : total d j ρ δ ~[atTop] (largeSum d j ρ δ + middleSum d j ρ δ) := by
    by_cases hd' : 2 ≤ d
    · exact (h.in_first hd' j (hw.isBigO_one ℝ)).2
    have hd' : d = 1 := by omega
    rw [hd', largeSum_one, zero_add]
    exact h.between_first_second (by decide : 0 < 1) j (Or.inl rfl)
      (offset_before (by norm_num) (hw.isBigO_one ℝ))
  have hr := (h.remainder_equivalent hd hj tail).trans he
  obtain ⟨hl, hu⟩ := first_scales d j hw hb
  refine (hr.div (IsEquivalent.refl (u := fun n : ℕ =>
    cutoff d ^ n * (n:ℝ)^((6*(d:ℝ)+12)/5)))).tendsto_nhds_iff.mpr ?_
  simpa only [Pi.div_def, Pi.add_def, add_div] using hl.add hu

theorem rank_second (hd : 0 < d) (hj : 2 ≤ d+j) (tail : Bool)
    (hw : Tendsto (offset (2/3) (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => remainder tail d j ρ δ n /
      (cutoff d ^ n * (n:ℝ)^((2*(d:ℝ)+6)/3))) atTop
      (𝓝 (middleCoeff d ξ * exp ((-2*(d:ℝ)-3/2)*y) +
        pieceCoeff ξ d (2*d+2) * exp ((-2*(d:ℝ))*y))) := by
  have h := Logarithmic.of_centered (by norm_num : 0 < (2/3:ℝ)) hw hb
  have hr := (h.remainder_equivalent hd hj tail).trans (h.in_second hd j (hw.isBigO_one ℝ)).2
  obtain ⟨hu, hv⟩ := second_scales d j hw hb
  refine (hr.div (IsEquivalent.refl (u := fun n : ℕ =>
    cutoff d ^ n * (n:ℝ)^((2*(d:ℝ)+6)/3)))).tendsto_nhds_iff.mpr ?_
  simpa only [Pi.div_def, Pi.add_def, add_div] using hu.add hv

theorem rank_last (hd : 0 < d) (hj : 2 ≤ d+j) (tail : Bool)
    (hw : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => remainder tail d j ρ δ n / (cutoff d ^ n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * poly (pieceCoeff ξ) d (exp (-y)))) := by
  have h := Logarithmic.of_centered (ρ := ρ) (y := y) zero_lt_one (by rwa [offset_one]) hb
  have hr := (h.remainder_equivalent hd hj tail).trans (h.in_third hd j (hw.isBigO_one ℝ)).1
  exact (hr.div (IsEquivalent.refl (u := fun n : ℕ =>
    cutoff d ^ n * (n:ℝ)^2))).tendsto_nhds_iff.mpr (last_centered d j hw hb)

end FiniteMath.Boundary.Expansion.Profile
end
