module

public import Review.ExpansionProof.Profile

@[expose] public section

/-! # The terms of the sharpness example at defect two -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Filter Real Topology Expansion Expansion.Correction Expansion.Profile
open scoped Classical

variable {ρ : ℕ → ℝ}

private theorem centre (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (offset (2/3) (expectedZeros ρ)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' (hρ.mono fun n hn => ?_)
  simp only [offset, expectedZeros, hn, sub_self]

theorem sharp_middle (j : ℕ) (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => middleSum 2 j ρ (fun _ => 0) n / (cutoff 2 ^ n * (n:ℝ)^(10/3:ℝ)))
      atTop (𝓝 (2/3)) := by
  have h := middle_centered (δ := fun _ => 0) (ξ := 0) 2 j (by norm_num) (centre hρ) (by simp)
  rw [middleCoeff_zero (by decide)] at h
  norm_num [growth, U] at h
  norm_num
  exact h

theorem sharp_piece (j : ℕ) (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => pieceSum 2 j 6 ρ (fun _ => 0) n / (cutoff 2 ^ n * (n:ℝ)^(10/3:ℝ)))
      atTop (𝓝 2) := by
  have h := piece_centered (δ := fun _ => 0) (ξ := 0) 2 j 6 (by norm_num) (centre hρ) (by simp)
  have h₆ : Marked.coeff 2 6 = 2 := by
    norm_num [Marked.coeff_top (d := 2) (by decide), Nat.factorial]
  rw [pieceCoeff_zero, h₆] at h
  norm_num [growth] at h
  norm_num
  exact h

def sharpSum (j : ℕ) (ρ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ V ∈ Leaders.sharp (n-j), power n (ρ n) 0 V

private theorem c_pos (j : ℕ) : 0 < c j := by unfold c; split <;> norm_num

theorem sharp_sum (j : ℕ) (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => sharpSum j ρ n / (cutoff 2 ^ n * (n:ℝ)^3)) atTop (𝓝 (8/3)) := by
  refine (Expansion.Window.sharp_normalized j hρ).congr fun n => ?_
  rw [Expansion.Window.sharpTerm, mul_div_mul_left _ _ (c_pos j).ne', div_div]
  rfl

/-- Everything else is of order at most n^(8/3). -/
theorem sharp_rest (j : ℕ) (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) (tail : Bool) :
    Tendsto (fun n : ℕ => (remainder tail 2 j ρ (fun _ => 0) n - total 2 j ρ (fun _ => 0) n -
      sharpSum j ρ n) / (cutoff 2 ^ n * (n:ℝ)^3)) atTop (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := Expansion.Window.central_error Expansion.Window.lower
    Expansion.Window.upper j hρ
  have h₆ : Marked.coeff 2 6 = 2 := by
    norm_num [Marked.coeff_top (d := 2) (by decide), Nat.factorial]
  have hm := (Expansion.Window.main_critical_of_coeff h₆ j hρ).eventually
    (gt_mem_nhds (by norm_num : (8/3:ℝ) < 3))
  have h₀ : Tendsto (fun n : ℕ => 3 * K * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
        tendsto_natCast_atTop_atTop).const_mul (3*K)
  refine squeeze_zero_norm' ?_ h₀
  filter_upwards [h, hm, eventually_gt_atTop 0] with n ⟨hpos, ht, hp⟩ hn hn'
  have hx : (0:ℝ) < n := by exact_mod_cast hn'
  have hc := c_pos j
  have hb : 0 < cutoff 2 ^ n := pow_pos (cutoff_pos 2) n
  let M := Expansion.Window.main 2 j n (ρ n) 0
  let Q := Expansion.Window.sharpTerm j n (ρ n) 0
  let W := if tail then tailR 2 j n (ρ n) 0 else pointR 2 j n (ρ n) 0
  have hW : |W / M - (1 + Q / M)| ≤ K * (n:ℝ)^(-(2/3:ℝ)) := by
    unfold W
    cases tail
    · exact hp
    · exact ht
  have h₁ : |W - M - Q| ≤ K * (n:ℝ)^(-(2/3:ℝ)) * M := by
    have he : W / M - (1 + Q / M) = (W - M - Q) / M := by
      have : M ≠ 0 := hpos.ne'
      field_simp
      ring
    rwa [he, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hW
  have h₂ : M ≤ 3 * (n:ℝ)^(10/3:ℝ) * (c j * cutoff 2 ^ n) := by
    have := (div_lt_iff₀ (by positivity)).mp hn
    exact ((div_lt_iff₀ (by positivity)).mp this).le
  have h₃ : remainder tail 2 j ρ (fun _ => 0) n - total 2 j ρ (fun _ => 0) n - sharpSum j ρ n =
      (W - M - Q) / c j := by
    have hM : M = c j * total 2 j ρ (fun _ => 0) n := main_eq 2 j ρ (fun _ => 0) n
    have hQ : Q = c j * sharpSum j ρ n := rfl
    rw [hM, hQ, sub_div, sub_div, mul_div_cancel_left₀ _ hc.ne', mul_div_cancel_left₀ _ hc.ne']
    rfl
  have h₄ : (n:ℝ)^(-(2/3:ℝ)) * (n:ℝ)^(10/3:ℝ) = (n:ℝ)^(-(1/3):ℝ) * (n:ℝ)^3 := by
    rw [← rpow_natCast, ← rpow_add hx, ← rpow_add hx]
    norm_num
  rw [h₃, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hc,
    abs_of_pos (by positivity : 0 < cutoff 2 ^ n * (n:ℝ)^3), div_div,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ K * (n:ℝ)^(-(2/3:ℝ)) * (3 * (n:ℝ)^(10/3:ℝ) * (c j * cutoff 2 ^ n)) :=
      h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = 3 * K * ((n:ℝ)^(-(2/3:ℝ)) * (n:ℝ)^(10/3:ℝ)) * (c j * cutoff 2 ^ n) := by ring
    _ = _ := by rw [h₄]; ring

end FiniteMath.Boundary.Explicit
end
