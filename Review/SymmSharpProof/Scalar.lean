module

public import Review.SymmCountStructureProof.Scalar

@[expose] public section

/-! # A strict saving by trimming both borders

The two inequalities on the rank sum give complementary quadratic bounds.
Neither has to be sharp at the exceptional point `d = s/4`. A cross-rank
constraint passes to every pair of subspaces, so we may choose the
dimension before assigning the labels.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp

/-- Distance from the two endpoint dimensions. -/
def margin (s d : ℝ) : ℝ := min d (s/2-d)

/-- Saving in the exponent before trimming. -/
def raw (s d : ℝ) : ℝ :=
  if 5*d ≤ s then d*(s-d)/2 else (d*(s-d) - (s/2-d)^2)/2

theorem scalar_raw {s d k δ e r : ℝ} (hd : 0 ≤ d) (hds : 2*d ≤ s)
    (hδ : 0 ≤ δ) (hδk : δ ≤ k) (he₁ : e ≤ 2*d) (he₂ : e ≤ s-k-δ)
    (hr : 0 ≤ r) (hkr : d ≤ k+r) :
    2 * raw s d - r*s ≤ k*(s-d) + δ*(s-k+d-δ-2*e) := by
  have hs : 0 ≤ s := by linarith
  have hrs : 0 ≤ r*s := mul_nonneg hr hs
  have quad : k*(s-d) + δ*(δ-(s-k-d)) ≤ k*(s-d) + δ*(s-k+d-δ-2*e) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hδ) _
  unfold raw
  split_ifs with small
  · by_cases h : 2*k ≤ s-d
    · have aux : k*(s-d) + δ*(s-k-δ-3*d) ≤ k*(s-d) + δ*(s-k+d-δ-2*e) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hδ) _
      refine le_trans ?_ aux
      rcases le_total k d with hkd | hdk
      · nlinarith only [mul_nonneg hδ (by linarith : 0 ≤ s-k-δ-3*d),
          mul_nonneg (by linarith : 0 ≤ k+r-d) (by linarith : 0 ≤ s-d), mul_nonneg hr hd]
      · have h₁ := mul_le_mul_of_nonneg_left (by linarith : 2*(d-k) ≤ s-k-δ-3*d) hδ
        have h₂ := mul_le_mul_of_nonpos_right hδk (by linarith : 2*(d-k) ≤ 0)
        nlinarith only [h₁, h₂, hrs, mul_nonneg (sub_nonneg.2 hdk) (by linarith : 0 ≤ s-d-2*k)]
    · -- For singular tables the kernel may exceed d.
      refine le_trans ?_ quad
      have h₁ := mul_le_mul_of_nonneg_left (by linarith : -(s-d)/2 ≤ -(s-k-d)) hδ
      nlinarith only [hrs, h₁, sq_nonneg (δ-(s-d)/4),
        mul_nonneg (by linarith : 0 ≤ 2*k-(s-d)) (by linarith : 0 ≤ s-d),
        mul_nonneg (by linarith : 0 ≤ 7*(s-d)-16*d) (by linarith : 0 ≤ s-d)]
  · refine le_trans ?_ quad
    have aux : 0 ≤ (k-d)*(s-d+δ)+r*s := by
      rcases le_total k d with hkd | hdk
      · nlinarith only [mul_nonneg (by linarith : 0 ≤ k+r-d) hs,
          mul_nonneg (by linarith : 0 ≤ d-k) (by linarith : 0 ≤ d-δ)]
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 hdk) (by linarith)) hrs
    nlinarith only [aux, sq_nonneg (δ-(s/2-d))]

theorem encoding_raw {s d k δ g e r : ℝ} (hd : 0 ≤ d) (hds : 2*d ≤ s)
    (hδ : 0 ≤ δ) (hδk : δ ≤ k) (hg : g+k+δ = s) (he₁ : e ≤ 2*d) (he₂ : e ≤ g)
    (hr : 0 ≤ r) (hkr : d ≤ k+r) :
    g*(g+1)/2 + δ*(g+e) + δ*(δ+1) + (k-δ)*(s-k+d)/2 ≤
      s^2/2 - raw s d + r*s/2 + s := by
  have h := scalar_raw hd hds hδ hδk he₁ (show e ≤ s-k-δ by linarith) hr hkr
  obtain rfl : g = s-k-δ := by linarith
  nlinarith

/-- One pair of trims works for the full collection of pivots. The
rounding loss of at most s/2 is linear, including when s < 5. -/
theorem choose_width {s d : ℕ} (hd : 2*d ≤ s) :
    ∃ a ≤ d, (d:ℝ)*s/4 + s*margin s d/50 ≤ raw s a + s/2 := by
  have ds : 2*(d:ℝ) ≤ s := by exact_mod_cast hd
  have s0 : (0:ℝ) ≤ s := by positivity
  have d0 : (0:ℝ) ≤ d := by positivity
  have m₁ : margin s d ≤ d := min_le_left _ _
  have m₂ : margin s d ≤ (s:ℝ)/2-d := min_le_right _ _
  by_cases lo : 5*(d:ℝ) ≤ s
  · refine ⟨d, le_rfl, ?_⟩
    rw [raw, ite_eq_left lo]
    nlinarith [mul_le_mul_of_nonneg_left m₁ s0]
  by_cases hi : 3*(s:ℝ) ≤ 10*d
  · refine ⟨d, le_rfl, ?_⟩
    rw [raw, ite_eq_right lo]
    nlinarith only [s0, mul_le_mul_of_nonneg_left m₂ s0,
      mul_nonneg (by linarith : 0 ≤ 2*(d:ℝ)-s/2-s/25) (by linarith : 0 ≤ (s:ℝ)/2-d)]
  · have lo' : s < 5*d := by exact_mod_cast not_le.1 lo
    refine ⟨s/5, by omega, ?_⟩
    have a₁ : 5*↑(s/5:ℕ) ≤ (s:ℝ) := by exact_mod_cast (by omega : 5*(s/5) ≤ s)
    have a₂ : (s:ℝ) ≤ 5*↑(s/5:ℕ)+5 := by exact_mod_cast (by omega : s ≤ 5*(s/5)+5)
    rw [raw, ite_eq_left a₁]
    have trim : 2*(s:ℝ)^2/25 ≤ ↑(s/5:ℕ)*(s-↑(s/5:ℕ))/2 + (s:ℝ)/2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (s:ℝ)/5-↑(s/5:ℕ))
        (by positivity : 0 ≤ (s:ℝ)/5+↑(s/5:ℕ))]
    have m : margin s d ≤ (s:ℝ)/4 := by linarith
    nlinarith only [trim, mul_le_mul_of_nonneg_left m s0,
      mul_le_mul_of_nonneg_left (not_le.1 hi).le s0]

end FiniteMath.SymmWeight.Sharp
