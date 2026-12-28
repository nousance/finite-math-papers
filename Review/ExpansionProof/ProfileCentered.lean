module

public import Review.ExpansionProof.ProfileRegimes
public import Review.ExpansionProof.Window
public import Review.ExpansionProof.WindowMarkedWeights
public import Review.ExpansionProof.Bias

@[expose] public section

/-! # Limits of individual leading families with convergent scaled bias

The active-label coefficient is an exponential sum over distinct signed
spaces divided by the factorial of the number of active labels. This
retains each orientation until after the bias correction is applied.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology Asymptotics Core Correction
open scoped Classical

variable {s d j : ℕ} {ρ δ : ℕ → ℝ} {g r y ξ : ℝ}

def tilted (I : Finset (Space s)) (ξ : ℝ) : ℝ :=
  (∑ V ∈ I, exp (sigma V * ξ)) / s.factorial

def largeCoeff (d : ℕ) (ξ : ℝ) : ℝ := tilted (Leaders.large (2*d+4) d) ξ

def middleCoeff (d : ℕ) (ξ : ℝ) : ℝ := tilted (Leaders.middle (2*d+3) d) ξ

def pieceCoeff (ξ : ℝ) (d s : ℕ) : ℝ := tilted (Expansion.Window.markedAt s d s) ξ

theorem tilted_pos {I : Finset (Space s)} (hi : 0 < I.card) (ξ : ℝ) : 0 < tilted I ξ :=
  div_pos (sum_pos (fun _ _ => exp_pos _) (card_pos.mp hi)) (by positivity)

theorem largeCoeff_pos (hd : 2 ≤ d) (ξ : ℝ) : 0 < largeCoeff d ξ :=
  tilted_pos (Leaders.large_full_pos hd) ξ

theorem middleCoeff_pos (hd : 0 < d) (ξ : ℝ) : 0 < middleCoeff d ξ :=
  tilted_pos (Leaders.middle_full_pos hd) ξ

theorem pieceCoeff_pos (hd : 0 < d) (hs : s ∈ sizes d) (ξ : ℝ) : 0 < pieceCoeff ξ d s := by
  apply tilted_pos
  exact card_pos.mpr ((Expansion.Window.markedAt_nonempty_iff hd).mpr ⟨hs, le_rfl⟩)

@[simp] theorem largeCoeff_zero (d : ℕ) : largeCoeff d 0 = L d := by
  simp [largeCoeff, tilted, Leaders.large_coeff]

@[simp] theorem middleCoeff_zero (hd : 0 < d) : middleCoeff d 0 = U d := by
  simp [middleCoeff, tilted, Leaders.middle_coeff hd]

@[simp] theorem pieceCoeff_zero (d s : ℕ) : pieceCoeff 0 d s = Marked.coeff d s := by
  simp [pieceCoeff, tilted, Expansion.Window.card_markedAt_full, Marked.coeff]

theorem Logarithmic.of_centered (hr : 0 < r)
    (hw : Tendsto (offset r (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Logarithmic ρ δ := by
  obtain ⟨hn, hl⟩ := Expansion.Window.law_of_offset (ρ := ρ) hr hw
  exact ⟨hn, ⟨_, hl⟩, ⟨ξ+1, hb.eventually_le_const (by linarith)⟩⟩

/-- The choice of active labels contributes the support power and its
factorial. The placements themselves need no centering correction for
a fixed column excess j. -/
theorem centered_family (I : Finset (Space s)) (j : ℕ)
    (hI : ∀ V ∈ I, fair V = cutoff d ∧ (active V).card = s ∧ gain V = g)
    (hr : 0 < r) (hw : Tendsto (offset r (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => (((n-j).choose s : ℝ) * ∑ V ∈ I, power n (ρ n) (δ n) V) /
      (cutoff d ^ n * (n:ℝ)^(growth s g r)))
      atTop (𝓝 (tilted I ξ * exp ((g-s)*y))) := by
  have hn := (Logarithmic.of_centered hr hw hb).nonneg
  have hV (V : Space s) (hv : V ∈ I) :
      Tendsto (fun n : ℕ => power n (ρ n) (δ n) V /
        (cutoff d ^ n * (n:ℝ)^(r*(g-s))))
        atTop (𝓝 (exp ((g-s)*y) * exp (sigma V * ξ))) := by
    obtain ⟨hf, hs, hg⟩ := hI V hv
    have hp : 0 < fair V := by rw [hf]; exact cutoff_pos d
    have ht := bias_centered (a := r) (V := V) hp hn hw hb
    simpa only [power, hf, hs, hg, biasExponent, exp_add] using ht
  have h := (shifted (Partition.leading_choose s) j).mul
    (tendsto_finsetSum (a := fun V => exp ((g-s)*y) * exp (sigma V * ξ)) I hV)
  rw [← mul_sum, show (1 / (s.factorial:ℝ)) * (exp ((g-s)*y) *
      ∑ V ∈ I, exp (sigma V * ξ)) = tilted I ξ * exp ((g-s)*y) by unfold tilted; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  rw [← sum_div, div_mul_div_comm, show growth s g r = (s:ℝ) + r*(g-s) by unfold growth; ring,
    Real.rpow_add (by positivity : 0 < (n:ℝ)), Real.rpow_natCast]
  ring

theorem large_centered (d j : ℕ) (hr : 0 < r)
    (hw : Tendsto (offset r (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => largeSum d j ρ δ n /
      (cutoff d ^ n * (n:ℝ)^(growth (2*d+4) 0 r)))
      atTop (𝓝 (largeCoeff d ξ * exp (-(2*(d:ℝ)+4)*y))) := by
  have h := centered_family (d := d) (g := 0) (Leaders.large (2*d+4) d) j
    (fun _ hv => ⟨(mem_spanned.mp (Leaders.mem_large.mp hv).1).2.2,
      (Leaders.mem_large.mp hv).2, Leaders.gain_large hv⟩) hr hw hb
  rw [show 0-((2*d+4:ℕ):ℝ) = -(2*(d:ℝ)+4) by push_cast; ring] at h
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [largeSum]
  exact congrArg (fun z => z / _) (Leaders.sum_large (pos_neg_sum (ρ n) (δ n))
    (n-j) d (fun a => a^n)).symm

theorem middle_centered (d j : ℕ) (hr : 0 < r)
    (hw : Tendsto (offset r (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => middleSum d j ρ δ n /
      (cutoff d ^ n * (n:ℝ)^(growth (2*d+3) (3/2) r)))
      atTop (𝓝 (middleCoeff d ξ * exp ((-2*(d:ℝ)-3/2)*y))) := by
  have h := centered_family (d := d) (g := 3/2) (Leaders.middle (2*d+3) d) j
    (fun _ hv => ⟨(mem_spanned.mp (Leaders.mem_middle.mp hv).1).2.2,
      (Leaders.mem_middle.mp hv).2⟩) hr hw hb
  rw [show 3/2-((2*d+3:ℕ):ℝ) = -2*(d:ℝ)-3/2 by push_cast; ring] at h
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [middleSum]
  exact congrArg (fun z => z / _) (Leaders.sum_middle (pos_neg_sum (ρ n) (δ n))
    (n-j) d (fun a => a^n)).symm

theorem piece_centered (d j s : ℕ) (hr : 0 < r)
    (hw : Tendsto (offset r (expectedZeros ρ)) atTop (𝓝 y))
    (hb : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => pieceSum d j s ρ δ n /
      (cutoff d ^ n * (n:ℝ)^(growth s 2 r)))
      atTop (𝓝 (pieceCoeff ξ d s * exp ((2-(s:ℝ))*y))) := by
  have h := centered_family (d := d) (g := 2) (Expansion.Window.markedAt s d s) j
    (fun _ hv => ⟨Expansion.Window.markedAt_fair hv, (Expansion.Window.mem_markedAt.mp hv).2.2.2,
      (Expansion.Window.mem_markedAt.mp hv).2.2.1⟩) hr hw hb
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [pieceSum, Expansion.Window.power_markedAt (n-j)]

end FiniteMath.Boundary.Expansion.Profile
end
