module

public import Review.ExpansionProof.ProfileBias
public import Review.ExpansionProof.ProfileCompare
public import Review.ExpansionProof.ProfilePolynomial

@[expose] public section

/-! # Transition windows for the actual sums of leading spaces

These are unnormalized column probabilities raised to n and summed on
n − j labels. The bias budget is bounded and need not converge.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology Asymptotics Core Correction
open scoped Classical

abbrev expectedZeros (ρ : ℕ → ℝ) (n : ℕ) : ℝ := n * ρ n

structure Logarithmic (ρ δ : ℕ → ℝ) : Prop where
  nonneg : ∀ᶠ n in atTop, 0 ≤ ρ n
  width : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, expectedZeros ρ n ≤ M * log n
  bias : ∃ T : ℝ, ∀ᶠ n : ℕ in atTop, (n:ℝ) * δ n^2 ≤ T

def largeSum (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ V ∈ Leaders.large (n-j) d, power n (ρ n) (δ n) V

def middleSum (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ V ∈ Leaders.middle (n-j) d, power n (ρ n) (δ n) V

def pieceSum (d j s : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ V ∈ Expansion.Window.markedAt (n-j) d s, power n (ρ n) (δ n) V

def lastSum (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Expansion.Window.markedSum (n-j) d n (ρ n) (δ n)

def total (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  largeSum d j ρ δ n + middleSum d j ρ δ n + lastSum d j ρ δ n

theorem main_eq (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) :
    Expansion.Window.main d j n (ρ n) (δ n) = c j * total d j ρ δ n := rfl

theorem lastSum_eq (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) :
    lastSum d j ρ δ n = ∑ s ∈ sizes d, pieceSum d j s ρ δ n :=
  Expansion.Window.markedSum_sizes ..

@[simp] theorem largeSum_one (j : ℕ) (ρ δ : ℕ → ℝ) : largeSum 1 j ρ δ = 0 := by
  funext n
  rw [largeSum, Leaders.large_empty _ (by decide), sum_empty]
  rfl

/-- Multiplying by the common fair exponential factor preserves all
three tests, even though this factor tends to zero. -/
theorem Window.scale {F G z K : ℕ → ℝ} (hw : Window F G z) (hk : ∀ n, K n ≠ 0) :
    Window (fun n => K n * F n) (fun n => K n * G n) z := by
  have he (H : ℕ → ℝ) : (fun n => K n * H n / K n) = H :=
    funext fun n => mul_div_cancel_left₀ _ (hk n)
  have hn := Eventually.of_forall (f := (atTop : Filter ℕ)) hk
  constructor
  · rw [isLittleO_mul_iff_isLittleO_div hn, he, hw.below]
  · rw [← hw.within]
    simp only [IsTheta, isBigO_mul_iff_isBigO_div hn, he]
  · rw [isLittleO_mul_iff_isLittleO_div hn, he, hw.above]

variable {d j s t : ℕ} {ρ δ : ℕ → ℝ}

theorem cutoff_pos (d : ℕ) : 0 < cutoff d := by unfold cutoff; positivity

private theorem unscale {F G : ℕ → ℝ}
    (h : (fun n => F n / cutoff d ^ n) ~[atTop] G) :
    F =Θ[atTop] (fun n => cutoff d ^ n * G n) := by
  have he : F =ᶠ[atTop] fun n => cutoff d ^ n * (F n / cutoff d ^ n) :=
    .of_forall fun n => (mul_div_cancel₀ _ (pow_pos (cutoff_pos d) n).ne').symm
  exact he.trans_isTheta ((isTheta_refl _ atTop).mul h.isTheta)

namespace Logarithmic

variable (h : Logarithmic ρ δ)

include h

theorem large (d j : ℕ) :
    largeSum d j ρ δ =Θ[atTop] fun n =>
      cutoff d ^ n * Profile.large d n (expectedZeros ρ n) := by
  obtain ⟨M, hw⟩ := h.width
  obtain ⟨T, hb⟩ := h.bias
  refine IsTheta.trans ?_ (unscale (Expansion.Window.large_profile d j h.nonneg hw))
  refine family_theta (j := j) (S := 2*d+4) (fun n => Leaders.large (n-j) d) ?_ h.nonneg hw hb
  intro n V hv
  obtain ⟨hs, ha⟩ := Leaders.mem_large.mp hv
  exact ⟨ha.le, (mem_spanned.mp hs).2.2.symm ▸ cutoff_pos d⟩

theorem middle (hd : 0 < d) (j : ℕ) :
    middleSum d j ρ δ =Θ[atTop] fun n =>
      cutoff d ^ n * Profile.middle d n (expectedZeros ρ n) := by
  obtain ⟨M, hw⟩ := h.width
  obtain ⟨T, hb⟩ := h.bias
  refine IsTheta.trans ?_ (unscale (Expansion.Window.middle_profile hd j h.nonneg hw))
  refine family_theta (j := j) (S := 2*d+3) (fun n => Leaders.middle (n-j) d) ?_ h.nonneg hw hb
  intro n V hv
  obtain ⟨hs, ha, _⟩ := Leaders.mem_middle.mp hv
  exact ⟨ha.le, (mem_spanned.mp hs).2.2.symm ▸ cutoff_pos d⟩

theorem piece (d j s : ℕ) :
    pieceSum d j s ρ δ =Θ[atTop] fun n =>
      cutoff d ^ n * Profile.piece Marked.coeff d s n (expectedZeros ρ n) := by
  obtain ⟨M, hw⟩ := h.width
  obtain ⟨T, hb⟩ := h.bias
  refine IsTheta.trans ?_ (unscale (Expansion.Window.marked_profile_at d j s h.nonneg hw))
  refine family_theta (j := j) (S := s) (fun n => Expansion.Window.markedAt (n-j) d s)
    ?_ h.nonneg hw hb
  intro n V hv
  exact ⟨(Expansion.Window.mem_markedAt.mp hv).2.2.2.le,
    (Expansion.Window.markedAt_fair hv).symm ▸ cutoff_pos d⟩

theorem last (d j : ℕ) :
    lastSum d j ρ δ =Θ[atTop] fun n =>
      cutoff d ^ n * Profile.last Marked.coeff d n (expectedZeros ρ n) := by
  obtain ⟨M, hw⟩ := h.width
  obtain ⟨T, hb⟩ := h.bias
  refine IsTheta.trans ?_ (unscale (Expansion.Window.marked_profile d j h.nonneg hw))
  have hh := family_theta (j := j) (S := 2*d+2) (fun n => markedFamily (n-j) d)
    (fun _ => marked_family_bounds _ d) h.nonneg hw hb
  simp only [← marked_family_sum] at hh
  exact hh

theorem first (hd : 2 ≤ d) (j : ℕ) :
    Window (largeSum d j ρ δ) (middleSum d j ρ δ) (offset (2/5) (expectedZeros ρ)) :=
  ((first_window hd _).scale (K := fun n => cutoff d ^ n)
    (fun n => (pow_pos (cutoff_pos d) n).ne')).congr (h.large d j) (h.middle (by omega) j)

theorem second (hd : 0 < d) (j : ℕ) :
    Window (middleSum d j ρ δ) (lastSum d j ρ δ) (offset (2/3) (expectedZeros ρ)) :=
  ((second_window (marked_pos hd) _).scale (K := fun n => cutoff d ^ n)
    (fun n => (pow_pos (cutoff_pos d) n).ne')).congr (h.middle hd j) (h.last d j)

theorem degrees (hd : 0 < d) (j : ℕ) (hs : s ∈ sizes d) (ht : t ∈ sizes d) (hst : s < t) :
    Window (pieceSum d j t ρ δ) (pieceSum d j s ρ δ)
      (fun n : ℕ => expectedZeros ρ n - log n) :=
  ((degree_window (marked_pos hd s hs) (marked_pos hd t ht) hst _).scale
    (K := fun n => cutoff d ^ n) (fun n => (pow_pos (cutoff_pos d) n).ne')).congr
    (h.piece d j t) (h.piece d j s)

end Logarithmic
end FiniteMath.Boundary.Expansion.Profile
end
