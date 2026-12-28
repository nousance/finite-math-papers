module

public import Review.ExpansionProof.WindowProfileLeaders
public import Review.ExpansionProof.WindowMarked

@[expose] public section

/-! # Equation (18.1) for the actual sum of leading families

No convergence of nρ / log n is needed. Each number of active labels
has a relative estimate, and the targets are nonnegative, so the
estimates can be added even where different powers are comparable.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Filter Real Topology Asymptotics Core Correction
open scoped Classical

variable {d j : ℕ} {ρ : ℕ → ℝ} {L : ℝ}

theorem marked_profile_at (d j s : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    (fun n => (∑ V ∈ markedAt (n-j) d s, power n (ρ n) 0 V) / cutoff d ^ n)
      ~[atTop] (fun n => Profile.piece Marked.coeff d s n (n * ρ n)) := by
  have h := family_profile (d := d) (j := j) (g := 2) (s := s)
    (fun n => markedAt (n-j) d s)
    (fun _ _ hv => ⟨markedAt_fair hv, (mem_markedAt.mp hv).2.2.2, (mem_markedAt.mp hv).2.2.1⟩)
    (fun n => card_markedAt (n-j) d s) hr hw
  refine h.congr_right (.of_forall fun n => ?_)
  dsimp only [Profile.piece, Marked.coeff]
  rw [mul_comm]

private theorem piece_nonneg (d s n : ℕ) (l : ℝ) :
    0 ≤ Profile.piece Marked.coeff d s n l := by
  unfold Profile.piece Marked.coeff Profile.x
  positivity

private theorem last_nonneg (d n : ℕ) (l : ℝ) :
    0 ≤ Profile.last Marked.coeff d n l := by
  rw [Profile.last_eq_sum]
  exact sum_nonneg fun _ _ => piece_nonneg ..

private theorem large_nonneg (d n : ℕ) (l : ℝ) : 0 ≤ Profile.large d n l := by
  unfold Profile.large Profile.x
  exact mul_nonneg (Profile.L_nonneg d) (by positivity)

private theorem middle_nonneg (d n : ℕ) (l : ℝ) : 0 ≤ Profile.middle d n l := by
  unfold Profile.middle Profile.U Profile.x
  positivity

theorem marked_profile (d j : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    (fun n => markedSum (n-j) d n (ρ n) 0 / cutoff d ^ n)
      ~[atTop] (fun n => Profile.last Marked.coeff d n (n * ρ n)) := by
  simp only [markedSum_sizes, sum_div (Profile.sizes d), Profile.last_eq_sum]
  exact equivalent_sum (Profile.sizes d)
    (fun s n => (∑ V ∈ markedAt (n-j) d s, power n (ρ n) 0 V) / cutoff d ^ n)
    (fun s n => Profile.piece Marked.coeff d s n (n * ρ n))
    (fun _ _ _ => piece_nonneg ..) (fun s _ => marked_profile_at d j s hr hw)

theorem main_equivalent (hd : 0 < d) (j : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    (fun n => main d j n (ρ n) 0 / (c j * cutoff d ^ n))
      ~[atTop] (fun n => Profile.value Marked.coeff d n (n * ρ n)) := by
  have hc : c j ≠ 0 := by unfold c; split <;> norm_num
  have hlarge := large_profile d j hr hw
  have hmiddle := middle_profile hd j hr hw
  have hmarked := marked_profile d j hr hw
  have hpair := IsEquivalent.add_add_of_nonneg (fun _ => large_nonneg ..)
    (fun _ => middle_nonneg ..) hlarge hmiddle
  simp only [main, mul_div_mul_left _ _ hc, add_div, Profile.value]
  exact IsEquivalent.add_add_of_nonneg
    (fun _ => add_nonneg (large_nonneg ..) (middle_nonneg ..))
    (fun _ => last_nonneg ..) hpair hmarked

theorem main_profile (hd : 0 < d) (_hj : 2 ≤ d+j)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    Tendsto (fun n => (main d j n (ρ n) 0 / (c j * cutoff d ^ n)) /
      Profile.value Marked.coeff d n (n * ρ n)) atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp (main_equivalent hd j hr hw)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (large_nonneg ..) (Profile.middle_pos _ hn _))
    (last_nonneg ..)).ne'

end FiniteMath.Boundary.Expansion.Window
end
