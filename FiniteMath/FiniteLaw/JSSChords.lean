module

public import FiniteMath.FiniteLaw.JSSReduce
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation of phases and a uniform gap for two positive weights

All distances are ordinary chord lengths. A positive lower bound on
the distance between two phases gives a loss for the weighted average.
-/

noncomputable section
namespace JSS
open Finset

theorem chord_pow {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) :
    ‖z ^ i - 1‖ ≤ (i : ℝ) * ‖z - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, show z^i*z - 1 = z^i*(z-1) + (z^i-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, Nat.cast_succ]
    linarith

theorem chord_lower {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : ‖z‖ = 1)
    (hne : z ≠ 1) (hpow : z ^ N = 1) :
    1 / (N : ℝ) ≤ ‖z - 1‖ := by
  have hsum : ∑ i ∈ range N, z^i = 0 := by
    have h := geom_sum_mul z N
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN', mul_comm ‖z-1‖]
  apply le_of_mul_le_mul_left _ hN'
  rw [mul_one]
  calc
    (N : ℝ) = ‖∑ i ∈ range N, (z^i - 1)‖ := by
      simp [Finset.sum_sub_distrib, hsum]
    _ ≤ ∑ i ∈ range N, ‖z^i - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range N, (N:ℝ) * ‖z-1‖ := by
      apply sum_le_sum
      intro i hi
      refine (chord_pow hz i).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (norm_nonneg _)
    _ = _ := by simp

private theorem pair_loss {z t : ℂ} {u v R : ℝ} (hz : ‖z‖ = 1) (ht : ‖t‖ = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : 0 ≤ R) (h : R ≤ ‖z-t‖) :
    ‖(u : ℂ)*z + (v : ℂ)*t‖ ≤ u + v - min u v * R^2 / 4 := by
  let p := min u v
  have hp : 0 ≤ p := le_min hu hv
  have h₁ : 0 ≤ u-p := sub_nonneg.mpr (min_le_left _ _)
  have h₂ : 0 ≤ v-p := sub_nonneg.mpr (min_le_right _ _)
  have h₃ : ‖z+t‖ ≤ 2 - R ^ 2 / 4 := by
    have he := parallelogram_law_with_norm ℂ z t
    rw [hz, ht] at he
    nlinarith only [he, pow_le_pow_left₀ hR h 2, sq_nonneg (2 - ‖z+t‖)]
  have he : (u : ℂ)*z + (v : ℂ)*t = ((↑(u-p) : ℂ)*z + (↑(v-p) : ℂ)*t) + p*(z+t) := by
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₁,
    abs_of_nonneg h₂, abs_of_nonneg hp, hz, ht, mul_one]
  change _ ≤ u + v - p*R^2/4
  linarith only [mul_le_mul_of_nonneg_left h₃ hp]

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem sum_le_mass (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ x, 0 < w x)
    (hz : ∀ x, ‖z x‖ = 1) (S : Finset ι) :
    ‖∑ x ∈ S, (w x : ℂ) * z x‖ ≤ ∑ x ∈ S, w x := by
  refine (norm_sum_le S _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw x)]

theorem weighted_chord_gap (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ x, 0 < w x)
    (hsum : ∑ x, w x = 1) (hz : ∀ x, ‖z x‖ = 1) {x y : ι} (hxy : x ≠ y)
    {R : ℝ} (hR : 0 ≤ R) (h : R ≤ ‖z x - z y‖) :
    ‖∑ x, (w x : ℂ) * z x‖ ≤ 1 - min (w x) (w y) * R^2 / 4 := by
  classical
  let S : Finset ι := {x,y}
  have hm : ∑ i ∈ univ \ S, w i = 1 - (w x + w y) := by
    have h' := sum_sdiff (f := w) (subset_univ S)
    rw [hsum, show S = {x,y} from rfl, sum_pair hxy] at h'
    exact eq_sub_of_add_eq h'
  rw [← sum_sdiff (f := fun i => (w i : ℂ)*z i) (subset_univ S)]
  refine (norm_add_le _ _).trans ((add_le_add (d := w x + w y - min (w x) (w y) * R^2 / 4)
    (sum_le_mass w z hw hz (univ \ S)) ?_).trans ?_)
  · rw [show S = {x,y} from rfl, sum_pair hxy]
    exact pair_loss (hz x) (hz y) (hw x).le (hw y).le hR h
  · rw [hm]
    exact le_of_eq (by ring)

variable {q J i r b : ℕ} [Fact q.Prime]

theorem bias_nonneg (w : ι → ℝ) (a : ι → ℤ_[q]) (χ : AddChar (G q J r) ℂ)
    (v : G q J r) : 0 ≤ bias w a χ v := norm_nonneg _

theorem bias_le_one {w : ι → ℝ} (a : ι → ℤ_[q]) (hw : ∀ x, 0 < w x)
    (hsum : ∑ x, w x = 1) (χ : AddChar (G q J r) ℂ) (v : G q J r) :
    bias w a χ v ≤ 1 :=
  (sum_le_mass w (fun x => χ ((PadicInt.toZModPow J (a x)).val • v))
    hw (fun _ => AddChar.norm_apply _ _) univ).trans_eq hsum

theorem bias_reduce (w : ι → ℝ) (a : ι → ℤ_[q]) (h : i ≤ J)
    (χ : AddChar (G q i r) ℂ) (v : G q J r) :
    bias w a (χ.compAddMonoidHom (reduce h)) v = bias w a χ (reduce h v) := by
  simp only [bias, AddChar.compAddMonoidHom_apply, reduce_nsmul_toZModPow]

theorem Quiet.restrict {w : ι → ℝ} {a : ι → ℤ_[q]} {ρ : ℝ}
    {V : Fin b → G q J r} (hq : Quiet w a ρ V) (h : i ≤ J) :
    Quiet w a ρ (fun t => reduce h (V t)) := by
  intro χ hχ
  have hp : χ.compAddMonoidHom (reduce h) ≠ (0 : AddChar (G q J r) ℂ) := by
    obtain ⟨x, hx⟩ := AddChar.ne_zero_iff.mp hχ
    obtain ⟨v, rfl⟩ := reduce_surjective h x
    exact AddChar.ne_zero_iff.mpr ⟨v, hx⟩
  simpa only [bias_reduce] using hq _ hp

end JSS
