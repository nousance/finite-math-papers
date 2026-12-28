module

public import Review.ExpansionProof.ProfileLimit
public import Review.ExpansionProof.ProfileWindow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Profiles in the first two windows

A type of size `s` and gain `g` has log weight `exponent s g n l`
apart from its coefficient. Along a logarithmic window this separates
into a power of n and a bounded displacement.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology

def exponent (s : ℕ) (g : ℝ) (n : ℕ) (l : ℝ) : ℝ :=
  (s:ℝ) * (log n - l) + g*l

def growth (s : ℕ) (g r : ℝ) : ℝ := (s:ℝ)*(1-r) + g*r

variable {P : ℕ → ℕ → ℝ} {n d s : ℕ} {l F R : ℕ → ℝ} {a b c g r y : ℝ}

theorem large_exp (d : ℕ) (hn : 0 < n) (t : ℝ) :
    large d n t = L d * exp (exponent (2*d+4) 0 n t) := by
  rw [large, x_eq_exp hn, exponent, zero_mul, add_zero, exp_natCast_mul]

theorem middle_exp (d : ℕ) (hn : 0 < n) (t : ℝ) :
    middle d n t = U d * exp (exponent (2*d+3) (3/2) n t) := by
  rw [middle, x_eq_exp hn, exponent, exp_add, exp_natCast_mul, mul_assoc, div_mul_eq_mul_div]

theorem piece_exp (P : ℕ → ℕ → ℝ) (d s : ℕ) (hn : 0 < n) (t : ℝ) :
    piece P d s n t = P d s * exp (exponent s 2 n t) := by
  rw [piece, x_eq_exp hn, exponent, exp_add, exp_natCast_mul]
  ring

private theorem scale_id (hn : 0 < n) (t b : ℝ) :
    a * exp t / (n:ℝ)^b = a * exp (t - b * log n) := by
  rw [rpow_def_of_pos (by positivity : 0 < (n:ℝ)), exp_sub, mul_comm b, mul_div_assoc]

theorem main_scale (hw : Tendsto (offset r l) atTop (𝓝 y))
    (hf : ∀ n, 0 < n → F n = a * exp (exponent s g n (l n))) (he : growth s g r = b) :
    Tendsto (fun n : ℕ => F n / (n:ℝ)^b) atTop (𝓝 (a * exp ((g-(s:ℝ))*y))) := by
  refine ((hw.const_mul (g-(s:ℝ))).rexp.const_mul a).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hf n hn, scale_id hn, ← he]
  unfold offset exponent growth
  ring_nf

theorem smaller_scale (hw : Tendsto (offset r l) atTop (𝓝 y))
    (hf : ∀ n, 0 < n → F n = a * exp (exponent s g n (l n))) (he : growth s g r < b) :
    Tendsto (fun n : ℕ => F n / (n:ℝ)^b) atTop (𝓝 0) := by
  have hz := tendsto_exp_atBot.comp (log_nat.const_mul_atTop_of_neg (sub_neg.mpr he))
  have h := ((hw.const_mul (g-(s:ℝ))).rexp.mul hz).const_mul a
  rw [mul_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hf n hn, scale_id hn]
  simp only [Function.comp_apply, ← exp_add, offset, exponent, growth]
  ring_nf

private theorem last_scale_first (P : ℕ → ℕ → ℝ) (d : ℕ)
    (hw : Tendsto (offset (2/5) l) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => last P d n (l n) / (n:ℝ)^((6*(d:ℝ)+12)/5)) atTop (𝓝 0) := by
  have h (s : ℕ) (hs : s ∈ sizes d) :
      Tendsto (fun n : ℕ => piece P d s n (l n) / (n:ℝ)^((6*(d:ℝ)+12)/5)) atTop (𝓝 0) := by
    refine smaller_scale hw (fun n hn => piece_exp P d s hn (l n)) ?_
    have hle : (s:ℝ) ≤ 2*(d:ℝ)+2 := by exact_mod_cast (mem_sizes.mp hs).2
    unfold growth
    linarith
  simpa only [last_eq_sum, sum_div, sum_const_zero] using
    tendsto_finsetSum (a := fun _ => (0:ℝ)) (sizes d) h

private theorem last_scale_second (P : ℕ → ℕ → ℝ) (d : ℕ)
    (hw : Tendsto (offset (2/3) l) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => last P d n (l n) / (n:ℝ)^((2*(d:ℝ)+6)/3))
      atTop (𝓝 (P d (2*d+2) * exp ((-2*(d:ℝ))*y))) := by
  let A := P d (2*d+2) * exp ((-2*(d:ℝ))*y)
  have h (s : ℕ) (hs : s ∈ sizes d) :
      Tendsto (fun n : ℕ => piece P d s n (l n) / (n:ℝ)^((2*(d:ℝ)+6)/3))
        atTop (𝓝 (if s = 2*d+2 then A else 0)) := by
    split
    · subst s
      have he : 2 - ((2*d+2 : ℕ):ℝ) = -2*(d:ℝ) := by push_cast; ring
      unfold A
      rw [← he]
      exact main_scale hw (fun n hn => piece_exp P d _ hn (l n)) (by unfold growth; push_cast; ring)
    · rename_i hne
      refine smaller_scale hw (fun n hn => piece_exp P d s hn (l n)) ?_
      have hlt : (s:ℝ) < 2*(d:ℝ)+2 := by exact_mod_cast lt_of_le_of_ne (mem_sizes.mp hs).2 hne
      unfold growth
      linarith
  have hsum := tendsto_finsetSum (a := fun s => if s = 2*d+2 then A else 0) (sizes d) h
  rw [sum_ite_eq', ite_eq_left (top_mem d)] at hsum
  simpa only [last_eq_sum, sum_div] using hsum

/-- At two fifths of log n the first two terms have the same order
for d ≥ 2. For d = 1 the first coefficient is zero throughout. -/
theorem first_limit (P : ℕ → ℕ → ℝ) (d : ℕ)
    (hw : Tendsto (offset (2/5) l) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => value P d n (l n) / (n:ℝ)^((6*(d:ℝ)+12)/5))
      atTop (𝓝 (L d * exp ((-(2*(d:ℝ)+4))*y) + U d * exp ((-2*(d:ℝ)-3/2)*y))) := by
  have hL := main_scale (F := fun n => large d n (l n)) (b := (6*(d:ℝ)+12)/5)
    hw (fun n hn => large_exp d hn _) (by unfold growth; push_cast; ring)
  have hU := main_scale (F := fun n => middle d n (l n)) (b := (6*(d:ℝ)+12)/5)
    hw (fun n hn => middle_exp d hn _) (by unfold growth; push_cast; ring)
  have h := (hL.add hU).add (last_scale_first P d hw)
  rw [add_zero, show 0 - ((2*d+4:ℕ):ℝ) = -(2*(d:ℝ)+4) by push_cast; ring,
    show 3/2 - ((2*d+3:ℕ):ℝ) = -2*(d:ℝ)-3/2 by push_cast; ring] at h
  simpa only [value, add_div] using h

/-- At two thirds of log n the middle family and the largest active
size of the last family contribute to the limiting profile. -/
theorem second_limit (P : ℕ → ℕ → ℝ) (d : ℕ)
    (hw : Tendsto (offset (2/3) l) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => value P d n (l n) / (n:ℝ)^((2*(d:ℝ)+6)/3))
      atTop (𝓝 (U d * exp ((-2*(d:ℝ)-3/2)*y) + P d (2*d+2) * exp ((-2*(d:ℝ))*y))) := by
  have hL := smaller_scale (F := fun n => large d n (l n)) (b := (2*(d:ℝ)+6)/3)
    hw (fun n hn => large_exp d hn _) (by unfold growth; push_cast; linarith)
  have hU := main_scale (F := fun n => middle d n (l n)) (b := (2*(d:ℝ)+6)/3)
    hw (fun n hn => middle_exp d hn _) (by unfold growth; push_cast; ring)
  have h := (hL.add hU).add (last_scale_second P d hw)
  rw [zero_add, show 3/2 - ((2*d+3:ℕ):ℝ) = -2*(d:ℝ)-3/2 by push_cast; ring] at h
  simpa only [value, add_div] using h

theorem sharp_limit (hp : P 2 6 = 2) :
    Tendsto (fun n : ℕ => value P 2 n ((2/3)*log n) / (n:ℝ)^(10/3:ℝ)) atTop (𝓝 (8/3)) := by
  have hw : Tendsto (offset (2/3) (fun n : ℕ => (2/3)*log n)) atTop (𝓝 0) := by
    unfold offset
    simpa only [sub_self] using (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (0:ℝ)))
  have h := second_limit P 2 hw
  norm_num [hp, U, Nat.factorial] at h ⊢
  exact h

end FiniteMath.Boundary.Expansion.Profile
end
