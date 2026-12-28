module

public import Review.Tikhomirov.Threshold

@[expose] public section

/-!
# The vector `Y(p, x, L, s)` from Lemma 5.3

The paper obtains the integer vector `Y(p, x, L, s)` (TeX 1785-1806) by
applying Lemma 5.3 to `y = (√n / T_p(x,L)) x` and `λ = -s ∑ y_i`. This file
formalizes that derivation: `Statements.magicVectorWith C c` (Lemma 5.3 with
constants `C`, `c ≥ 0`) implies `Statements.spvExists C c`. The steps are the
small-ball estimate above the threshold (`bernLevy_le_of_threshold_le`), the
lower bound at the threshold (`mul_threshold_le_bernLevy`) and scaling of the
concentration function (`levy_const_mul`). Lemma 5.3 itself is not proved here.
-/

namespace Tikhomirov

open Finset

noncomputable section

theorem bsum_const_mul {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → ℝ) (v : ι → Bool) :
    bsum (fun i => a * x i) v = a * bsum x v := by
  unfold bsum
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The construction of TeX 1785-1806: Lemma 5.3 gives the vector
`Y(p, x, L, s)` with its four properties. -/
theorem spvExists_of_magicVectorWith {C c : ℝ} (hc : 0 ≤ c)
    (h : Statements.magicVectorWith C c) : Statements.spvExists C c := by
  intro n p s L hp0 hp1 _ _ hL x hx
  have hp1' : p ≤ 1 := by linarith
  have hLpos : 0 < L := by linarith
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp [sphere] at hx
    · exact h0
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos)
  obtain ⟨T, hT⟩ : ∃ T, threshold p x L = T := ⟨_, rfl⟩
  have hTpos : 0 < T := by
    rw [← hT]
    exact lt_of_lt_of_le (lt_min one_pos (div_pos (pow_pos (by linarith) n) hLpos))
      (min_le_threshold hp0.le hp1' hLpos x)
  have hapos : 0 < Real.sqrt n / T := div_pos hsq hTpos
  have haT : Real.sqrt n / T * T = Real.sqrt n := div_mul_cancel₀ _ hTpos.ne'
  have hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n))
          (fun v => |bsum (fun i => Real.sqrt n / T * x i) v
            - (-(s * ∑ i, Real.sqrt n / T * x i))| ≤ t)
        ≤ L * T / Real.sqrt n * t := by
    intro t ht
    have hu : threshold p x L ≤ t / (Real.sqrt n / T) := by
      rw [hT, le_div_iff₀' hapos, haT]
      exact ht
    have h1 := bernLevy_le_of_threshold_le hp0.le hp1' hL x hu
    have h2 : prob (bernVec p (Fin n))
          (fun v => |bsum (fun i => Real.sqrt n / T * x i) v
            - (-(s * ∑ i, Real.sqrt n / T * x i))| ≤ t)
        = prob (bernVec p (Fin n))
          (fun v => |bsum x v - (-(s * ∑ i, x i))| ≤ t / (Real.sqrt n / T)) :=
      prob_congr _ fun v => by
        rw [bsum_const_mul, ← mul_sum,
          show Real.sqrt n / T * bsum x v - -(s * (Real.sqrt n / T * ∑ i, x i))
            = Real.sqrt n / T * (bsum x v - -(s * ∑ i, x i)) by ring,
          abs_mul, abs_of_pos hapos, le_div_iff₀' hapos]
    rw [h2]
    refine (prob_le_levy _ _ _ _).trans (h1.trans (le_of_eq ?_))
    rw [div_div_eq_mul_div]
    ring
  obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := h n p hp0 hp1 (fun i => Real.sqrt n / T * x i)
    (L * T / Real.sqrt n) (-(s * ∑ i, Real.sqrt n / T * x i)) (by positivity) hyp
  refine ⟨Y, ?_⟩
  constructor
  · intro i
    rw [hT]
    exact hY1 i
  · intro t ht
    rw [hT]
    have h3 := hY2 t ht
    have e : prob (bernVec p (Fin n))
          (fun v => |bsum (fun i => (Y i : ℝ)) v + s * Real.sqrt n / T * ∑ i, x i| ≤ t)
        = prob (bernVec p (Fin n))
          (fun v => |bsum (fun i => (Y i : ℝ)) v
            - -(s * ∑ i, Real.sqrt n / T * x i)| ≤ t) :=
      prob_congr _ fun v => by
        rw [← mul_sum,
          show bsum (fun i => (Y i : ℝ)) v - -(s * (Real.sqrt n / T * ∑ i, x i))
            = bsum (fun i => (Y i : ℝ)) v + s * Real.sqrt n / T * ∑ i, x i by ring]
    rw [e]
    calc prob (bernVec p (Fin n))
          (fun v => |bsum (fun i => (Y i : ℝ)) v
            - -(s * ∑ i, Real.sqrt n / T * x i)| ≤ t)
        ≤ C * (L * T / Real.sqrt n) * t := h3
      _ = C * L * T / Real.sqrt n * t := by ring
  · rw [hT]
    have hscale : bernLevy p (fun i => Real.sqrt n / T * x i) (Real.sqrt n)
        = bernLevy p x T := by
      unfold bernLevy
      have hf : bsum (fun i => Real.sqrt n / T * x i)
          = fun v => Real.sqrt n / T * bsum x v := funext (bsum_const_mul _ x)
      rw [hf]
      have h3 := levy_const_mul (bernVec p (Fin n)) (bsum x) hapos.ne' T
      rwa [abs_of_pos hapos, haT] at h3
    rw [hscale] at hY3
    have h4 := mul_threshold_le_bernLevy hp0.le hp1' hLpos.le x
    rw [hT] at h4
    calc c * L * T = c * (L * T) := by ring
      _ ≤ c * bernLevy p x T := mul_le_mul_of_nonneg_left h4 hc
      _ ≤ bernLevy p (fun i => (Y i : ℝ)) (Real.sqrt n) := hY3
  · rw [hT, mul_sum]
    exact hY4

end

end Tikhomirov
