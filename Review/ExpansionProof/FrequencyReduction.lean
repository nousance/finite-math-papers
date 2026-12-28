module

public import Review.ExpansionProof.MetricDefs

@[expose] public section

/-! # Metric separation after reducing a frequency -/

noncomputable section
namespace FiniteMath.Boundary.Frequency

open Finset
open scoped Classical


variable {m l q d a : ℕ} {v : Fin m → ℤ} {A : ZMatrix m l}

/-- Passing to a divisor of the modulus and scaling by a unit preserves
primitivity. The Bézout coefficient for `a` scales the old witness. -/
theorem primitive_scale (hv : primitive q v) (hd : d ∣ q) (ha : Nat.Coprime a d) :
    primitive d (fun i => (a : ℤ) * v i) := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨u, w, huw⟩ := ha.isCoprime
  have hc' := dvd_trans (Int.natCast_dvd_natCast.mpr hd) hc
  refine ⟨fun i => u * c i, ?_⟩
  have heq : (∑ i, (a : ℤ) * v i * (u * c i)) - 1 =
      u * a * ((∑ i, v i * c i) - 1) + (-w) * d := by
    have hs : (∑ i, (a : ℤ) * v i * (u * c i)) = u * a * (∑ i, v i * c i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [hs]
    linear_combination huw
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right hc' _) (dvd_mul_left _ _)

theorem kills_scale (hk : kills q v A) (hd : d ∣ q) (a : ℕ) :
    kills d (fun i => (a : ℤ) * v i) A := by
  intro j
  simp only [mul_assoc, ← mul_sum]
  exact dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd_natCast.mpr hd) (hk j)) _

variable [NeZero q]

private lemma reduce_frequency (x : ZMod q) (hx : 2 * x ≠ 0) :
    ∃ d a : ℕ, 3 ≤ d ∧ d ∣ q ∧ Nat.Coprime a d ∧ x.val * d = a * q := by
  let g := Nat.gcd x.val q
  let d := q / g
  let a := x.val / g
  have hq := NeZero.pos q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hd : 0 < d := Nat.div_pos (Nat.gcd_le_right _ hq) hg
  have hgd : g * d = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hga : g * a = x.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  refine ⟨d, a, ?_, Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _),
    Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  · by_contra h
    have hd2 : d ∣ 2 := by
      rcases (show d = 1 ∨ d = 2 by omega) with he | he <;> simp [he]
    have hmul : q ∣ 2 * x.val := by
      calc
        q = g * d := hgd.symm
        _ ∣ g * 2 := mul_dvd_mul_left _ hd2
        _ ∣ g * 2 * a := dvd_mul_right _ _
        _ = 2 * x.val := by rw [← hga]; ring
    apply hx
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hmul
  · calc
      x.val * d = g * a * d := by rw [hga]
      _ = a * (g * d) := by ring
      _ = a * q := by rw [hgd]

private lemma toAddCircle_scale [NeZero d] (x : ZMod q) (hs : x.val * d = a * q) (z : ℤ) :
    ZMod.toAddCircle (x * (z : ZMod q)) =
      ZMod.toAddCircle (((a : ℤ) * z : ℤ) : ZMod d) := by
  have hx : x = ((x.val : ℤ) : ZMod q) := by simp
  conv_lhs => rw [hx, ← Int.cast_mul, ZMod.toAddCircle_intCast]
  rw [ZMod.toAddCircle_intCast]
  apply congrArg (fun t : ℝ => (t : UnitAddCircle))
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne q))
    (Nat.cast_ne_zero.mpr (NeZero.ne d))]
  push_cast
  have hs' : (x.val : ℝ) * d = (a : ℝ) * q := by exact_mod_cast hs
  linear_combination (z : ℝ) * hs'

/-- A single good annihilation gives the deterministic energy restriction
for every frequency of order at least three. -/
theorem energy_lower {c₂ c₃ : ℝ} (hq : (q : ℝ) ≤ Real.exp (c₂ * m))
    (hv : primitive q v) (hg : metricGood c₂ c₃ A) (hk : kills q v A)
    (x : ZMod q) (hx : 2 * x ≠ 0) :
    c₃ * m ≤ ∑ i, ‖ZMod.toAddCircle (x * (v i : ZMod q))‖ ^ 2 := by
  obtain ⟨d, a, hd3, hd, ha, hs⟩ := reduce_frequency x hx
  let _ : NeZero d := ⟨by omega⟩
  have hb : (d : ℝ) ≤ Real.exp (c₂ * m) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) hd)).trans hq
  simp_rw [toAddCircle_scale x hs]
  exact hg d hd3 hb _ (primitive_scale hv hd ha) (kills_scale hk hd a)

end FiniteMath.Boundary.Frequency
end
