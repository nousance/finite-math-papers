module

public import Review.ExpansionProof.Law
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Squares with unusually small probability weight

On weights below d^(u²), bound one of the two square roots of the weight
by (√d)^(u²). Summing the other square root factors over entries. The
result is superexponentially small for every fixed d below one half
as the zero mass tends to zero.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Finset Filter
open scoped Classical Topology

variable {u m l : ℕ} {r p q d : ℝ}

private theorem sqrt_entry (r p q : ℝ) (z : Fin 3) :
    √(![r,p,q] z) = ![√r,√p,√q] z := by fin_cases z <;> rfl

theorem sum_sqrt_weight (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (m l : ℕ) :
    (∑ x : Sample m l, √(weight r p q x)) = (√r + √p + √q)^(m*l) := by
  have hcol (y : Word m) : √(colMass r p q y) = colMass (√r) (√p) (√q) y := by
    rw [colMass, Real.sqrt_prod _ (fun _ _ => entryMass_nonneg hr hp hq _)]
    simp only [sqrt_entry, colMass]
  have hsum : (∑ y : Word m, colMass (√r) (√p) (√q) y) = (√r + √p + √q)^m := by
    rw [show colMass (√r) (√p) (√q) (m := m) =
      Tikhomirov.piW (fun _ : Fin m => ![√r,√p,√q]) from rfl, Tikhomirov.sum_piW]
    simp only [Fin.sum_univ_three, prod_const, card_univ, Fintype.card_fin]
    rfl
  have hw (x : Sample m l) : √(weight r p q x) = weight (√r) (√p) (√q) x := by
    rw [weight, Real.sqrt_prod _ (fun _ _ => colMass_nonneg hr hp hq _)]
    simp only [hcol, weight]
  simp only [hw]
  rw [show weight (√r) (√p) (√q) (m := m) (l := l) =
    Tikhomirov.piW (fun _ : Fin l => colMass (√r) (√p) (√q) (m := m)) from rfl,
    Tikhomirov.sum_piW]
  simp only [hsum, prod_const, card_univ, Fintype.card_fin, pow_mul]

/-- A finite bound that is uniform in the sign bias. -/
theorem light_bound (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : r + p + q = 1)
    (hd : 0 ≤ d) (u : ℕ) :
    prob r p q (fun x : Sample u u => weight r p q x < d^(u*u)) ≤
      (√d * (√r + √2))^(u*u) := by
  have hsign : √p + √q ≤ √2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, sq_nonneg (√p - √q),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ ∑ x : Sample u u, (√d)^(u*u) * √(weight r p q x) := by
      apply sum_le_sum
      intro x _
      split
      · rename_i h
        have hw := weight_nonneg hr hp hq x
        have hs : √(weight r p q x) ≤ (√d)^(u*u) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, h.le.trans_eq ?_⟩
          rw [← pow_mul, Nat.mul_comm (u*u) 2, pow_mul _ 2, Real.sq_sqrt hd]
        exact (Real.mul_self_sqrt hw).symm.trans_le
          (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
      · positivity
    _ = (√d * (√r + √p + √q))^(u*u) := by
      rw [← mul_sum, sum_sqrt_weight hr hp hq, mul_pow]
    _ ≤ _ := by
      rw [add_assoc]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (add_le_add_right hsign _) (by positivity)) _

theorem light_eventually {ρ p q : ℕ → ℝ} (hd : 0 ≤ d) (hd' : d < 1/2)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hLaw : ∀ᶠ t in atTop, 0 ≤ ρ t ∧ 0 ≤ p t ∧ 0 ≤ q t ∧ ρ t + p t + q t = 1)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop,
      prob (ρ t) (p t) (q t)
        (fun x : Sample (t+1) (t+1) => weight (ρ t) (p t) (q t) x < d^((t+1)*(t+1))) ≤
        c^(t+1) := by
  have hlim := (hρ.sqrt.add_const (√2)).const_mul (√d)
  rw [Real.sqrt_zero, zero_add, ← Real.sqrt_mul hd] at hlim
  have hd₂ : √(d*2) < 1 := by
    nlinarith [Real.sq_sqrt (mul_nonneg hd (by norm_num : (0:ℝ) ≤ 2))]
  obtain ⟨e, he, he'⟩ := exists_between hd₂
  have he₀ := (Real.sqrt_nonneg _).trans he.le
  have hec := (tendsto_pow_atTop_nhds_zero_of_lt_one he₀ he').eventually_le_const hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hec
  filter_upwards [hLaw, hlim.eventually_le_const he, eventually_ge_atTop N]
    with t ht hsmall htN
  obtain ⟨hr, hp, hq, hone⟩ := ht
  refine (light_bound hr hp hq hone hd _).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (by positivity) hsmall _).trans (hN (t+1) (by omega))) _

end FiniteMath.Boundary.Converse
end
