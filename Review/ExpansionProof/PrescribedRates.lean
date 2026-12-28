module

public import Review.ExpansionProof.SquareRates

@[expose] public section

/-! # Absorbing the spanning counts with arbitrary exponential slack -/

noncomputable section
namespace FiniteMath.Boundary.Prescribed

open Filter
open scoped Topology

variable {a b D : ℕ} {c β : ℝ}

theorem exists_atom_base (hc : (1/2 : ℝ)^D < c) :
    ∃ β : ℝ, 1/2 < β ∧ β < 1 ∧ β^D < c := by
  have h₁ : ∀ᶠ x in 𝓝[>] (1/2 : ℝ), 1/2 < x := self_mem_nhdsWithin
  have h₂ : ∀ᶠ x in 𝓝[>] (1/2 : ℝ), x < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))
  have h₃ : ∀ᶠ x in 𝓝[>] (1/2 : ℝ), x^D < c :=
    ((continuous_pow D).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hc
  exact (h₁.and (h₂.and h₃)).exists

/-- The exceptional base may be fixed at the cutoff itself before β
is chosen. The two exceptions and the product of all fresh tests each
cost at most β^((a+b−1)t) before the polynomial choice of labels. -/
theorem eventually_strips (ha : 0 < a) (hβ : 1/2 < β) (hβ' : β < 1)
    (hc : β^(a+b-1) < c) :
    ∀ᶠ t : ℕ in atTop, ∀ m l : ℕ, m ≤ t+a → l ≤ t+b →
      let e := ((1/2 : ℝ)^(a+b-1))^t
      (Nat.choose m (a-1) : ℝ) *
        (e + ((Nat.choose l b : ℝ) * (e + (β^t)^b)) * (β^t)^(a-1)) ≤ c^t := by
  have hβ₀ : 0 < β := by linarith
  let D := a+b-1
  have hD : b + (a-1) = D := by unfold D; omega
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b,
    Square.eventually_poly_mul_pow (by positivity) hc (3*2^D) D]
    with t hta htb hpoly m l hm hl
  let e := ((1/2 : ℝ)^D)^t
  have h₁ : (Nat.choose m (a-1) : ℝ) ≤ (2*(t : ℝ))^(a-1) := by
    exact_mod_cast (Nat.choose_le_pow m (a-1)).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : (Nat.choose l b : ℝ) ≤ (2*(t : ℝ))^b := by
    exact_mod_cast (Nat.choose_le_pow l b).trans (Nat.pow_le_pow_left (by omega) _)
  have h₃ : 1 ≤ (2*(t : ℝ))^b :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2*t by omega))
  have he : e ≤ (β^t)^b * (β^t)^(a-1) := by
    rw [← pow_add, hD, ← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hβ.le _) _
  have h₄ : e ≤ (2*(t : ℝ))^b * ((β^t)^b * (β^t)^(a-1)) :=
    he.trans (le_mul_of_one_le_left (by positivity) h₃)
  have h₅ : e ≤ (β^t)^b := he.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (pow_le_one₀ hβ₀.le hβ'.le)))
  change (Nat.choose m (a-1) : ℝ) *
    (e + ((Nat.choose l b : ℝ) * (e + (β^t)^b)) * (β^t)^(a-1)) ≤ c^t
  calc
    _ ≤ (2*(t : ℝ))^(a-1) *
        ((2*(t : ℝ))^b * ((β^t)^b * (β^t)^(a-1)) +
          ((2*(t : ℝ))^b * ((β^t)^b + (β^t)^b)) * (β^t)^(a-1)) := by gcongr
    _ = 3 * 2^D * (t : ℝ)^D * (β^D)^t := by
      rw [← pow_mul β D t, Nat.mul_comm D t, pow_mul β t D, ← hD]
      simp only [pow_add, mul_pow]
      ring
    _ ≤ _ := hpoly.le

end FiniteMath.Boundary.Prescribed
end
