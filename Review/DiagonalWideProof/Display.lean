module

public import Review.DiagonalWideProof.Tables
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-! # Display (chisq): the limit law of 8 (Y - Y₀) / (γ n) for fixed m -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset Filter Topology
open FiniteMath.Verification.DiagonalIdentities
open scoped Classical

/-- For fixed even m ≥ 4 and n = N (k + 1), N the number of balanced columns, d = n / 2: the statistic 8 (Y - Y₀) / (γ n) converges in
law to χ² - D₀ with D₀ = m (m - 3) / 2 degrees of freedom. -/
theorem display {m : ℕ} (hm : Even m) (h2 : 4 ≤ m) [Nonempty (Bal m)] (d : ℕ → ℕ) (hd : ∀ k, 2 * d k = Fintype.card (Bal m) * (k + 1))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {M : ℝ} (hM : ∀ t, |ψ t| ≤ M) :
    Tendsto (fun k : ℕ => mean m (Fintype.card (Bal m) * (k + 1)) (d k) (m / 2) (fun _ => True)
      fun H => ψ (8 * (Y (d k) H - Y₀ m (Fintype.card (Bal m) * (k + 1)) (d k)) / (gam m * ((Fintype.card (Bal m) * (k + 1) : ℕ) : ℝ)))) atTop
      (𝓝 (chi (m * (m - 3) / 2) fun t => ψ (t - m * (m - 3) / 2))) := by
  have t := chi_law hm h2 (ψ := fun t => ψ (t - m * (m - 3) / 2)) (by fun_prop) (M := M) fun t => hM _
  refine t.congr fun k => ?_
  rw [mean_seqs hm (hd k)]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [identity hm h2 (Nat.mul_pos Fintype.card_pos k.succ_pos) (hd k) c]

end DiagonalWide
