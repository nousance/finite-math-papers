module

public import Review.ExpansionProof.OneWideLocalFinite
public import Review.ExpansionProof.OneCutoff

@[expose] public section

/-! # One-sided local estimates uniform over the height -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Filter Expansion
open scoped Classical

namespace WideLocal

/-- Pass from polynomial growth at large m to one polynomial upper bound
for every m ≤ n+a. Small heights can persist for arbitrarily large n. -/
theorem polynomial_majorant {f : ℕ → ℝ} (a : ℕ) (hf : PolynomialBound f) :
    ∃ u : ℕ → ℝ, PolynomialBound u ∧ ∀ n m : ℕ, m ≤ n+a → f m ≤ u n := by
  obtain ⟨C, k, hC, ht⟩ := hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  let A := ∑ m ∈ range N, |f m|
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨_, (PolynomialBound.const hA).add (PolynomialBound.shifted a k hC), ?_⟩
  intro n m hm
  rcases lt_or_ge m N with h | h
  · have hle : |f m| ≤ A :=
      single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    exact ((le_abs_self _).trans hle).trans (le_add_of_nonneg_right (by positivity))
  · have hle : (m:ℝ) ≤ ((n+a:ℕ):ℝ)+1 :=
      (Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one)
    refine (hN m h).2.trans (le_trans ?_ (le_add_of_nonneg_left hA))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hle _) hC

theorem polynomial_factor (D : Bool) {θ : ℝ} (hθ : 0 < θ) (k s : ℕ) :
    PolynomialBound (factor D θ k s) := by
  have h₁ := PolynomialBound.const (zero_le_one : (0:ℝ) ≤ 1)
  have hw := polynomial_weight_sum hθ D 0 k
  exact (h₁.add (h₁.add hw)).mul (polynomial_supported D (budget k s) 0)

/-- Maximize before choosing the density window or the exponential rate. -/
theorem uniform_rate (a k s : ℕ) (hk : 0 < k) (T : ℝ) (D : Bool) {θ : ℝ}
    (hθ : 0 < θ) (hs : ∀ m (V : Core.Space m), θ ≤ fair V → (active V).card ≤ s) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n+a → ∀ ρ δ : ℝ,
        0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
          error D θ k s m n ρ δ ≤ γ^n := by
  obtain ⟨u, hu, hbound⟩ := polynomial_majorant a (polynomial_factor D hθ k s)
  obtain ⟨c, ε, hc, hcθ, hε, hgap⟩ := actual_gap θ hθ (budget k s)
  have hne (n : ℕ) : (range (n+a+1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  let E := fun n ρ δ => (range (n+a+1)).sup' (hne n) (fun m => error D θ k s m n ρ δ)
  have hE : StrictRate D θ T E := by
    refine StrictRate.of_poly hu hc hcθ hε ?_
    filter_upwards [eventually_gt_atTop 0] with n hn ρ δ hρ hρε hδ hp hq _ hD
    refine sup'_le _ _ fun m hm => ?_
    have hm' : m ≤ n+a := Nat.le_of_lt_succ (mem_range.mp hm)
    exact (error_le hρ hp hq hn hk hD hs hc.le
      (fun V hV hf => hgap V hV hf ρ δ hρ hρε hδ)).trans
        (mul_le_mul_of_nonneg_right (hbound n m hm') (pow_nonneg hc.le n))
  obtain ⟨γ, η, hγ, hγθ, hη, he⟩ := hE
  refine ⟨γ, η, hγ, hγθ, hη, ?_⟩
  filter_upwards [he] with n hn m hm ρ δ hρ hρη hδ hD
  exact (le_sup' (fun i => error D θ k s i n ρ δ)
    (mem_range.mpr (Nat.lt_succ_of_le hm))).trans (hn ρ δ hρ hρη hδ hD)

end WideLocal

/-- The same positive cutoff and support threshold work for every height
up to n+a. The minimum rank defect k is independent of the offset a. -/
theorem wide_local_rank (a k : ℕ) (hk : 0 < k) (T : ℝ) (D : Bool) {θ : ℝ} (hθ : 0 < θ) :
    ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧
        ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n+a → ∀ ρ δ : ℝ,
          0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
            |prob ρ (pos ρ δ) (neg ρ δ)
              (fun x : Sample m n => (realMat x).rank + k ≤ m ∧ rowLocal k s x) -
              Z D θ m k n ρ (pos ρ δ) (neg ρ δ)| ≤ γ^n := by
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hθ (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨S, hS⟩ := exists_active_bound h
  refine ⟨S, fun s hs => WideLocal.uniform_rate a k s hk T D hθ ?_⟩
  exact fun m V hf => (hS m V (hh.le.trans hf)).trans hs

/-- Local rank loss on (t+a) rows, uniformly for all t ≤ n. -/
theorem wide_local (a : ℕ) (ha : 0 < a) (T : ℝ) (D : Bool) {θ : ℝ} (hθ : 0 < θ) :
    ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧
        ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t ≤ n → ∀ ρ δ : ℝ,
          0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
            |prob ρ (pos ρ δ) (neg ρ δ)
              (fun x : Sample (t+a) n => (realMat x).rank ≤ t ∧ rowLocal a s x) -
              Z D θ (t+a) a n ρ (pos ρ δ) (neg ρ δ)| ≤ γ^n := by
  obtain ⟨S, hS⟩ := wide_local_rank a a ha T D hθ
  refine ⟨S, fun s hs => ?_⟩
  obtain ⟨γ, ε, hγ, hγθ, hε, hg⟩ := hS s hs
  refine ⟨γ, ε, hγ, hγθ, hε, ?_⟩
  filter_upwards [hg] with n hn t ht ρ δ hρ hρε hδ hD
  simpa only [Nat.add_le_add_iff_right] using
    hn (t+a) (Nat.add_le_add_right ht a) ρ δ hρ hρε hδ hD

end FiniteMath.Boundary.OneSide
end
