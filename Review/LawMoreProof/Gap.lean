module

public import FiniteMath.FiniteLaw.JSSRateGap
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! The comparison of the bases `M_d` with the entropy. -/

noncomputable section
namespace FiniteMath.LawSteps
open Finset

def Law (A : Finset ℂ) (μ : ℂ → ℝ) : Prop := (∀ x, 0 < μ x ↔ x ∈ A) ∧ (∀ x, 0 ≤ μ x) ∧ ∑ x ∈ A, μ x = 1

def bound (A : Finset ℂ) (μ : ℂ → ℝ) (d : ℕ) : ℝ := max (μ 0 ^ d) (∑ x ∈ A, μ x ^ (d + 1))

def entropyOn (A : Finset ℂ) (μ : ℂ → ℝ) : ℝ := -∑ x ∈ A, μ x * Real.log (μ x)

theorem exp_pow (H : ℝ) {d k : ℕ} (hdk : d < k) : Real.exp (-((k - d : ℝ) * H)) = Real.exp (-H) ^ (k - d) := by
  rw [← Real.exp_natCast_mul, Nat.cast_sub hdk.le]
  congr 1
  ring

theorem gap_core {p C β H : ℝ} {d k : ℕ} (hdk : d < k) (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : p ≤ β) (hC : C ≤ β ^ d) :
    (Real.exp (-H) < β → max (p ^ d) C * Real.exp (-((k - d : ℝ) * H)) < β ^ k) ∧
    (Real.exp (-H) ≤ β → max (p ^ d) C * Real.exp (-((k - d : ℝ) * H)) ≤ β ^ k) := by
  have h1 : max (p ^ d) C ≤ β ^ d := max_le (pow_le_pow_left₀ hp hpβ d) hC
  have h2 : β ^ k = β ^ d * β ^ (k - d) := by rw [← pow_add]; congr 1; omega
  have h3 : 0 < β ^ d := pow_pos hβ d
  rw [exp_pow H hdk, h2]
  constructor
  · intro h
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1
      (pow_lt_pow_left₀ h (Real.exp_pos _).le (by omega)) (by positivity) h3
  · intro h
    exact mul_le_mul h1 (pow_le_pow_left₀ (Real.exp_pos _).le h _) (by positivity) h3.le

theorem entropy_gap (A : Finset ℂ) (μ : ℂ → ℝ) (hμ : Law A μ) (d k : ℕ) (hdk : d < k) :
    ((∃ x ∈ A, ∃ y ∈ A, μ x ≠ μ y) →
      bound A μ d * Real.exp (-((k - d : ℝ) * entropyOn A μ)) < bound A μ k) ∧
    bound A μ d * Real.exp (-((k - d : ℝ) * entropyOn A μ)) ≤ bound A μ k := by
  obtain ⟨hA, h0, hs⟩ := hμ
  have hk : 0 < k := by omega
  let w : A → ℝ := fun x => μ x
  have hw (x : A) : 0 < w x := (hA x).2 x.2
  have hws : ∑ x, w x = 1 := by rw [← hs]; exact sum_coe_sort A μ
  have hne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hs
  have hcoll (j : ℕ) : JSS.RateGap.collision w j = ∑ x ∈ A, μ x ^ (j + 1) :=
    sum_coe_sort A fun x => μ x ^ (j + 1)
  have hent : JSS.RateGap.entropy w = entropyOn A μ := by
    have := sum_coe_sort A fun x => μ x * Real.log (μ x)
    unfold JSS.RateGap.entropy entropyOn
    rw [← this]
  have hck (j : ℕ) : 0 < ∑ x ∈ A, μ x ^ (j + 1) := sum_pos (fun x hx => pow_pos ((hA x).2 hx) _) hne
  have hM : 0 < bound A μ k := (hck k).trans_le (le_max_right _ _)
  set β := bound A μ k ^ ((k : ℝ)⁻¹) with hβ'
  have hβ : 0 < β := Real.rpow_pos_of_pos hM _
  have hβk : β ^ k = bound A μ k := Real.rpow_inv_natCast_pow hM.le hk.ne'
  have hp : μ 0 ≤ β := le_of_pow_le_pow_left₀ hk.ne' hβ.le (by rw [hβk]; exact le_max_left _ _)
  have hcβ : ∑ x ∈ A, μ x ^ (k + 1) ≤ β ^ k := by rw [hβk]; exact le_max_right _ _
  rw [← hβk]
  by_cases hn : ∃ x ∈ A, ∃ y ∈ A, μ x ≠ μ y
  · have hn' : ∃ x y, w x ≠ w y := by
      obtain ⟨x, hx, y, hy, h⟩ := hn
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
    have hE : Real.exp (-entropyOn A μ) < β := by
      have h1 := JSS.RateGap.entropy_collision_gap hw hws hn' hk
      rw [hcoll, hent, Real.lt_log_iff_exp_lt (hck k), Real.exp_natCast_mul] at h1
      exact lt_of_pow_lt_pow_left₀ k hβ.le (h1.trans_le hcβ)
    have hC : ∑ x ∈ A, μ x ^ (d + 1) ≤ β ^ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [hs]
      · have h1 := (JSS.RateGap.collision_strict_interpolation hw hws hn' hd hdk).le
        rw [hcoll, hcoll] at h1
        refine h1.trans ((Real.rpow_le_rpow (hck k).le (le_max_right (μ 0 ^ k) _) (by positivity)).trans_eq ?_)
        change bound A μ k ^ _ = _
        rw [hβ', ← Real.rpow_natCast, ← Real.rpow_mul hM.le]
        congr 1
        rw [div_eq_inv_mul]
    have h := gap_core (H := entropyOn A μ) hdk hβ (h0 0) hp hC
    exact ⟨fun _ => h.1 hE, h.2 hE.le⟩
  · refine ⟨fun h => absurd h hn, ?_⟩
    push Not at hn
    obtain ⟨x₀, hx₀⟩ := hne
    set c := μ x₀
    have hc : 0 < c := (hA x₀).2 hx₀
    have hall : ∀ x ∈ A, μ x = c := fun x hx => hn x hx x₀ hx₀
    have hcard : (#A : ℝ) * c = 1 := by
      rw [sum_congr rfl hall, sum_const, nsmul_eq_mul] at hs
      exact hs
    have hpow (j : ℕ) : ∑ x ∈ A, μ x ^ (j + 1) = c ^ j := by
      rw [sum_congr rfl fun x hx => by rw [hall x hx], sum_const, nsmul_eq_mul, pow_succ']
      rw [← mul_assoc, hcard, one_mul]
    have hcβ' : c ≤ β := le_of_pow_le_pow_left₀ hk.ne' hβ.le (by rw [← hpow]; exact hcβ)
    have hE : Real.exp (-entropyOn A μ) = c := by
      unfold entropyOn
      rw [neg_neg, sum_congr rfl fun x hx => by rw [hall x hx], sum_const, nsmul_eq_mul, ← mul_assoc, hcard,
        one_mul, Real.exp_log hc]
    refine (gap_core (H := entropyOn A μ) hdk hβ (h0 0) hp ?_).2 (hE.trans_le hcβ')
    rw [hpow]
    exact pow_le_pow_left₀ hc.le hcβ' d

end FiniteMath.LawSteps
