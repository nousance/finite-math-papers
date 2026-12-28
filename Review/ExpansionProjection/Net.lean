module

public import Review.RareZero.Level
public import Review.Tikhomirov.Nets.Net
public import Review.Tikhomirov.Compressible.Bridge

@[expose] public section

namespace RareZero.Projection

open Tikhomirov Tikhomirov.Compressible Tikhomirov.TheoremA Finset

noncomputable section

/-!
# A prescribed target of bounded dimension

The underlying integer net still counts rounded normal directions.
For a shifted test the real vector in a cell supplies the all-centre
estimate. Both the representative and the net in the target are
chosen independently of the exposed matrix.
-/

abbrev Target (m : ℕ) := Submodule ℝ (EuclideanSpace ℝ (Fin m))

def AllSmall {n : ℕ} (ρ κ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ t : ℝ, Real.sqrt n ≤ t → ∀ z : ℝ,
    prob (ternaryVec ρ (Fin n)) (fun v => |ternarySum x v - z| ≤ t) ≤ κ * t

theorem generic_small {n : ℕ} {Ω : Type} [Fintype Ω] {μ : Ω → ℝ}
    {coeff : Ω → Fin n → ℝ} (hμ : IsLaw μ) {L T : ℝ}
    (x : Fin n → ℝ) (hn : 0 < n) (hL : 1 ≤ L)
    (hT : Rounding.threshold μ coeff x L ≤ T) (t : ℝ) (ht : Real.sqrt n ≤ t) (z : ℝ) :
    prob μ (fun v => |Rounding.linearSum (coeff v)
      (fun i => Real.sqrt n / Rounding.threshold μ coeff x L * x i) - z| ≤ t) ≤
      L * T / Real.sqrt n * t := by
  let τ := Rounding.threshold μ coeff x L
  have hτ : 0 < τ := Rounding.threshold_pos hμ (by linarith : 0 < L) x
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let a := Real.sqrt n / τ
  have ha : 0 < a := div_pos hs hτ
  have hu : Rounding.threshold μ coeff x L ≤ t / a := by
    change τ ≤ t / (Real.sqrt n / τ)
    rw [le_div_iff₀' ha, div_mul_cancel₀ _ hτ.ne']
    exact ht
  have hlev := Rounding.coefficientLevy_le_of_threshold_le hμ hL x hu
  have he : prob μ (fun v => |Rounding.linearSum (coeff v) (fun i => a * x i) - z| ≤ t)
      = prob μ (fun v => |Rounding.linearSum (coeff v) x - z / a| ≤ t / a) := by
    apply prob_congr
    intro v
    have shift : a * Rounding.linearSum (coeff v) x - z =
        a * (Rounding.linearSum (coeff v) x - z / a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha.ne']
    rw [Rounding.linearSum_const_mul, shift, abs_mul, abs_of_pos ha, le_div_iff₀' ha]
  rw [he]
  refine (prob_le_levy _ _ _ _).trans (hlev.trans ?_)
  calc L * (t / a) = L * τ / Real.sqrt n * t := by dsimp [a]; field_simp
    _ ≤ L * T / Real.sqrt n * t :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by linarith)) hs.le)
        (hs.le.trans ht)

theorem scaled_small {n : ℕ} {ρ L T : ℝ} (x : Fin n → ℝ)
    (hn : 0 < n) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL : 1 ≤ L) (hT : ternaryThreshold ρ x L ≤ T) :
    AllSmall ρ (L * T / Real.sqrt n)
      ((Real.sqrt n / ternaryThreshold ρ x L) • x) := by
  intro t ht z
  unfold ternaryThreshold at hT ⊢
  simp only [ternarySum, Pi.smul_apply, smul_eq_mul]
  have h := generic_small (Ω := Fin n → Option Bool) (n := n) (μ := ternaryVec ρ (Fin n))
    (L := L) (T := T) (coeff := fun v i => ternaryValue (v i))
    (isLaw_ternaryVec hρ0 hρ1 (Fin n)) x hn hL hT t ht z
  unfold Rounding.linearSum at h
  exact h

/-- The cover size is uniform down to every tested level T ≥ 2^(-n). -/
theorem target_net {m n r : ℕ} {K : ℝ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (V : Target m) (hr : Module.finrank ℝ V ≤ r) :
    ∃ Z : Finset (EuclideanSpace ℝ (Fin m)), (Z.card : ℝ) ≤ (4 ^ r : ℝ) ^ n ∧
      ∀ z ∈ V, ‖z‖ ≤ 2 * K * n * 2 ^ n →
        ∃ z' ∈ Z, ‖z - z'‖ ≤ 4 * K * n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hK' : 0 < K := by linarith
  let R : ℝ := 2 * K * n * 2 ^ n
  let ε : ℝ := 4 * K * n
  have hε : 0 < ε := by dsimp [ε]; positivity
  let S := {z | z ∈ V ∧ ‖z‖ ≤ R}
  obtain ⟨Z, _, hcard, _, hnet⟩ := Nets.exists_net_of_mem V hε
    (show 0 ≤ R by dsimp [R]; positivity) S (fun _ hz => hz.1) (fun _ hz => hz.2)
  refine ⟨Z, hcard.trans ?_, ?_⟩
  · have hbase : 1 + 2 * R / ε = 1 + (2 : ℝ) ^ n := by dsimp [R, ε]; field_simp; ring
    rw [hbase]
    have h₁ : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h₂ : (2 : ℝ) ≤ 2 ^ n := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
    have h₃ : 1 + (2 : ℝ) ^ n ≤ 4 ^ n := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      nlinarith only [h₁, h₂]
    calc (1 + (2 : ℝ) ^ n) ^ Module.finrank ℝ V ≤ (1 + (2 : ℝ) ^ n) ^ r :=
          pow_le_pow_right₀ (by linarith only [h₁]) hr
      _ ≤ ((4 : ℝ) ^ n) ^ r := pow_le_pow_left₀ (by positivity) h₃ _
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  · intro z hz hz'
    obtain ⟨z', hzmem, hdist⟩ := hnet z ⟨hz, hz'⟩
    exact ⟨z', hzmem, hdist.le⟩

end

end RareZero.Projection
