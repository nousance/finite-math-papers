module

public import Review.ExpansionProof.OneSharp

@[expose] public section

/-! # The exact rate of agreement of the two signed row errors -/

namespace FiniteMath.Boundary.OneSide

open Filter Topology

/-- At a cutoff reaching the next tail, the point residual is strictly
smaller than the tail residual. Their relative difference has root limit
one half, independently of both offsets. -/
theorem ratio_limit {a b : ℕ} {D : Bool} {T θ : ℝ} {ρ δ : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hq : θ ≤ (1/2 : ℝ)^(b+1))
    (hr : Tendsto ρ atTop (𝓝 0))
    (hlaw : ∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ ((t+b : ℕ) : ℝ) * (δ t)^2 ≤ T ∧
      (D = true ∨ ρ t = 0)) :
    let x := fun t => residual false D θ a b t (ρ t) (δ t)
    let y := fun t => residual true D θ a b t (ρ t) (δ t)
    (∀ᶠ t : ℕ in atTop, 0 < y t ∧ y t < x t) ∧
      Tendsto (fun t : ℕ => (1 - y t / x t)^(((t+b : ℕ) : ℝ)⁻¹)) atTop (𝓝 (1/2 : ℝ)) := by
  intro x y
  have h₀ : ∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ (t : ℝ) * (δ t)^2 ≤ T ∧
      (D = true ∨ ρ t = 0) := by
    filter_upwards [hlaw] with t h
    exact ⟨h.1, (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right t b)) (sq_nonneg _)).trans h.2.1, h.2.2⟩
  have hq' : θ ≤ (1/2 : ℝ)^b :=
    hq.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
  obtain ⟨hx, hy, _⟩ := sharp ha hb hθ hq' hr h₀
  -- At index t+1, the next tail has the same matrix dimensions and law.
  have h₁ : ∀ᶠ t : ℕ in atTop, 0 ≤ ρ (t+1) ∧ (t : ℝ) * (δ (t+1))^2 ≤ T ∧
      (D = true ∨ ρ (t+1) = 0) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually h₀] with t h
    exact ⟨h.1, (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ t)) (sq_nonneg _)).trans h.2.1, h.2.2⟩
  have hdiff : positiveRate (b+1) (fun t => x (t+1) - y (t+1)) := by
    have he : (fun t => x (t+1) - y (t+1)) =
        fun t => residual false D θ (a+1) (b+1) t (ρ (t+1)) (δ (t+1)) := by
      funext t
      simp [x, y, residual, Nat.add_assoc, Nat.add_comm 1 a, Nat.add_comm 1 b]
    rw [he]
    exact (sharp (Nat.succ_pos a) (Nat.succ_pos b) hθ hq
      (ρ := fun t => ρ (t+1)) (δ := fun t => δ (t+1))
      (hr.comp (tendsto_add_atTop_nat 1)) h₁).1
  have hp : ∀ᶠ t in atTop, 0 < x t - y t := by
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually hdiff.1,
      eventually_ge_atTop 1] with t h ht
    rwa [Nat.sub_add_cancel ht] at h
  have hd : Tendsto (fun t : ℕ => (x t - y t)^(((t+b : ℕ) : ℝ)⁻¹))
      atTop (𝓝 ((1/2 : ℝ)^(b+1))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [Nat.add_assoc, Nat.add_comm 1 b] using hdiff.2
  refine ⟨(hy.1.and hp).mono fun _ h => ⟨h.1, sub_pos.mp h.2⟩, ?_⟩
  have h := hd.div hx.2 (by positivity)
  rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)] at h
  apply h.congr'
  filter_upwards [hp, hx.1] with t ht ht'
  rw [one_sub_div ht'.ne', Real.div_rpow ht.le ht'.le]
  rfl

end FiniteMath.Boundary.OneSide
