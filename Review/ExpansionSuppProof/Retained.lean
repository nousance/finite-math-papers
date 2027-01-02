module

public import Review.ExpansionSuppProof.Oriented

@[expose] public section

/-! # The rank probability with the larger masses removed -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

open Module Finset Filter Topology Real Core Correction Window
open scoped Classical

variable {m n d j s : ℕ}

theorem rate_negligible {f : ℕ → ℝ} {b p : ℝ} (hb : 0 ≤ b) (h : Rate f b)
    (hp : ∀ᶠ n in atTop, 0 ≤ f n) (hbp : b < p) : Tendsto (fun n => f n / p^n) atTop (𝓝 0) := by
  have hp0 : 0 < p := hb.trans_lt hbp
  have hε : 0 < (p-b)/2 := by linarith
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (b + (p-b)/2)/p) (by positivity)
    ((div_lt_one hp0).mpr (by linarith))
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hp] with n hn
    positivity
  · filter_upwards [h.upper hp hε] with n hn
    rw [div_pow]
    exact div_le_div_of_nonneg_right hn (by positivity)

/-- The largest value below β, or 1/2. -/
theorem exists_below (d : ℕ) {β : ℝ} (hβ : 1/2 < β) :
    ∃ θ, 1/2 ≤ θ ∧ θ < β ∧ ∀ b ∈ values d, b < β → b ≤ θ := by
  have hf : ({1/2} ∪ {b ∈ values d | b < β}).Finite :=
    (Set.finite_singleton _).union ((values_finite d).sep _)
  obtain ⟨θ, h1, h2⟩ := Set.exists_max_image _ id hf ⟨1/2, Or.inl rfl⟩
  refine ⟨θ, h2 _ (Or.inl rfl), ?_, fun b hb hlt => h2 _ (Or.inr ⟨hb, hlt⟩)⟩
  rcases h1 with h | h
  · rwa [Set.mem_singleton_iff.mp h]
  · exact h.2

theorem omitted_split {β θ ρ δ : ℝ} (h : θ < β) (hb : ∀ b ∈ values d, b < β → b ≤ θ) :
    omitted d j n β ρ δ = omitted d j n θ ρ δ +
      c j * ∑ V ∈ (strict (n-j) d).filter (fun V => 2^d * fair V = β), power n ρ δ V := by
  rw [omitted, omitted, ← mul_add, ← sum_union]
  · congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext V
    simp only [mem_union, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2.eq_or_lt with h3 | h3
      · exact Or.inr ⟨h1, h3⟩
      · exact Or.inl ⟨h1, hb _ (strict_value h1) h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans h.le⟩
      · exact ⟨h1, h2.le⟩
  · rw [disjoint_filter]
    intro V _ h1 h2
    exact absurd (h2 ▸ h1) (not_le.mpr h)

/-- The formula for every retained mass, over the allowed spaces. -/
theorem retained (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} {y t : ℝ} (h : Joint ρ δ y t)
    (point : Bool) {β : ℝ} (hβ : 1/2 < β) :
    Tendsto (fun n : ℕ => (pr (ρ n) (δ n) (target point d (n-j) n) -
      (if j = 0 then 2 else 1) * ∑ᶠ H ∈ above (n-j) d β, mass (ρ n) (δ n) H ^ n) / (β / 2^d)^n)
      atTop (𝓝 ((if j = 0 then 2 else 1) * ∑ s ∈ range (2*d+7), exp (-y)^s / s.factorial *
        ∑ U ∈ level s d β, exp (tiltV U * t))) := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_below d hβ
  have R := h.regime
  obtain ⟨γ, hγ⟩ := exists_next d θ
  obtain ⟨hp, hf⟩ := omitted_rate hd hj R point hγ
  have hle : γ ≤ θ := by
    rcases hγ.1 with h | h
    · rwa [Set.mem_singleton_iff.mp h]
    · exact h.2
  have hγ0 : 0 ≤ γ := by linarith [hγ.2 (Or.inl rfl : (1/2:ℝ) ∈ below d θ)]
  have hn := rate_negligible (by positivity) hf (hp.mono fun _ h => h.le)
    (div_lt_div_of_pos_right (hle.trans_lt h2) (by positivity : (0:ℝ) < 2^d))
  have hs := hn.add ((equal_limit (d := d) (by linarith : 0 < β) h j).const_mul
    (if j = 0 then 2 else 1))
  rw [zero_add] at hs
  refine hs.congr fun n => ?_
  rw [sum_above hβ.le, omitted_split h2 h3, remainder]
  change _ + c j * _ = _
  ring

end FiniteMath.Boundary.Expansion.Supp.S
end
