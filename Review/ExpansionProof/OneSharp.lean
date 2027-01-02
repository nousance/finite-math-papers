module

public import Review.ExpansionProof.OneRemainder
public import Review.ExpansionProof.OneCopy
public import Review.ExpansionProof.OneLimit

@[expose] public section

/-! # An exact boundary for the row-only formula -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter Expansion Topology
open scoped Classical

variable {a b : ℕ} {D : Bool} {T θ : ℝ} {ρ δ : ℕ → ℝ}

/-- Geometric comparison on both sides of the claimed root limit.
A fixed support cutoff works for every choice of the comparison bases. -/
theorem residual_bounds (e : Bool) (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (hq : θ ≤ (1/2:ℝ)^b) (hr : Tendsto ρ atTop (𝓝 0))
    (hlaw : ∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ (t:ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0)) :
    let x := fun t => residual e D θ a b t (ρ t) (δ t)
    (∀ c : ℝ, 0 < c → c < (1/2:ℝ)^b → ∀ᶠ t : ℕ in atTop, c^t ≤ x t) ∧
    (∀ c : ℝ, (1/2:ℝ)^b < c → ∀ᶠ t : ℕ in atTop, x t ≤ c^t) := by
  obtain ⟨S, hS⟩ := residual_rate a b ha T D hθ hq
  obtain ⟨u, _, hlong⟩ := long_tail a b ha hb (max 0 T) (le_max_left _ _)
  let s := max S u
  obtain ⟨γ, η, hγ, hγq, hη, h⟩ := hS s (le_max_left _ _) e
  have he : ∀ᶠ t : ℕ in atTop,
      |residual e D θ a b t (ρ t) (δ t) - outside s a b t (ρ t) (δ t)| ≤ γ^t := by
    filter_upwards [h, hlaw, hr.eventually (ge_mem_nhds hη)] with t ht hl hρη
    exact ht _ _ hl.1 hρη hl.2.1 hl.2.2
  constructor
  · intro c hc hcq
    obtain ⟨d, hcd, hdq⟩ := exists_between (max_lt hcq hγq)
    obtain ⟨hcd, hγd⟩ := max_lt_iff.mp hcd
    obtain ⟨ε, hε, hlo⟩ := copy_lower a b s ha hb (max 0 T) (le_max_left _ _) (hc.trans hcd) hdq
    filter_upwards [he, hlaw, hlo, hr.eventually (ge_mem_nhds hε),
      Copy.shift_half hc.le hcd 0, Copy.shift_half hγ.le hγd 0] with t ht hl hx hρε hc' hγ'
    have hm : d^t ≤ outside s a b t (ρ t) (δ t) :=
      hx _ _ hl.1 hρε (hl.2.1.trans (le_max_right _ _))
    rw [Nat.add_zero] at hc' hγ'
    have hle := (abs_le.mp ht).1
    linarith only [hm, hc', hγ', hle]
  · intro c hqc
    obtain ⟨d, hqd, hdc⟩ := exists_between hqc
    obtain ⟨ε, hε, hh⟩ := hlong d hqd
    filter_upwards [he, hlaw, hh, hr.eventually (ge_mem_nhds hε),
      hr.eventually (ge_mem_nhds zero_lt_one), Square.eventually_bias_small T,
      Copy.shift_half (hγ.trans (hγq.trans hqd)).le hdc 0, Copy.shift_half hγ.le (hγq.trans hqc) 0]
      with t ht hl hx hρε hρ₁ hs hd' hγ'
    have hd := hs _ hl.2.1
    have hm : outside s a b t (ρ t) (δ t) ≤ d^t := by
      refine le_trans ?_ (hx _ _ hl.1 hρε (hl.2.1.trans (le_max_right _ _)))
      exact prob_mono hl.1 (pos_nonneg hρ₁ hd) (neg_nonneg hρ₁ hd)
        fun _ h => long_of_no_witness h.1 (mt (rowLocal_mono (le_max_right S u)) h.2)
    rw [Nat.add_zero] at hd' hγ'
    have hle := (abs_le.mp ht).2
    linarith only [hm, hd', hγ', hle]

def positiveRate (b : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ᶠ t : ℕ in atTop, 0 < x t) ∧
  Tendsto (fun t : ℕ => (x t) ^ ((↑(t + b) : ℝ)⁻¹)) atTop (𝓝 ((1/2:ℝ)^b))

/-- Both errors are eventually positive, have root limit 2⁻ᵇ, and agree
to exponentially small relative error, at every positive row cutoff
at or below this scale. -/
theorem sharp (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hq : θ ≤ (1/2:ℝ)^b)
    (hr : Tendsto ρ atTop (𝓝 0))
    (hlaw : ∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ (t:ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0)) :
    let x := fun t => residual false D θ a b t (ρ t) (δ t)
    let y := fun t => residual true D θ a b t (ρ t) (δ t)
    positiveRate b x ∧ positiveRate b y ∧
      ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ᶠ t : ℕ in atTop, |x t - y t| ≤ τ^(t+b) * x t := by
  have h (e : Bool) := residual_bounds e ha hb hθ hq hr hlaw
  refine ⟨root_limit b (by positivity) _ (h false).1 (h false).2,
    root_limit b (by positivity) _ (h true).1 (h true).2, ?_⟩
  obtain ⟨γ, ε, hγ, hγq, hε, he⟩ := next_small a b T D hθ hq
  obtain ⟨d, hγd, hdq⟩ := exists_between hγq
  have hd := hγ.trans hγd
  obtain ⟨τ, hτ, hτ'⟩ := exists_between ((div_lt_one hd).mpr hγd)
  have hdiv := div_pos hγ hd
  have hτ₀ := hdiv.trans hτ
  refine ⟨τ, hτ₀, hτ', ?_⟩
  filter_upwards [he, hlaw, hr.eventually (ge_mem_nhds hε), (h false).1 d hd hdq,
    Copy.shift_half hdiv.le hτ b] with t ht hl hρε hx hratio
  have hle := ht _ _ hl.1 hρε hl.2.1 hl.2.2
  have hu : γ^t ≤ τ^(t+b) * d^t := by
    rw [div_pow] at hratio
    exact (div_le_iff₀ (pow_pos hd _)).mp (hratio.trans (half_le_self (by positivity)))
  have hdiff :
      residual false D θ a b t (ρ t) (δ t) - residual true D θ a b t (ρ t) (δ t) =
        rowGap D θ (t+a) (t+b) (a+1) (ρ t) (δ t) := by simp [residual]
  rw [hdiff]
  exact hle.trans (hu.trans (mul_le_mul_of_nonneg_left hx (pow_nonneg hτ₀.le _)))

end FiniteMath.Boundary.OneSide
end
