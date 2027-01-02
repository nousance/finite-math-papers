module

public import Review.ExpansionSuppMoreProof.BoundsDefs
public import Review.ExpansionSuppProof.Threshold
public import Review.ExpansionSuppProof.Boundary
public import Review.ExpansionProof.BiasLate

@[expose] public section

/-! # Translation of the statement file for the bounds, and its first steps -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset Filter Topology Correction
open scoped Classical

/-! The statement file uses its own names for the objects of `Supp.S`. The definitions agree
word for word. -/

namespace V
export FiniteMath.Verification.ExpansionSuppBounds (Plane Draw mass beta listed Holds full pr law
  union number target missed overlap Regime active one gain signSpan Satisfies five average place
  leftKernel copySum bound switched fiveRows averageRows real letter entry sign)
end V

variable {m n s d j : ℕ} {ρ δ : ℝ}

theorem pr_same : @V.pr m n = Supp.S.pr := rfl
theorem law_same : @V.law m n = Supp.S.law := rfl
theorem missed_same : V.missed = Supp.S.missed := rfl
theorem overlap_same : V.overlap = Supp.S.overlap := rfl
theorem target_same : @V.target = @Supp.S.target := rfl
theorem full_same : @V.full = @Supp.S.full := rfl
theorem listed_same : @V.listed = @Supp.S.listed := rfl
theorem beta_same : @V.beta = @Supp.S.beta := rfl
theorem mass_same : @V.mass = @Supp.S.mass := rfl
theorem kernel_same : @V.leftKernel = @Supp.S.leftKernel := rfl

theorem Regime.old {ρ δ : ℕ → ℝ} (R : V.Regime ρ δ) : Supp.S.Regime ρ δ := ⟨R.prob, R.zero, R.bias⟩

theorem mass_eq (ρ δ : ℝ) (H : V.Plane m) :
    V.mass ρ δ H = actual ρ (pos ρ δ) (neg ρ δ) (Supp.perp H) := Supp.S.mass_eq ρ δ H

theorem fair_eq (H : V.Plane m) : V.mass 0 0 H = fair (Supp.perp H) := Supp.S.fair_eq H

theorem active_eq (H : V.Plane m) : V.active H = active (Supp.perp H) := (Supp.active_perp H).symm

theorem one_eq (H : V.Plane m) (i : Fin m) : V.one H i = zeroFair (Supp.perp H) i := rfl

theorem gain_eq (H : V.Plane m) : V.gain H = gain (Supp.perp H) := by
  unfold V.gain gain
  rw [active_eq]
  exact sum_congr rfl fun i _ => by rw [fair_eq, one_eq]

theorem beta_eq (H : V.Plane m) : V.beta H = 2 ^ finrank ℝ H * fair (Supp.perp H) := by
  rw [V.beta, fair_eq]

theorem beta_one {H : V.Plane m} (hd : finrank ℝ H = d+1) :
    V.beta H = 1 ↔ Supp.perp H ∈ copies m d := by
  rw [copies_iff, Supp.finrank_perp_iff, and_iff_right hd, beta_eq, hd]
  have hc := Core.card_le (Supp.perp H)
  have hdim := Supp.finrank_perp H
  have hle : fair (Supp.perp H) ≤ cutoff d := by
    rw [fair, cutoff, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (2:ℕ)^m = 2 ^ finrank ℝ (Supp.perp H) * 2^(d+1) := by rw [← pow_add]; congr 1; omega
    have h := Nat.mul_le_mul_right (2^(d+1)) hc
    rw [← this] at h
    exact_mod_cast h
  have hp : (0:ℝ) < 2^(d+1) := by positivity
  rw [cutoff, one_div_pow] at hle ⊢
  constructor
  · intro h
    rw [div_le_iff₀ hp, mul_comm, h]
  · intro h
    rw [le_antisymm hle h]
    field_simp

theorem copies_gain (H : V.Plane m) (h : V.beta H = 1) : V.gain H = 0 := by
  obtain hd | ⟨d, hd⟩ : finrank ℝ H = 0 ∨ ∃ d, finrank ℝ H = d+1 := by
    cases finrank ℝ H with
    | zero => exact Or.inl rfl
    | succ d => exact Or.inr ⟨d, rfl⟩
  · rw [Submodule.finrank_eq_zero.mp hd]
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨u, hu, hne⟩ := (mem_filter.mp hi).2
    exact absurd (congrFun ((Submodule.mem_bot ℝ).mp hu) i) hne
  · rw [gain_eq]
    exact Correction.copies_gain ((beta_one hd).mp h)

theorem column (S : ℕ) : ∃ C w : ℝ, 0 < w ∧ ∀ (m : ℕ) (H : V.Plane m), (V.active H).card ≤ S →
    0 < V.mass 0 0 H → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w → 0 < V.mass ρ δ H ∧
      |Real.log (V.mass ρ δ H / V.mass 0 0 H) + ((V.active H).card - V.gain H) * ρ| ≤
        C * (ρ^2 + δ^2) := by
  have hr := Bias.radius_pos S
  have hr' := Bias.radius_le S
  have hK := Bias.constant_pos S
  refine ⟨2 * Bias.constant S + 4 * (S:ℝ)^2, Bias.radius S / 2, half_pos hr, ?_⟩
  intro m H hs hf ρ δ h0 h1 h2
  rw [active_eq] at hs ⊢
  rw [fair_eq] at hf ⊢
  rw [mass_eq, gain_eq]
  have hd2 : δ^2 ≤ Bias.radius S / 2 := by
    have := pow_le_pow_left₀ (abs_nonneg δ) h2 2
    rw [sq_abs] at this
    nlinarith
  have hin : ρ + δ^2 ≤ Bias.radius S := by linarith
  refine ⟨Bias.actual_pos hs hf h0 hin, ?_⟩
  have he := bias_log_estimate hs hf h0 hin
  have hσ := sigma_bound hs
  have h3 : |sigma (Supp.perp H) * δ^2| ≤ 4 * (S:ℝ)^2 * δ^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    exact mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
  have h4 : ρ * δ^2 + δ^4 ≤ δ^2 := by nlinarith [sq_nonneg δ]
  have h5 : Bias.constant S * (ρ^2 + ρ * δ^2 + δ^4) ≤ 2 * Bias.constant S * (ρ^2 + δ^2) := by
    nlinarith [sq_nonneg δ, sq_nonneg ρ]
  unfold biasExponent at he
  rw [abs_le] at he h3 ⊢
  constructor <;> nlinarith [sq_nonneg δ, sq_nonneg ρ, sq_nonneg (S:ℝ), mul_nonneg (sq_nonneg (S:ℝ)) (sq_nonneg ρ)]

theorem perp_sup (H K : V.Plane m) : Supp.perp (H ⊔ K) = Supp.perp H ⊓ Supp.perp K := by
  refine le_antisymm (le_inf (Supp.perp_le.mpr le_sup_left) (Supp.perp_le.mpr le_sup_right)) ?_
  intro x hx u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  have h1 : ∑ i, a i * x i = 0 := hx.1 a ha
  have h2 : ∑ i, b i * x i = 0 := hx.2 b hb
  change ∑ i, (a i + b i) * x i = 0
  simp only [add_mul, sum_add_distrib]
  rw [h1, h2, add_zero]

theorem active_sup (H K : V.Plane m) : V.active (H ⊔ K) = V.active H ∪ V.active K := by
  ext i
  rw [mem_union]
  simp only [V.active, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, hne⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    by_cases h : a i = 0
    · exact Or.inr ⟨b, hb, by simpa [h] using hne⟩
    · exact Or.inl ⟨a, ha, h⟩
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    · exact ⟨u, le_sup_left (a := H) hu, h⟩
    · exact ⟨u, le_sup_right (a := H) hu, h⟩

theorem joins (d : ℕ) : ∃ γ : ℝ, 0 < γ ∧ γ < (1/2)^(d+1) ∧ ∀ (m : ℕ) (H K : V.Plane m),
    H ∈ V.listed m d → K ∈ V.listed m d → H ≠ K →
    d + 1 ≤ finrank ℝ ↥(H ⊔ K) ∧ V.active (H ⊔ K) = V.active H ∪ V.active K ∧
    (V.mass 0 0 (H ⊔ K) ≤ γ ∨ V.mass 0 0 (H ⊔ K) = (1/2)^(d+1) ∧ V.beta (H ⊔ K) = 1 ∧
      finrank ℝ ↥(H ⊔ K) = d + 1 ∧ d + 2 ≤ (V.active (H ⊔ K)).card ∧
      (V.active (H ⊔ K)).card ≤ 2*d+2) := by
  obtain ⟨S, hS⟩ := exists_active_bound (d+1)
  obtain ⟨γ, η, h0, h1, h2, hgap⟩ := actual_gap ((1/2:ℝ)^(d+1)) (by positivity) (S+S)
  refine ⟨γ, h0, h1, fun m H K hH hK hne => ⟨?_, active_sup H K, ?_⟩⟩
  · by_contra h
    have hh : finrank ℝ H = d := hH.1
    have hk : finrank ℝ K = d := hK.1
    have e1 : H = H ⊔ K := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have e2 : K = H ⊔ K := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    exact hne (e1.trans e2.symm)
  · have a := Supp.S.mem_listed.mp hH
    have b := Supp.S.mem_listed.mp hK
    have hne' : Supp.perp H ≠ Supp.perp K := fun h => hne (Supp.perp_injective h)
    rw [fair_eq, perp_sup]
    rcases Supp.inf_cases a b hne' with h | h
    · have hd : finrank ℝ ↥(H ⊔ K) = d+1 := by
        rw [← perp_sup, copies_iff, Supp.finrank_perp_iff] at h
        exact h.1
      have hs := Correction.copies_support h
      refine Or.inr ⟨fair_copies h, (beta_one hd).mpr (by rwa [perp_sup]), hd, ?_⟩
      rw [active_eq, perp_sup]
      exact hs
    · refine Or.inl ?_
      have hc : (active (Supp.perp H ⊓ Supp.perp K)).card ≤ S+S :=
        (card_le_card (active_inf _ _)).trans ((card_union_le _ _).trans
          (Nat.add_le_add (hS _ _ (Supp.strict_witness a).2.2) (hS _ _ (Supp.strict_witness b).2.2)))
      have := hgap _ hc h 0 0 le_rfl h2.le (by rw [abs_zero]; exact h2.le)
      rw [← perp_sup] at this ⊢
      rwa [← fair_eq, V.mass, ← V.mass, mass_eq]

theorem identity (hn : 1 ≤ n) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (point : Bool) :
    let F := V.target point d (n-j) n
    let U := V.union (V.full d (n-j) n)
    let N := fun x => (V.number (V.full d (n-j) n) x : ℝ)
    V.missed point d j n ρ δ - (V.pr ρ δ F - ∑ x, V.law ρ δ x * N x) =
      V.pr ρ δ (U ∩ Fᶜ) + ∑ x, V.law ρ δ x * max (N x - 1) 0 ∧
    V.pr ρ δ (U ∩ Fᶜ) + ∑ x, V.law ρ δ x * max (N x - 1) 0 ≤ V.overlap d j n ρ δ := by
  intro F U N
  have hz : ∀ x, V.number (V.full d (n-j) n) x = 0 ↔ x ∉ U := by
    intro x
    have := Supp.S.number_zero (Supp.S.list d (n-j) n) x
    rwa [Supp.S.coe_list] at this
  have key : V.missed point d j n ρ δ - (V.pr ρ δ F - ∑ x, V.law ρ δ x * N x) =
      V.pr ρ δ (U ∩ Fᶜ) + ∑ x, V.law ρ δ x * max (N x - 1) 0 := by
    change V.pr ρ δ (F ∩ Uᶜ) - _ = _
    simp only [V.pr]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hu : x ∈ U
    · have hN : (1:ℝ) ≤ N x := by
        have : V.number (V.full d (n-j) n) x ≠ 0 := fun h => (hz x).mp h hu
        exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr this)
      rw [max_eq_left (by linarith)]
      by_cases hf : x ∈ F <;> simp [hu, hf] <;> ring
    · have hN : N x = 0 := Nat.cast_eq_zero.mpr ((hz x).mpr hu)
      rw [hN]
      by_cases hf : x ∈ F <;> simp [hu, hf]
  refine ⟨key, ?_⟩
  rw [← key]
  have h := (Supp.S.excess (d := d) (j := j) hn h0 h1 hδ point).2
  rw [Supp.S.remainder, ← Supp.S.mean_eq hn] at h
  exact h

end FiniteMath.Boundary.Expansion.SuppMore.B
end
