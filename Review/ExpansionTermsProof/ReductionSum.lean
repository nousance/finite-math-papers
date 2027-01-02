module

public import Review.ExpansionTermsProof.ReductionBridge

@[expose] public section

/-! # The finite sum over listed spaces, with a cutoff just above `θ 2^(-d)` -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology FiniteMath.Boundary FiniteMath.Boundary.Expansion
open scoped Classical ENNReal

variable {m n d j : ℕ} {ρ δ θ c B : ℝ}

/-- Fair masses above a positive cutoff are multiples of a fixed fraction. -/
theorem fair_discrete (h : ℕ) : ∃ S : ℕ, ∀ (m : ℕ) (V : Core.Space m), closed true V →
    (1/2 : ℝ) ^ h ≤ fair V → ∃ a : ℕ, fair V * 2 ^ S = a := by
  refine ⟨OneSide.supportCap h, fun m V hc hf => ?_⟩
  let v : Witness true ((1/2 : ℝ) ^ h) m 0 :=
    OrderDual.toDual ⟨V, hc, by
      have := Submodule.finrank_le V
      rwa [finrank_pi, Fintype.card_fin] at this, hf⟩
  obtain ⟨T, -, -, -, he, -⟩ := OneSide.template_of_cutoff le_rfl v
  have hs : T.1.val ≤ OneSide.supportCap h := Nat.le_of_lt_succ T.1.isLt
  refine ⟨(Core.accepted (space T.2.val)).card * 2 ^ (OneSide.supportCap h - T.1.val), ?_⟩
  change fair (space v) * _ = _
  rw [← he, fair]
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hs]

/-- A slightly larger cutoff keeps the same spaces. -/
theorem exists_cutoff (hB : 0 < B) (hc : B < c) :
    ∃ C, B < C ∧ C < c ∧ ∀ (m : ℕ) (V : Core.Space m), closed true V → (B < fair V ↔ C ≤ fair V) := by
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hB (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨S, hS⟩ := fair_discrete h
  let a : ℕ := ⌊B * 2 ^ S⌋₊
  have h1 : B * 2 ^ S < a + 1 := Nat.lt_floor_add_one _
  have hp : (0 : ℝ) < 2 ^ S := by positivity
  have h2 : B < ((a : ℝ) + 1) / 2 ^ S := by rwa [lt_div_iff₀ hp]
  obtain ⟨C, hC1, hC2⟩ := exists_between (lt_min hc h2)
  obtain ⟨h3, h4⟩ := lt_min_iff.mp hC2
  refine ⟨C, hC1, h3, fun m V hV => ⟨fun hf => ?_, fun hf => hC1.trans_le hf⟩⟩
  obtain ⟨b, hb⟩ := hS m V hV (hh.le.trans hf.le)
  refine h4.le.trans ?_
  rw [div_le_iff₀ hp, hb]
  have h5 : a < b := by
    refine Nat.floor_lt (by positivity) |>.mpr ?_
    rw [← hb]
    exact mul_lt_mul_of_pos_right hf hp
  exact_mod_cast h5

theorem closed_of_half {V : Core.Space m} (hd : finrank ℝ V + d = m)
    (hf : (1/2 : ℝ) ^ (d + 1) < fair V) : closed true V := by
  have hs : V ∈ Correction.strict m d := by
    rw [Correction.mem_strict]
    refine ⟨Core.span_eq_of_strict ?_, hd, hf⟩
    rw [fair, one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hf
    have h : 2 ^ m < (Core.accepted V).card * 2 ^ (d + 1) := by exact_mod_cast hf
    have h1 : 2 ^ finrank ℝ V * 2 ^ d = 2 ^ m := by rw [← pow_add, hd]
    have h2 : 2 ^ finrank ℝ V * 2 ^ d < 2 * (Core.accepted V).card * 2 ^ d := by
      rw [h1]
      refine h.trans_eq ?_
      rw [pow_succ]
      ring
    exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
  have h1 := (Correction.mem_strict.mp hs).1
  refine le_antisymm (gridSpan_le _ _) ?_
  conv_lhs => rw [← h1]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' := Core.mem_accepted.mp (mem_coe.mp hx)
  obtain ⟨y, hy⟩ : ∃ y : Word m, wordVec y = Core.signs x := by
    refine ⟨fun i => if x i then 1 else 2, funext fun i => ?_⟩
    rw [word_apply]
    change letter (if x i then 1 else 2) = FiniteMath.Review.ExpansionGeometry.sign (x i)
    cases x i <;> simp [letter, FiniteMath.Review.ExpansionGeometry.sign]
  rw [← hy] at hx' ⊢
  exact mem_gridSpan (Or.inl rfl) hx'

/-- The library's sum at the larger cutoff is the paper's sum. -/
theorem sum_eq (hθ : 1/2 ≤ θ) (hB : θ * (1/2) ^ d < B)
    (h : ∀ V : Core.Space m, closed true V → (θ * (1/2) ^ d < fair V ↔ B ≤ fair V)) (e : ℕ) :
    Z true B m d e ρ (pos ρ δ) (neg ρ δ) = ∑ᶠ H ∈ listed θ m d, mass ρ δ H ^ e := by
  have hq : (1/2 : ℝ) ^ (d + 1) ≤ θ * (1/2) ^ d := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hθ (by positivity)
  have hdim (i : Witness true B m d) : finrank ℝ (space i) + d = m := by
    have h1 := (space_listed i).2.1
    have h2 := Correction.defect_le (d := d) (hq.trans (hB.le.trans (space_listed i).2.2))
    by_contra h3
    have h4 : finrank ℝ (space i) + (d + 1) = m := by omega
    have h5 : fair (space i) ≤ (1/2) ^ (d + 1) := by
      rw [fair, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have := Nat.mul_le_mul_right (2 ^ (d + 1)) (Core.card_le (space i))
      rw [← pow_add, h4] at this
      exact_mod_cast this
    linarith [(space_listed i).2.2]
  have hw (i : Witness true B m d) : w i = 1 := by
    have he : univ.filter (fun j => j < i) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      have hl : space i < space j := (mem_filter.mp hj).2
      have h1 := Submodule.finrank_lt_finrank_of_lt hl
      have h2 := hdim i
      have h3 := hdim j
      omega
    rw [w_rec, he, sum_empty, sub_zero]
  have hL : listed θ m d =
      ((univ : Finset (Witness true B m d)).image fun i => Supp.perp (space i) : Set _) := by
    ext H
    rw [mem_coe, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      rw [fair_eq] at h2
      have h3 := Supp.finrank_perp_iff.mpr h1
      have h4 := closed_of_half h3 (hq.trans_lt h2)
      exact ⟨OrderDual.toDual ⟨Supp.perp H, h4, h3.le, (h _ h4).mp h2⟩, mem_univ _,
        Supp.perp_perp H⟩
    · rintro ⟨i, -, rfl⟩
      refine ⟨Supp.finrank_perp_iff.mp ?_, ?_⟩
      · rw [Supp.perp_perp]
        exact hdim i
      · rw [fair_eq, Supp.perp_perp]
        exact hB.trans_le (space_listed i).2.2
  rw [hL, finsum_mem_coe_finset, sum_image, Z]
  · refine sum_congr rfl fun i _ => ?_
    rw [hw i, one_mul, mass_eq, Supp.perp_perp]
  · intro i _ i' _ he
    exact space_injective (Supp.perp_injective he)

/-- The error for each base above `θ 2^(-d)`, uniformly in the law. -/
theorem reduction_uniform {a : ℝ} (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2)
    (hθ : 1/2 ≤ θ) (T : ℝ) (hc : θ * (1/2) ^ d < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ ^ 2 ≤ T →
      |pr ρ δ {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass ρ δ H ^ n| ≤ c ^ n ∧
      |pr ρ δ {x : Draw (n - j) n | (real x).rank + d = n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass ρ δ H ^ n| ≤ c ^ n := by
  have hB : 0 < θ * (1/2) ^ d := by positivity
  obtain ⟨C, hC1, hC2, hC⟩ := exists_cutoff hB hc
  have hC0 := hB.trans hC1
  have hq : (1/2 : ℝ) ^ (d + 1) < C := by
    refine lt_of_le_of_lt ?_ hC1
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hθ (by positivity)
  have hq' (k : ℕ) (hk : d + 1 ≤ k) : (1/2 : ℝ) ^ k < C :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt hq
  obtain ⟨γ, ε, hγ, hγC, hε, -, he⟩ :=
    OneSide.uniform_shapes false (fun h => absurd h (by simp)) true T hC0
  refine ⟨ε, hε, ?_⟩
  filter_upwards [he, eventually_gt_atTop (j + d)] with n hn hnd ρ δ hρ hρε hδ
  have hd : 1 ≤ d := by omega
  have h1 : n - j - (n - j - d) = d := by omega
  have h2 : n - (n - j - d) = j + d := by omega
  have key := hn ρ δ hρ hρε hδ (Or.inl rfl) _ le_rfl (n - j) n (n - j - d)
    (max_eq_right (Nat.sub_le _ _)) (by omega) (by omega) (by
      rw [OneSide.rangeOK, ite_eq_right (by simp), h1, h2]
      exact hq' _ (by omega))
  have hzero (m' k e : ℕ) (hk : d + 1 ≤ k) :
      Z true C m' k e ρ (pos ρ δ) (neg ρ δ) = 0 := OneSide.Z_above_pivot (hq' k hk) _ _ _ _ _ _
  have hs : sides true C (n - j) n d (j + d) ρ δ =
      a * ∑ᶠ H ∈ listed θ (n - j) d, mass ρ δ H ^ n := by
    rw [sides, sum_eq hθ hC1 (hC _)]
    rcases hreg with ⟨h3, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · rw [hzero _ _ _ (by omega), add_zero, one_mul]
    · simp only [Nat.sub_zero, Nat.zero_add]
      rw [sum_eq hθ hC1 (hC _), two_mul]
  unfold OneSide.bothFormulas at key
  dsimp only at key
  rw [h1, h2, hs, sides, hzero _ _ _ (by omega), hzero _ _ _ (by omega), add_zero, sub_zero] at key
  have hle : γ ^ n ≤ c ^ n := pow_le_pow_left₀ hγ.le (hγC.trans hC2).le n
  constructor
  · rw [pr_eq ρ δ _ (fun x : Sample (n - j) n => (realMat x).rank ≤ n - j - d)]
    · exact key.1.trans hle
    · intro x
      rw [Set.mem_ofPred_eq, real_flip]
      omega
  · rw [pr_eq ρ δ _ (fun x : Sample (n - j) n => (realMat x).rank = n - j - d)]
    · exact key.2.trans hle
    · intro x
      rw [Set.mem_ofPred_eq, real_flip]
      omega

theorem Regime.eventually {ρ δ : ℕ → ℝ} (h : Regime ρ δ) :
    ∃ T, ∀ w : ℝ, 0 < w → ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n ∧ ρ n ≤ w ∧ (n : ℝ) * δ n ^ 2 ≤ T := by
  obtain ⟨T, hT⟩ := h.bias
  refine ⟨T, fun w hw => ?_⟩
  filter_upwards [h.zero.eventually (ge_mem_nhds hw)] with n hn
  exact ⟨(h.law n).1, hn, hT n⟩

theorem reduction {a : ℝ} (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2)
    (hθ : 1/2 ≤ θ) {ρ δ : ℕ → ℝ} (h : Regime ρ δ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤ ENNReal.ofReal (θ * (1/2) ^ d) ∧
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d = n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  obtain ⟨T, hT⟩ := h.eventually
  constructor <;> refine base_le (by positivity) fun c hc => ?_ <;>
    obtain ⟨w, hw, hn⟩ := reduction_uniform hreg hθ T hc <;>
    filter_upwards [hn, hT w hw] with n h1 h2
  · exact (h1 _ _ h2.1 h2.2.1 h2.2.2).1
  · exact (h1 _ _ h2.1 h2.2.1 h2.2.2).2

end FiniteMath.Verification.ExpansionTermsReduction
end
