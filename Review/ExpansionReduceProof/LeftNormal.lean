module

public import Review.ExpansionReduceProof.Kernel
public import Review.ExpansionReduceProof.Linear

@[expose] public section

/-! # An incompressible left normal -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

/-- For one set `C` of exposed columns. The exposed block, transposed, has the `m` rows of `M` as its
columns. The remaining columns are orthogonal to a normal chosen from the exposed ones. -/
theorem normal_cell {ρ δ α ν η : ℝ} (h : IsLaw ρ δ) (hη : 0 < η) (C : Finset (Fin n)) :
    pr ρ δ {x : Draw m n | (∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧
        ∀ j ∈ C, ∑ i, u i * real x i j = 0) ∧
      ∀ u : Fin m → ℝ, (∀ j ∈ C, ∑ i, u i * real x i j = 0) → ∀ j, ∑ i, u i * real x i j = 0} ≤
      pr ρ δ {x : Draw C.card m | Bad ρ δ α ν η (real x)} + ((1/2 + η) ^ m) ^ (n - C.card) := by
  let e : Fin C.card ↪ Fin n := (C.orderEmbOfFin rfl).toEmbedding
  have he (j : Fin n) : j ∈ C ↔ ∃ a, e a = j := by
    rw [← mem_coe, ← C.range_orderEmbOfFin rfl]
    rfl
  let bad : Set (Draw m n) := {x | Bad ρ δ α ν η (real (fun a i => x i (e a) : Draw C.card m))}
  let A : Set (Draw m n) := {x | x ∉ bad ∧ ∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧
    ∀ j ∈ C, ∑ i, u i * real x i j = 0}
  let G : Set (Draw m n) := {x | x ∈ A ∧
    ∀ u : Fin m → ℝ, (∀ j ∈ C, ∑ i, u i * real x i j = 0) → ∀ j, ∑ i, u i * real x i j = 0}
  have hbad : pr ρ δ bad = pr ρ δ {x : Draw C.card m | Bad ρ δ α ν η (real x)} := by
    rw [← pr_transpose ρ δ {x : Draw C.card m | Bad ρ δ α ν η (real x)},
      ← pr_cols ρ δ e {x : Draw m C.card | xᵀ ∈ {x : Draw C.card m | Bad ρ δ α ν η (real x)}}]
    rfl
  have hcover : {x : Draw m n | (∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧
        ∀ j ∈ C, ∑ i, u i * real x i j = 0) ∧
      ∀ u : Fin m → ℝ, (∀ j ∈ C, ∑ i, u i * real x i j = 0) →
        ∀ j, ∑ i, u i * real x i j = 0} ⊆ bad ∪ G := by
    rintro x ⟨h1, h2⟩
    by_cases hx : x ∈ bad
    · exact Or.inl hx
    · exact Or.inr ⟨⟨hx, h1⟩, h2⟩
  refine (pr_mono h hcover).trans ((pr_union h _ _).trans (add_le_add hbad.le ?_))
  let B : Fin m → Fin n → Prop := fun _ j => j ∉ C
  have hold (x y : Draw m n) (i : Fin m) (j : Fin n) (hj : j ∈ C) : graft B x y i j = x i j :=
    graft_old (not_not.mpr hj) x y
  have hold' (x y : Draw m n) (u : Fin m → ℝ) (j : Fin n) (hj : j ∈ C) :
      ∑ i, u i * real (graft B x y) i j = ∑ i, u i * real x i j :=
    sum_congr rfl fun i _ => congrArg (fun a => u i * letter a) (hold x y i j hj)
  have hcols (x y : Draw m n) : (fun a i => graft B x y i (e a) : Draw C.card m) =
      fun a i => x i (e a) := by
    funext a i
    exact hold x y i _ ((he _).mpr ⟨a, rfl⟩)
  refine (pr_fresh h B (A := A) (b := ((1/2 + η) ^ m) ^ (n - C.card)) (fun x (hx : x ∈ G) => hx.1)
    (fun x y hxy => ?_) fun x hx => ?_).trans ?_
  · obtain ⟨h1, u, h2, h3, h4⟩ := hxy
    refine ⟨fun hn => h1 ?_, u, h2, h3, fun j hj => (hold' x y u j hj).symm.trans (h4 j hj)⟩
    change Bad _ _ _ _ _ (real (fun a i => graft B x y i (e a) : Draw C.card m))
    rw [hcols]
    exact hn
  · obtain ⟨h1, u, h2, h3, h4⟩ := hx
    have hq : wm ρ δ (fun y : Fin m → Fin 3 => ∑ i, u i * letter (y i) = 0) ≤ (1/2 + η) ^ m := by
      by_contra hn
      refine h1 ⟨u, h2, h3, ?_, 0, not_le.mp hn⟩
      funext a
      refine Eq.trans ?_ (h4 (e a) ((he _).mpr ⟨a, rfl⟩))
      change ∑ i, real x i (e a) * u i = _
      exact sum_congr rfl fun i _ => mul_comm _ _
    have hsub : {y : Draw m n | graft B x y ∈ G} ⊆
        {y | ∀ j ∈ Cᶜ, ∑ i, u i * letter (y i j) = 0} := by
      intro y hy j hj
      have h5 := hy.2 u (fun j hj => (hold' x y u j hj).trans (h4 j hj)) j
      refine Eq.trans ?_ h5
      refine sum_congr rfl fun i _ => congrArg (fun a => u i * letter a) ?_
      exact (graft_new (show B i j from mem_compl.mp hj) x y).symm
    refine (pr_mono h hsub).trans ?_
    rw [pr_all_cols ρ δ Cᶜ fun _ y => ∑ i, u i * letter (y i) = 0, prod_const, card_compl,
      Fintype.card_fin]
    exact pow_le_pow_left₀ (wm_nonneg h _) hq _
  · exact mul_le_of_le_one_right (by positivity) (pr_le_one h _)

/-- The rank event with an incompressible left normal. -/
theorem left_normal_rate (h : Regime ρ δ) (j d : ℕ) {α ν : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2)
    (hν : 0 < ν) (hν' : ν ≤ 1) :
    Rate ((1/2) ^ (j + d)) fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧
      ∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧ u ᵥ* real x = 0} := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  have hb0 : 0 < b := lt_trans (by positivity) hb1
  -- the slack `η`
  obtain ⟨η, hη, hηb⟩ : ∃ η : ℝ, 0 < η ∧ (1/2 + η) ^ (j + d) < b := by
    have h1 : ContinuousAt (fun η : ℝ => (1/2 + η) ^ (j + d)) 0 := by fun_prop
    have h2 : (1/2 + (0 : ℝ)) ^ (j + d) < b := by simpa using hb1
    obtain ⟨w, hw, h3⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds h2))
    refine ⟨w / 2, by positivity, h3 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  let q : ℝ := 1/2 + η
  have hq : 0 < q := by positivity
  let D : ℝ := (max 1 b⁻¹) ^ j + ((max 1 q⁻¹) ^ j) ^ (j + d)
  filter_upwards [kernel h hα hα' hν hν' hη (j + d) hb0, poly_absorb hb0.le hb2 D (j + d),
    eventually_ge_atTop (2 * j + d + 1)] with n hK hpoly hn
  have hl := h.law n
  let S := powersetCard (n - j - d) (univ : Finset (Fin n))
  have hcover : {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧
      ∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧ u ᵥ* real x = 0} ⊆ {x | ∃ C ∈ S,
      x ∈ {x : Draw (n - j) n | (∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧
        ∀ j ∈ C, ∑ i, u i * real x i j = 0) ∧
      ∀ u : Fin (n - j) → ℝ, (∀ j ∈ C, ∑ i, u i * real x i j = 0) →
        ∀ j, ∑ i, u i * real x i j = 0}} := by
    rintro x ⟨h1, u, h2, h3, h4⟩
    obtain ⟨C, hC1, hC2⟩ := spanning_cols (real x) (k := n - j - d) (by omega) (by omega)
    exact ⟨C, mem_powersetCard.mpr ⟨subset_univ _, hC1⟩,
      ⟨u, h2, h3, fun j _ => mem_leftKer.mp (mem_leftKer'.mpr h4) j⟩, hC2⟩
  refine (pr_mono hl hcover).trans ((pr_exists hl S _ (b := D * b ^ n) fun C hC => ?_).trans ?_)
  · have hC' := (mem_powersetCard.mp hC).2
    refine (normal_cell hl hη C).trans ?_
    have h1 := hK (n - j) C.card (by omega) (by omega) (by omega) (by omega)
    have h2 : b ^ (n - j) ≤ (max 1 b⁻¹) ^ j * b ^ n := pow_shift hb0 (by omega) (by omega)
    have h3 : (q ^ (n - j)) ^ (n - C.card) ≤ ((max 1 q⁻¹) ^ j) ^ (j + d) * b ^ n := by
      rw [show n - C.card = j + d by omega]
      calc (q ^ (n - j)) ^ (j + d) ≤ ((max 1 q⁻¹) ^ j * q ^ n) ^ (j + d) :=
            pow_le_pow_left₀ (by positivity) (pow_shift hq (by omega) (by omega)) _
        _ = ((max 1 q⁻¹) ^ j) ^ (j + d) * (q ^ (j + d)) ^ n := by
            rw [mul_pow, ← pow_mul q, ← pow_mul q, mul_comm n]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hηb.le n) (by positivity)
    calc _ ≤ b ^ (n - j) + (q ^ (n - j)) ^ (n - C.card) := add_le_add h1 le_rfl
      _ ≤ _ := by
        simp only [D]
        rw [add_mul]
        exact add_le_add h2 h3
  · refine le_trans ?_ hpoly
    have h1 : (S.card : ℝ) ≤ ((n : ℝ) + 1) ^ (j + d) := by
      rw [card_powersetCard, card_univ, Fintype.card_fin,
        ← Nat.choose_symm (show n - j - d ≤ n by omega), show n - (n - j - d) = j + d by omega]
      have h2 : ((n.choose (j + d) : ℕ) : ℝ) ≤ (n : ℝ) ^ (j + d) := by
        exact_mod_cast Nat.choose_le_pow n (j + d)
      refine h2.trans ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _
    calc (S.card : ℝ) * (D * b ^ n) ≤ ((n : ℝ) + 1) ^ (j + d) * (D * b ^ n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end FiniteMath.Verification.ExpansionReduceSteps
end
