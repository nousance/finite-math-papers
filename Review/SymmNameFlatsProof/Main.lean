module

public import Review.SymmNameFlatsProof.Defs

@[expose] public section

/-! # Subflat transfer, spread reduction, fibre names and the two-flat threshold -/

noncomputable section
namespace FiniteMath.SymmName
open Module

variable {K : Type} [Field K] {t : ℕ}

theorem transfer (W' W : AffineSubspace K (Fin t → K)) (_hW' : Closed W') (_hW : Closed W)
    (h : W' ≤ W) (S : Submodule K (Fin t → K)) :
    cost S W ≤ cost S W' + ((dim W : ℝ) - dim W') ∧
    excess S W ≤ excess S W' ∧
    (∀ ε : ℝ, cost S W' ≤ deficiency W' + ε →
      cost S W ≤ deficiency W + (rate W - rate W') + ε) ∧
    (∀ ε : ℝ, cost S W ≤ deficiency W + ε →
      cost S W' ≤ deficiency W' + ε + (4 * ((dim W : ℝ) - dim W') - (rate W - rate W'))) := by
  have hd := AffineSubspace.direction_le h
  have h1 : (finrank K (S ⊓ W'.direction : Submodule K (Fin t → K)) : ℝ) ≤
      finrank K (S ⊓ W.direction : Submodule K (Fin t → K)) := by exact_mod_cast inf_mono S hd
  have h2 : (finrank K (S ⊓ W.direction : Submodule K (Fin t → K)) : ℝ) + dim W' ≤
      finrank K (S ⊓ W'.direction : Submodule K (Fin t → K)) + dim W := by
    exact_mod_cast inf_step S hd
  unfold cost loss excess deficiency
  refine ⟨by linarith, by linarith, fun ε h => by linarith, fun ε h => by linarith⟩

theorem spread_exists (W : AffineSubspace K (Fin t → K)) (hW : Closed W) (κ : ℝ) (hκ : 1 < κ) :
    ∃ W' ≤ W, Closed W' ∧ Spread κ (cubeSet W') ∧
      rate W - deficiency W / (κ - 1) ≤ rate W' ∧ deficiency W' ≤ deficiency W := by
  classical
  have hκ0 : 0 < κ := by linarith
  let φ : Set (Fin t → K) → ℝ := fun Y => Real.logb 2 Y.ncard - dim (affineSpan K Y) / κ
  have hfin : {Y : Set (Fin t → K) | Y ⊆ cubeSet W ∧ Y.Nonempty}.Finite :=
    (cubeSet_finite W).finite_subsets.subset fun Y h => h.1
  obtain ⟨Y, ⟨hY, hYn⟩, hmax⟩ := hfin.exists_maximalFor φ _ ⟨cubeSet W, le_rfl, hW.1⟩
  have hmax' : ∀ X : Set (Fin t → K), X ⊆ cubeSet W → X.Nonempty → φ X ≤ φ Y := by
    intro X h1 h2
    by_contra h
    exact h (hmax ⟨h1, h2⟩ (not_le.1 h).le)
  obtain ⟨hcl, hsub⟩ := closed_span Y hYn fun x hx => (hY hx).2
  have hle : affineSpan K Y ≤ W := affineSpan_le_of_subset_coe fun x hx => (hY hx).1
  set W' := affineSpan K Y with hW'
  have hφ : ∀ U : AffineSubspace K (Fin t → K), Closed U → φ (cubeSet U) = rate U - dim U / κ := by
    intro U hU
    simp only [φ, rate, hU.2]
  have hZW : cubeSet W' ⊆ cubeSet W := fun x hx => ⟨hle hx.1, hx.2⟩
  have hYfin := (cubeSet_finite W).subset hY
  have hge : φ Y ≤ φ (cubeSet W') := by
    rw [hφ W' hcl]
    have : Real.logb 2 Y.ncard ≤ rate W' := by
      refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
      · exact_mod_cast (Set.ncard_pos hYfin).2 hYn
      · exact_mod_cast Set.ncard_le_ncard hsub (cubeSet_finite W')
    simp only [φ, ← hW']; linarith
  refine ⟨W', hle, hcl, ?_, ?_⟩
  · intro F c hne hc hdim
    rw [hcl.2] at hne hdim
    rcases Set.eq_empty_or_nonempty (cubeSet W' ∩ F) with h0 | hn
    · rw [h0]; simp; positivity
    have h1 := hmax' (cubeSet W' ∩ F) (Set.inter_subset_left.trans hZW) hn
    have h2 := h1.trans hge
    rw [hφ W' hcl] at h2
    have h3 : dim (affineSpan K (cubeSet W' ∩ F)) ≤ dim (F ⊓ W') :=
      dim_mono (affineSpan_le_of_subset_coe fun x hx => ⟨hx.2, hx.1.1⟩)
    have h4 : (dim (affineSpan K (cubeSet W' ∩ F)) : ℝ) ≤ dim W' - c := by
      have : dim (affineSpan K (cubeSet W' ∩ F)) + c ≤ dim W' := by omega
      have : (dim (affineSpan K (cubeSet W' ∩ F)) : ℝ) + c ≤ dim W' := by exact_mod_cast this
      linarith
    have h5 := div_le_div_of_nonneg_right h4 hκ0.le
    simp only [φ] at h2
    have hp1 : 0 < ((cubeSet W' ∩ F).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos ((cubeSet_finite W').subset Set.inter_subset_left)).2 hn
    have hp2 : 0 < ((cubeSet W').ncard : ℝ) := by exact_mod_cast ncard_pos hcl
    rw [← Real.logb_le_logb (b := 2) (by norm_num) hp1 (by positivity),
      Real.logb_mul (by positivity) hp2.ne', Real.logb_rpow (by norm_num) (by norm_num)]
    have : (dim W' - c : ℝ) / κ = dim W' / κ - c / κ := by ring
    unfold rate at h2
    rw [neg_div]; linarith
  · have h1 := (hmax' (cubeSet W) le_rfl hW.1).trans hge
    rw [hφ W hW, hφ W' hcl] at h1
    have h2 := rate_le W'
    have hC : (dim W' : ℝ) ≤ dim W := by exact_mod_cast dim_mono hle
    have hk : 0 < κ - 1 := by linarith
    have e1 : κ * rate W - dim W ≤ κ * rate W' - dim W' := by
      have := mul_le_mul_of_nonneg_left h1 hκ0.le
      have a1 : κ * (rate W - dim W / κ) = κ * rate W - dim W := by field_simp
      have a2 : κ * (rate W' - dim W' / κ) = κ * rate W' - dim W' := by field_simp
      linarith
    unfold deficiency
    constructor
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hk]
      nlinarith
    · nlinarith

theorem spread_naming (κ : ℕ → ℝ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ W : AffineSubspace K (Fin t → K), Closed W →
      ∃ W' ≤ W, Closed W' ∧ Spread (κ t) (cubeSet W') ∧
        ∀ (S : Submodule K (Fin t → K)) (ε : ℝ), cost S W' ≤ deficiency W' + ε →
          cost S W ≤ deficiency W + ε + δ * t := by
  obtain ⟨t₀, h₀⟩ := Filter.eventually_atTop.1 (hκ.eventually_ge_atTop (1 + 1/δ))
  refine ⟨t₀, fun t ht W hW => ?_⟩
  have h1 := h₀ t ht
  have h2 : 0 < 1/δ := by positivity
  obtain ⟨W', hle, hcl, hs, hr, _⟩ := spread_exists W hW (κ t) (by linarith)
  refine ⟨W', hle, hcl, hs, fun S ε h => ?_⟩
  have h3 := (transfer W' W hcl hW hle S).2.2.1 ε h
  have h4 : deficiency W / (κ t - 1) ≤ δ * t := by
    rw [div_le_iff₀ (by linarith)]
    have h5 := deficiency_le W
    have h6 : 1 ≤ δ * (κ t - 1) := by
      have := mul_le_mul_of_nonneg_left (show 1/δ ≤ κ t - 1 by linarith) hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at this
    nlinarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  linarith

theorem fibre {E : Type} [AddCommGroup E] [Module K E] (W : AffineSubspace K (Fin t → K))
    (hW : Closed W) (ψ : (Fin t → K) →ᵃ[K] E) (c : E)
    (hc : ∀ c' : E, (cubeSet W ∩ ψ ⁻¹' {c'}).ncard ≤ (cubeSet W ∩ ψ ⁻¹' {c}).ncard) :
    let W' := affineSpan K (cubeSet W ∩ ψ ⁻¹' {c})
    Closed W' ∧ cubeSet W' = cubeSet W ∩ ψ ⁻¹' {c} ∧ W'.direction ≤ W.direction ∧
      excess W'.direction W = 0 ∧
      cost W'.direction W ≤ deficiency W + Real.logb 2 (ψ '' cubeSet W).ncard := by
  classical
  intro W'
  set Z := cubeSet W with hZ
  have hZf : Z.Finite := cubeSet_finite W
  obtain ⟨z, hz⟩ := hW.1
  have hne : (Z ∩ ψ ⁻¹' {c}).Nonempty := by
    have h1 : 0 < (Z ∩ ψ ⁻¹' {ψ z}).ncard :=
      (Set.ncard_pos (hZf.subset Set.inter_subset_left)).2 ⟨z, hz, rfl⟩
    exact (Set.ncard_pos (hZf.subset Set.inter_subset_left)).1 (h1.trans_le (hc (ψ z)))
  obtain ⟨hcl, hsub⟩ := closed_span (Z ∩ ψ ⁻¹' {c}) hne fun x hx => hx.1.2
  have hle : W' ≤ W := affineSpan_le_of_subset_coe fun x hx => hx.1.1
  have hconst : ∀ x ∈ W', ψ x = c := by
    have : W' ≤ (affineSpan K {c}).comap ψ :=
      affineSpan_le_of_subset_coe fun x hx => by
        simpa using hx.2
    intro x hx
    simpa using this hx
  have hcube : cubeSet W' = Z ∩ ψ ⁻¹' {c} :=
    Set.Subset.antisymm (fun x hx => ⟨⟨hle hx.1, hx.2⟩, hconst x hx.1⟩) hsub
  have hdir := AffineSubspace.direction_le hle
  have hinf : W'.direction ⊓ W.direction = W'.direction := inf_eq_left.2 hdir
  have hex : excess W'.direction W = 0 := by
    unfold excess; rw [hinf, sub_self]
  refine ⟨hcl, hcube, hdir, hex, ?_⟩
  have hcount : Z.ncard ≤ (ψ '' Z).ncard * (Z ∩ ψ ⁻¹' {c}).ncard := by
    have h1 := Finset.card_le_mul_card_image (f := ψ) hZf.toFinset (Z ∩ ψ ⁻¹' {c}).ncard (by
      intro b _
      refine le_trans (le_of_eq ?_) (hc b)
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; simp)
    rw [Set.ncard_eq_toFinset_card Z hZf]
    have h2 : (ψ '' Z).ncard = (hZf.toFinset.image ψ).card := by
      rw [← Set.ncard_coe_finset]; simp
    rw [h2, mul_comm]; exact h1
  have hp1 : 0 < (Z.ncard : ℝ) := by exact_mod_cast ncard_pos hW
  have hp2 : 0 < ((Z ∩ ψ ⁻¹' {c}).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (hZf.subset Set.inter_subset_left)).2 hne
  have hp3 : 0 < ((ψ '' Z).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (hZf.image ψ)).2 (hW.1.image ψ)
  have h1 : rate W ≤ Real.logb 2 (ψ '' Z).ncard + rate W' := by
    unfold rate
    rw [hcube, ← Real.logb_mul hp3.ne' hp2.ne']
    exact Real.logb_le_logb_of_le (by norm_num) hp1 (by exact_mod_cast hcount)
  have h2 := rate_le W'
  unfold cost
  rw [hex]
  unfold loss deficiency
  rw [hinf]
  change (dim W : ℝ) - dim W' + _ ≤ _
  linarith

theorem two_flat (W₁ W₂ : AffineSubspace K (Fin t → K))
    (hσ : rate W₂ ≤ rate W₁) (ε : ℝ) (_hε : 0 ≤ ε) :
    ((∃ S : Submodule K (Fin t → K), cost S W₁ ≤ deficiency W₁ + ε ∧
        cost S W₂ ≤ deficiency W₂ + ε) ↔
      3 * (⌈rate W₁ - ε⌉₊ : ℝ) + rate W₂ - ε ≤
        4 * finrank K (W₁.direction ⊓ W₂.direction : Submodule K (Fin t → K))) ∧
    (3 * (⌈rate W₁ - ε⌉₊ : ℝ) + rate W₂ - ε ≤
        4 * finrank K (W₁.direction ⊓ W₂.direction : Submodule K (Fin t → K)) →
      ∃ S ≤ W₁.direction, finrank K S = ⌈rate W₁ - ε⌉₊ ∧
        cost S W₁ ≤ deficiency W₁ + ε ∧ cost S W₂ ≤ deficiency W₂ + ε) := by
  set m := ⌈rate W₁ - ε⌉₊ with hm
  set D₁ := W₁.direction
  set D₂ := W₂.direction
  set l := finrank K (D₁ ⊓ D₂ : Submodule K (Fin t → K)) with hl
  have hcost : ∀ (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)),
      cost S W ≤ deficiency W + ε ↔ 3 * (finrank K S : ℝ) + rate W - ε ≤
        4 * finrank K (S ⊓ W.direction : Submodule K (Fin t → K)) := by
    intro S W
    unfold cost loss excess deficiency
    constructor <;> intro h <;> linarith
  have hmge : rate W₁ - ε ≤ m := Nat.le_ceil _
  have back : 3 * (m : ℝ) + rate W₂ - ε ≤ 4 * l →
      ∃ S ≤ D₁, finrank K S = m ∧ cost S W₁ ≤ deficiency W₁ + ε ∧
        cost S W₂ ≤ deficiency W₂ + ε := by
    intro h
    have hmd : m ≤ finrank K D₁ := by
      rw [hm, Nat.ceil_le]
      have := rate_le W₁
      change rate W₁ ≤ (finrank K D₁ : ℝ) at this
      linarith
    obtain ⟨S, hS1, hS2, hS3⟩ : ∃ S ≤ D₁, finrank K S = m ∧
        min m l ≤ finrank K (S ⊓ D₂ : Submodule K (Fin t → K)) := by
      rcases le_total m l with hml | hml
      · obtain ⟨S, -, h2, h3⟩ := exists_between (⊥ : Submodule K (Fin t → K)) m (by simp)
          (D₁ ⊓ D₂) bot_le hml
        refine ⟨S, h2.trans inf_le_left, h3, ?_⟩
        rw [inf_eq_left.2 (h2.trans inf_le_right), h3]
        exact min_le_left _ _
      · obtain ⟨S, h1, h2, h3⟩ := exists_between (D₁ ⊓ D₂) m hml D₁ inf_le_left hmd
        refine ⟨S, h2, h3, (min_le_right _ _).trans ?_⟩
        exact Submodule.finrank_mono (le_inf h1 inf_le_right)
    refine ⟨S, hS1, hS2, (hcost S W₁).2 ?_, (hcost S W₂).2 ?_⟩
    · rw [inf_eq_left.2 hS1, hS2]; linarith
    · rw [hS2]
      have h4 : ((min m l : ℕ) : ℝ) ≤ finrank K (S ⊓ D₂ : Submodule K (Fin t → K)) := by
        exact_mod_cast hS3
      rcases le_total m l with hml | hml
      · rw [min_eq_left hml] at h4; linarith
      · rw [min_eq_right hml] at h4; linarith
  refine ⟨⟨?_, fun h => ?_⟩, back⟩
  · rintro ⟨S, hS1, hS2⟩
    rw [hcost] at hS1 hS2
    set h := finrank K S
    set s₁ := finrank K (S ⊓ D₁ : Submodule K (Fin t → K)) with hs1
    set s₂ := finrank K (S ⊓ D₂ : Submodule K (Fin t → K)) with hs2
    have a1 : s₁ ≤ h := Submodule.finrank_mono inf_le_left
    have a3 : s₁ + s₂ ≤ h + l := by
      have e := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ D₁) (S ⊓ D₂)
      have e1 : finrank K ((S ⊓ D₁) ⊔ (S ⊓ D₂) : Submodule K (Fin t → K)) ≤ h :=
        Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
      have e2 : finrank K ((S ⊓ D₁) ⊓ (S ⊓ D₂) : Submodule K (Fin t → K)) ≤ l :=
        Submodule.finrank_mono (inf_le_inf inf_le_right inf_le_right)
      omega
    have b1 : (s₁ : ℝ) ≤ h := by exact_mod_cast a1
    have b3 : (s₁ : ℝ) + s₂ ≤ h + l := by exact_mod_cast a3
    have hhm : m ≤ h := by rw [hm, Nat.ceil_le]; linarith
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have : rate W₁ - ε ≤ 0 := by rw [h0] at hmge; simpa using hmge
      rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_add]
      have : (0:ℝ) ≤ l := Nat.cast_nonneg l
      linarith
    have hlt : (m : ℝ) < rate W₁ - ε + 1 := Nat.ceil_lt_add_one (Nat.ceil_pos.1 hpos).le
    rcases Nat.eq_or_lt_of_le hhm with he | hgt
    · have hs : s₁ = h := by
        by_contra hne
        have : s₁ + 1 ≤ h := by omega
        have : (s₁ : ℝ) + 1 ≤ h := by exact_mod_cast this
        have e : (m : ℝ) = h := by exact_mod_cast he
        linarith
      have : (s₁ : ℝ) = h := by exact_mod_cast hs
      have e : (m : ℝ) = h := by exact_mod_cast he
      linarith
    · have : (m : ℝ) + 1 ≤ h := by exact_mod_cast hgt
      linarith
  · obtain ⟨S, -, -, h1, h2⟩ := back h
    exact ⟨S, h1, h2⟩

end FiniteMath.SymmName
