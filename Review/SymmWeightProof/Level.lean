module

public import Review.SymmWeightProof.HeavyRect
public import Review.SymmWeightProof.Named

@[expose] public section

/-! # The weight of the pivots of one level -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s : ℕ}

/-- What a pair of names has to do for one pivot, in terms of dimensions. -/
def ServesD {m₁ m₂ : ℕ} (H₁ : Matrix (Fin m₁) (Fin s) ℤ) (H₂ : Matrix (Fin m₂) (Fin s) ℤ) (e : ℕ)
    (w : ℝ) (U : Board s) : Prop :=
  ∃ Y₁ Y₂ : Finset (Cube s), diffs Y₁ ≤ nameSpace H₁ ∧ diffs Y₂ ≤ nameSpace H₂ ∧
    Module.finrank ℚ (nameSpace H₁) ≤ Module.finrank ℚ (diffs Y₁) + e ∧
    Module.finrank ℚ (nameSpace H₂) ≤ Module.finrank ℚ (diffs Y₂) + e ∧
    w ≤ Module.finrank ℚ (diffs Y₁) ∧ w ≤ Module.finrank ℚ (diffs Y₂) ∧
    ∀ u ∈ diffs Y₁, ∀ v ∈ diffs Y₂, u ⬝ᵥ (rational U)⁻¹.mulVec v = 0

theorem served_mass (hs : 1 ≤ s) {κ : ℝ} (κ0 : 0 ≤ κ) {σ : Sym2 (Fin s) → Bool → ℝ}
    (hσ : IsSym ((2:ℝ)^κ) σ) {Q : ℝ} (hQ : NamedMass s κ σ Q) {m₁ m₂ : ℕ} (H₁ : Matrix (Fin m₁) (Fin s) ℤ)
    (H₂ : Matrix (Fin m₂) (Fin s) ℤ) (h₁ : ∀ i j, |H₁ i j| ≤ s) (h₂ : ∀ i j, |H₂ i j| ≤ s)
    (e : ℕ) (w : ℝ) (hw : w ≤ s/2) :
    ∑ U ∈ (pivots s).filter (ServesD H₁ H₂ e w), bwt σ U ≤
      (2:ℝ)^(κ*((s:ℝ)^2/2 - (w-1)*s/4 + e*s) + Q) := by
  rcases ((pivots s).filter (ServesD H₁ H₂ e w)).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
  · rw [h0, sum_empty]; positivity
  obtain ⟨-, Y₁, Y₂, a1, a2, -, -, a5, a6, -⟩ := mem_filter.1 h0
  have D₁ : w ≤ Module.finrank ℚ (nameSpace H₁) := a5.trans (Nat.cast_le.2 (Submodule.finrank_mono a1))
  have D₂ : w ≤ Module.finrank ℚ (nameSpace H₂) := a6.trans (Nat.cast_le.2 (Submodule.finrank_mono a2))
  set d := min (min (Module.finrank ℚ (nameSpace H₁)) (Module.finrank ℚ (nameSpace H₂))) (s/2) with hd
  have dw : w - 1 ≤ d := by
    have h3 : (s:ℝ)/2 ≤ ((s/2 : ℕ) : ℝ) + 1 := by
      have : s ≤ 2*(s/2) + 1 := by omega
      have : (s:ℝ) ≤ 2*((s/2 : ℕ):ℝ) + 1 := by exact_mod_cast this
      linarith
    rw [hd, Nat.cast_min, Nat.cast_min]
    exact le_min (le_min (by linarith) (by linarith)) (by linarith)
  obtain ⟨m₁', H₁', b1, b2, b3⟩ := trim_name hs H₁ h₁ rfl
    ((min_le_left _ _).trans (min_le_left _ _) : d ≤ Module.finrank ℚ (nameSpace H₁))
  obtain ⟨m₂', H₂', c1, c2, c3⟩ := trim_name hs H₂ h₂ rfl
    ((min_le_left _ _).trans (min_le_right _ _) : d ≤ Module.finrank ℚ (nameSpace H₂))
  obtain ⟨Λ₁, l1, l2⟩ := basis_matrix _ d b3
  obtain ⟨Λ₂, l3, l4⟩ := basis_matrix _ d c3
  obtain ⟨F₁, -, f2⟩ := basis_matrix (nameSpace H₁) _ rfl
  obtain ⟨F₂, -, f4⟩ := basis_matrix (nameSpace H₂) _ rfl
  obtain ⟨G₁, g1⟩ := factor_through F₁ Λ₁ (by rw [l2, f2]; exact b2)
  obtain ⟨G₂, g2⟩ := factor_through F₂ Λ₂ (by rw [l4, f4]; exact c2)
  have main := hQ d (2*e) (by have : d ≤ s/2 := min_le_right _ _
                              omega) m₁' m₂' H₁' H₂' b1 c1 Λ₁ Λ₂ l1 l3 l2 l4
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hσ.bwt_nonneg U)
    (main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  · obtain ⟨hUp, Z₁, Z₂, z1, z2, z3, z4, -, -, z7⟩ := mem_filter.1 hU
    obtain ⟨-, hgood, hunit⟩ := mem_filter.1 hUp
    refine mem_filter.2 ⟨mem_univ _, hgood.1, (Matrix.isUnit_iff_isUnit_det _).1 hunit, ?_⟩
    obtain ⟨P₁, p1, p2⟩ := basis_matrix (diffs Z₁) _ rfl
    obtain ⟨P₂, p3, p4⟩ := basis_matrix (diffs Z₂) _ rfl
    have o : P₁ᵀ * (rational U)⁻¹ * P₂ = 0 := by
      ext i j
      have i1 : (fun k => P₁ k i) ∈ diffs Z₁ := by
        rw [← p2]; exact ⟨Pi.single i 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
      have i2 : (fun k => P₂ k j) ∈ diffs Z₂ := by
        rw [← p4]; exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
      rw [Matrix.mul_assoc]
      exact z7 _ i1 _ i2
    have cr := cross_rank (rational U)⁻¹ F₁ F₂ P₁ P₂ (factor_through F₁ P₁ (by rw [p2, f2]; exact z1))
      (factor_through F₂ P₂ (by rw [p4, f4]; exact z2)) o
    rw [p1, p3] at cr
    have e1 : Λ₁ᵀ * (rational U)⁻¹ * Λ₂ = G₁ᵀ * (F₁ᵀ * (rational U)⁻¹ * F₂) * G₂ := by
      rw [g1, g2, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    change (Λ₁ᵀ * (rational U)⁻¹ * Λ₂).rank ≤ _
    rw [e1]
    refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans ?_
    omega
  · have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    push_cast
    have : (s:ℝ)^2/2 - d*s/4 + 2*e*s/2 ≤ (s:ℝ)^2/2 - (w-1)*s/4 + e*s := by nlinarith
    have := mul_le_mul_of_nonneg_left this κ0
    linarith

/-- A pivot with a heavy set of `t` bits, for one of the label grids in `Fam`. -/
def Big (η : ℝ) (Fam : (Fin s → Fin s → Bool → ℝ) → Prop) (t : ℝ) (U : Board s) : Prop :=
  ∃ u, Fam u ∧ ∃ X c, (2:ℝ)^t ≤ mass (labW u) (hvy η U u X c)

theorem level_mass {β B κ a Q : ℝ} {M e : ℕ} (h : Regime β B s) (κ0 : 0 < κ)
    {σ : Sym2 (Fin s) → Bool → ℝ} (hσ : IsSym ((2:ℝ)^κ) σ) (hQ : NamedMass s κ σ Q)
    (hC : CatalogueAt s M e a) (a0 : 0 ≤ a) (Fam : (Fin s → Fin s → Bool → ℝ) → Prop)
    (hF : ∀ u, Fam u → ∀ c, IsGrid ((2:ℝ)^κ) (u c)) (t : ℝ) (t0 : 0 < t) :
    ∑ U ∈ (pivots s).filter (Big (dens β s) Fam t), bwt σ U ≤
      (M:ℝ)^2 * (2:ℝ)^(κ*((s:ℝ)^2/2 + e*s) - (t - lossC B s - 1 - a - κ)*s/4 + Q) := by
  rcases ((pivots s).filter (Big (dens β s) Fam t)).eq_empty_or_nonempty with he | ⟨U₀, hU₀⟩
  · rw [he, sum_empty]; positivity
  obtain ⟨hp₀, u₀, hu₀, X₀, c₀, h₀⟩ := mem_filter.1 hU₀
  have half := heavy_half_mass h κ0.le U₀ hp₀ u₀ (hF u₀ hu₀) X₀ c₀ t t0 h₀
  obtain ⟨m, H, hH, cat⟩ := hC
  set w := (t - lossC B s - 1 - a)/κ with hw
  have ew : κ*w = t - lossC B s - 1 - a := by rw [hw]; field_simp
  have wle : w ≤ s/2 := by
    rw [hw, div_le_iff₀ κ0]; linarith
  have cover : ∀ U ∈ (pivots s).filter (Big (dens β s) Fam t), ∃ k : Fin M × Fin M,
      U ∈ (pivots s).filter (ServesD (H k.1) (H k.2) e w) := by
    intro U hU
    obtain ⟨hUp, u, hu, X, c, hX⟩ := mem_filter.1 hU
    obtain ⟨c', X', Y', n1, n2, l1, l2, ⟨t1, t1p, t1h⟩, ⟨t2, t2p, t2h⟩, orth⟩ :=
      heavy_rect_mass h U hUp u (hF u hu) X c ((Real.one_lt_rpow one_lt_two t0).trans_le hX)
    obtain ⟨k₁, Z₁, z1, -, z3, z4, z5⟩ := cat X' n1
    obtain ⟨k₂, Z₂, u1, -, u3, u4, u5⟩ := cat Y' n2
    have big : ∀ (c : Fin s) (S Z : Finset (Cube s)) (v : ℝ), 0 < v →
        (∀ x ∈ S, v ≤ wgt (u c) x ∧ wgt (u c) x ≤ 2*v) → Z ⊆ S → (S.card:ℝ) ≤ (2:ℝ)^a * Z.card →
        (2:ℝ)^t ≤ (2:ℝ)^lossC B s * mass (wgt (u c)) S → w ≤ Module.finrank ℚ (diffs Z) := by
      intro c S Z v v0 hv hZ hcard hm
      have b1 : mass (wgt (u c)) S ≤ 2*v*S.card := by
        calc mass (wgt (u c)) S ≤ ∑ _x ∈ S, 2*v := sum_le_sum fun x hx => (hv x hx).2
          _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
      have b2 : v*Z.card ≤ mass (wgt (u c)) Z := by
        calc v*Z.card = ∑ _x ∈ Z, v := by rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := sum_le_sum fun x hx => (hv x (hZ hx)).1
      have b3 := b2.trans (cube_mass κ0.le (hF u hu c) Z)
      have b4 : (2:ℝ)^t ≤ (2:ℝ)^(lossC B s + 1 + a + κ*Module.finrank ℚ (diffs Z)) := by
        calc (2:ℝ)^t ≤ (2:ℝ)^lossC B s * (2*v*((2:ℝ)^a * Z.card)) := hm.trans
              (mul_le_mul_of_nonneg_left (b1.trans (by gcongr)) (by positivity))
          _ = (2:ℝ)^lossC B s * 2 * (2:ℝ)^a * (v*Z.card) := by ring
          _ ≤ (2:ℝ)^lossC B s * 2 * (2:ℝ)^a * (2:ℝ)^(κ*Module.finrank ℚ (diffs Z)) := by gcongr
          _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
      have b5 := (Real.rpow_le_rpow_left_iff one_lt_two).1 b4
      rw [hw, div_le_iff₀ κ0]; linarith
    exact ⟨(k₁, k₂), mem_filter.2 ⟨hUp, Z₁, Z₂, z4, u4, z5, u5,
      big c X' Z₁ t1 t1p t1h z1 z3 (hX.trans l1), big c' Y' Z₂ t2 t2p t2h u1 u3 (hX.trans l2),
      diffs_orth _ _ _ fun x hx x' hx' y hy y' hy' =>
        orth x (z1 hx) x' (z1 hx') y (u1 hy) y' (u1 hy')⟩⟩
  have w0 : ∀ (k : Fin M × Fin M) U, 0 ≤ if U ∈ (pivots s).filter (ServesD (H k.1) (H k.2) e w) then bwt σ U else 0 :=
    fun k U => by
      split
      · exact hσ.bwt_nonneg U
      · exact le_rfl
  calc _ ≤ ∑ U ∈ (pivots s).filter (Big (dens β s) Fam t), ∑ k : Fin M × Fin M,
        if U ∈ (pivots s).filter (ServesD (H k.1) (H k.2) e w) then bwt σ U else 0 := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨k, hk⟩ := cover U hU
        refine le_trans ?_ (single_le_sum (fun k _ => w0 k U) (mem_univ k))
        rw [ite_eq_left hk]
    _ ≤ ∑ k : Fin M × Fin M, ∑ U ∈ (pivots s).filter (ServesD (H k.1) (H k.2) e w), bwt σ U := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun U hU => (mem_filter.1 hU).2) fun U _ _ => hσ.bwt_nonneg U
    _ ≤ ∑ _k : Fin M × Fin M, (2:ℝ)^(κ*((s:ℝ)^2/2 - (w-1)*s/4 + e*s) + Q) :=
        sum_le_sum fun k _ => served_mass h.hs κ0.le hσ hQ _ _ (hH _) (hH _) e w wle
    _ = _ := by
        have e1 : κ*((s:ℝ)^2/2 - (w-1)*s/4 + e*s) + Q =
            κ*((s:ℝ)^2/2 + e*s) - (t - lossC B s - 1 - a - κ)*s/4 + Q := by
          rw [← ew]; ring
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, e1]; push_cast; ring

end FiniteMath.SymmWeight
