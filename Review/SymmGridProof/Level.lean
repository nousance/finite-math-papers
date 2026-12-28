module

public import Review.SymmGridProof.Heavy
public import Review.SymmWeightProof.Level

@[expose] public section

/-! # The weight of the pivots of one level -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when loss loss_nonneg Regime dens lights costC pow_two
  costC_nonneg family_mass label_mass heavy_dense lossC batchC sum_le_inj sum_cover rankLoss)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {n s d q n₀ c₀ : ℕ}
  {β B κ : ℝ}

/-- A catalogue of named subspaces, each with a controlled basis. -/
def CatalogueK (b : Module.Basis (Fin l) ℚ K) (Γ : Pool K) (n₀ c₀ s M e : ℕ) (a : ℝ) : Prop :=
  ∃ (m : Fin M → ℕ) (H : ∀ k, Matrix (Fin s) (Fin (m k)) K),
    (∀ k, (H k).rank = m k ∧ TameK b (c₀*(s+2)) (n₀*s) (H k)) ∧
    ∀ P : Finset (Word Γ s), P.Nonempty → ∃ k, ∃ Y ⊆ P, Y.Nonempty ∧
      (P.card : ℝ) ≤ (2:ℝ)^a * Y.card ∧ diffs Γ Y ≤ LinearMap.range (H k).mulVecLin ∧
      m k ≤ Module.finrank K (diffs Γ Y) + e

/-- What a pair of names has to do for one pivot, in terms of dimensions. -/
def ServesD {m₁ m₂ : ℕ} (H₁ : Matrix (Fin s) (Fin m₁) K) (H₂ : Matrix (Fin s) (Fin m₂) K) (e : ℕ)
    (w : ℝ) (U : Tab Γ s) : Prop :=
  ∃ Y₁ Y₂ : Finset (Word Γ s), diffs Γ Y₁ ≤ LinearMap.range H₁.mulVecLin ∧
    diffs Γ Y₂ ≤ LinearMap.range H₂.mulVecLin ∧
    m₁ ≤ Module.finrank K (diffs Γ Y₁) + e ∧ m₂ ≤ Module.finrank K (diffs Γ Y₂) + e ∧
    w ≤ Module.finrank K (diffs Γ Y₁) ∧ w ≤ Module.finrank K (diffs Γ Y₂) ∧
    ∀ u ∈ diffs Γ Y₁, ∀ v ∈ diffs Γ Y₂, u ⬝ᵥ (entries Γ U)⁻¹.mulVec v = 0

theorem range_dim {m : ℕ} {H : Matrix (Fin s) (Fin m) K} (h : H.rank = m) :
    Module.finrank K (LinearMap.range H.mulVecLin) = m := by rw [Matrix.finrank_range_mulVecLin, h]

/-- The first columns of a basis. -/
theorem first_columns {m d : ℕ} (H : Matrix (Fin s) (Fin m) K) (hr : H.rank = m) (hd : d ≤ m) :
    (H.submatrix id (Fin.castLE hd)).rank = d ∧ ∃ G, H.submatrix id (Fin.castLE hd) = H * G := by
  have li : LinearIndependent K H.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.range_mulVecLin, range_dim hr,
      Fintype.card_fin]
  refine ⟨?_, Matrix.of fun i j => if i = Fin.castLE hd j then 1 else 0, ?_⟩
  · have h2 : LinearIndependent K (H.submatrix id (Fin.castLE hd)).col :=
      li.comp _ (Fin.castLE_injective hd)
    have := finrank_span_eq_card h2
    rw [← Matrix.range_mulVecLin, Matrix.finrank_range_mulVecLin, Fintype.card_fin] at this
    exact this
  · ext i j; simp [Matrix.mul_apply]

theorem served_mass {κ : ℝ} (κ0 : 0 ≤ κ) {σ : Fin s → Fin s → Γ.Sym → ℝ}
    (hσ : IsSym Γ ((2:ℝ)^κ) σ) {Q : ℝ} (hQ : NamedMass b Γ n₀ c₀ s κ σ Q) {m₁ m₂ : ℕ} (H₁ : Matrix (Fin s) (Fin m₁) K)
    (H₂ : Matrix (Fin s) (Fin m₂) K) (h₁ : H₁.rank = m₁ ∧ TameK b (c₀*(s+2)) (n₀*s) H₁)
    (h₂ : H₂.rank = m₂ ∧ TameK b (c₀*(s+2)) (n₀*s) H₂)
    (e : ℕ) (w : ℝ) (hw : w ≤ s/2) :
    ∑ U ∈ (pivots Γ s).filter (ServesD H₁ H₂ e w), bwt σ U ≤
      (2:ℝ)^(κ*((s:ℝ)^2/2 - (w-1)*s/4 + e*s) + Q) := by
  rcases ((pivots Γ s).filter (ServesD H₁ H₂ e w)).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
  · rw [h0, sum_empty]; positivity
  obtain ⟨-, Y₁, Y₂, a1, a2, -, -, a5, a6, -⟩ := mem_filter.1 h0
  have D₁ : w ≤ m₁ := a5.trans (by have := Submodule.finrank_mono a1; rw [range_dim h₁.1] at this; exact_mod_cast this)
  have D₂ : w ≤ m₂ := a6.trans (by have := Submodule.finrank_mono a2; rw [range_dim h₂.1] at this; exact_mod_cast this)
  set d := min (min m₁ m₂) (s/2) with hd
  have dw : w - 1 ≤ d := by
    have h3 : (s:ℝ)/2 ≤ ((s/2 : ℕ) : ℝ) + 1 := by
      have : s ≤ 2*(s/2) + 1 := by omega
      have : (s:ℝ) ≤ 2*((s/2 : ℕ):ℝ) + 1 := by exact_mod_cast this
      linarith
    rw [hd, Nat.cast_min, Nat.cast_min]
    exact le_min (le_min (by linarith) (by linarith)) (by linarith)
  have d₁ : d ≤ m₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d₂ : d ≤ m₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨l1, G₁, g1⟩ := first_columns H₁ h₁.1 d₁
  obtain ⟨l3, G₂, g2⟩ := first_columns H₂ h₂.1 d₂
  set Λ₁ := H₁.submatrix id (Fin.castLE d₁)
  set Λ₂ := H₂.submatrix id (Fin.castLE d₂)
  have main := hQ d (2*e) (by have : d ≤ s/2 := min_le_right _ _
                              omega) Λ₁ Λ₂ l1 l3 (h₁.2.submatrix _ _) (h₂.2.submatrix _ _)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hσ.bwt_nonneg U)
    (main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  · obtain ⟨hUp, Z₁, Z₂, z1, z2, z3, z4, -, -, z7⟩ := mem_filter.1 hU
    obtain ⟨-, hgood, hunit⟩ := mem_filter.1 hUp
    refine mem_filter.2 ⟨mem_univ _, hgood, (Matrix.isUnit_iff_isUnit_det _).1 hunit, ?_⟩
    obtain ⟨P₁, p1, p2⟩ := basis_matrix (diffs Γ Z₁) _ rfl
    obtain ⟨P₂, p3, p4⟩ := basis_matrix (diffs Γ Z₂) _ rfl
    have o : P₁ᵀ * (entries Γ U)⁻¹ * P₂ = 0 := by
      ext i j
      have i1 : (fun k => P₁ k i) ∈ diffs Γ Z₁ := by
        rw [← p2]; exact ⟨Pi.single i 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
      have i2 : (fun k => P₂ k j) ∈ diffs Γ Z₂ := by
        rw [← p4]; exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
      rw [Matrix.mul_assoc]
      exact z7 _ i1 _ i2
    have cr := cross_rank (entries Γ U)⁻¹ H₁ H₂ P₁ P₂ (factor_through H₁ P₁ (by rw [p2]; exact z1))
      (factor_through H₂ P₂ (by rw [p4]; exact z2)) o
    rw [p1, p3] at cr
    have e1 : Λ₁ᵀ * (entries Γ U)⁻¹ * Λ₂ = G₁ᵀ * (H₁ᵀ * (entries Γ U)⁻¹ * H₂) * G₂ := by
      rw [g1, g2, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    change (Λ₁ᵀ * (entries Γ U)⁻¹ * Λ₂).rank ≤ _
    rw [e1]
    refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans ?_
    omega
  · have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    push_cast
    have : (s:ℝ)^2/2 - d*s/4 + 2*e*s/2 ≤ (s:ℝ)^2/2 - (w-1)*s/4 + e*s := by nlinarith
    have := mul_le_mul_of_nonneg_left this κ0
    linarith

/-- A pivot with a heavy set of `t` bits, for one of the label grids in `Fam`. -/
def Big (Γ : Pool K) (η : ℝ) (Fam : (Fin s → Fin s → Γ.Sym → ℝ) → Prop) (t : ℝ) (U : Tab Γ s) : Prop :=
  ∃ u, Fam u ∧ ∃ X c, (2:ℝ)^t ≤ mass (labW u) (hvy η U u X c)

theorem level_mass {β B κ a Q : ℝ} {M e : ℕ} (r₀ : Reg b Γ β B n₀ c₀ q s) (κ0 : 0 < κ)
    {σ : Fin s → Fin s → Γ.Sym → ℝ} (hσ : IsSym Γ ((2:ℝ)^κ) σ) (hQ : NamedMass b Γ n₀ c₀ s κ σ Q)
    (hC : CatalogueK b Γ n₀ c₀ s M e a) (a0 : 0 ≤ a) (Fam : (Fin s → Fin s → Γ.Sym → ℝ) → Prop)
    (hF : ∀ u, Fam u → ∀ c, IsGrid ((2:ℝ)^κ) (u c)) (t : ℝ) (t0 : 0 < t) :
    ∑ U ∈ (pivots Γ s).filter (Big Γ (dens β s) Fam t), bwt σ U ≤
      (M:ℝ)^2 * (2:ℝ)^(κ*((s:ℝ)^2/2 + e*s) - (t - lossC (B+2*q) s - 1 - a - κ)*s/4 + Q) := by
  rcases ((pivots Γ s).filter (Big Γ (dens β s) Fam t)).eq_empty_or_nonempty with he | ⟨U₀, hU₀⟩
  · rw [he, sum_empty]; positivity
  obtain ⟨hp₀, u₀, hu₀, X₀, c₀, h₀⟩ := mem_filter.1 hU₀
  have half := heavy_half_mass r₀ κ0.le U₀ hp₀ u₀ (hF u₀ hu₀) X₀ c₀ t t0 h₀
  obtain ⟨m, H, hH, cat⟩ := hC
  set w := (t - lossC (B+2*q) s - 1 - a)/κ with hw
  have ew : κ*w = t - lossC (B+2*q) s - 1 - a := by rw [hw]; field_simp
  have wle : w ≤ s/2 := by
    rw [hw, div_le_iff₀ κ0]; linarith
  have cover : ∀ U ∈ (pivots Γ s).filter (Big Γ (dens β s) Fam t), ∃ k : Fin M × Fin M,
      U ∈ (pivots Γ s).filter (ServesD (H k.1) (H k.2) e w) := by
    intro U hU
    obtain ⟨hUp, u, hu, X, c, hX⟩ := mem_filter.1 hU
    obtain ⟨c', X', Y', n1, n2, l1, l2, ⟨t1, t1p, t1h⟩, ⟨t2, t2p, t2h⟩, orth⟩ :=
      heavy_rect_mass r₀ U hUp u (hF u hu) X c ((Real.one_lt_rpow one_lt_two t0).trans_le hX)
    obtain ⟨k₁, Z₁, z1, -, z3, z4, z5⟩ := cat X' n1
    obtain ⟨k₂, Z₂, u1, -, u3, u4, u5⟩ := cat Y' n2
    have big : ∀ (c : Fin s) (S Z : Finset (Word Γ s)) (v : ℝ), 0 < v →
        (∀ x ∈ S, v ≤ wgt (u c) x ∧ wgt (u c) x ≤ 2*v) → Z ⊆ S → (S.card:ℝ) ≤ (2:ℝ)^a * Z.card →
        (2:ℝ)^t ≤ (2:ℝ)^lossC (B+2*q) s * mass (wgt (u c)) S → w ≤ Module.finrank K (diffs Γ Z) := by
      intro c S Z v v0 hv hZ hcard hm
      have b1 : mass (wgt (u c)) S ≤ 2*v*S.card := by
        calc mass (wgt (u c)) S ≤ ∑ _x ∈ S, 2*v := sum_le_sum fun x hx => (hv x hx).2
          _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
      have b2 : v*Z.card ≤ mass (wgt (u c)) Z := by
        calc v*Z.card = ∑ _x ∈ Z, v := by rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := sum_le_sum fun x hx => (hv x (hZ hx)).1
      have b3 := b2.trans (cube_mass κ0.le (hF u hu c) Z)
      have b4 : (2:ℝ)^t ≤ (2:ℝ)^(lossC (B+2*q) s + 1 + a + κ*Module.finrank K (diffs Γ Z)) := by
        calc (2:ℝ)^t ≤ (2:ℝ)^lossC (B+2*q) s * (2*v*((2:ℝ)^a * Z.card)) := hm.trans
              (mul_le_mul_of_nonneg_left (b1.trans (by gcongr)) (by positivity))
          _ = (2:ℝ)^lossC (B+2*q) s * 2 * (2:ℝ)^a * (v*Z.card) := by ring
          _ ≤ (2:ℝ)^lossC (B+2*q) s * 2 * (2:ℝ)^a * (2:ℝ)^(κ*Module.finrank K (diffs Γ Z)) := by gcongr
          _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
      have b5 := (Real.rpow_le_rpow_left_iff one_lt_two).1 b4
      rw [hw, div_le_iff₀ κ0]; linarith
    exact ⟨(k₁, k₂), mem_filter.2 ⟨hUp, Z₁, Z₂, z4, u4, z5, u5,
      big c X' Z₁ t1 t1p t1h z1 z3 (hX.trans l1), big c' Y' Z₂ t2 t2p t2h u1 u3 (hX.trans l2),
      diffs_orth _ _ _ fun x hx x' hx' y hy y' hy' =>
        orth x (z1 hx) x' (z1 hx') y (u1 hy) y' (u1 hy')⟩⟩
  have w0 : ∀ (k : Fin M × Fin M) U, 0 ≤ if U ∈ (pivots Γ s).filter (ServesD (H k.1) (H k.2) e w) then bwt σ U else 0 :=
    fun k U => by
      split
      · exact hσ.bwt_nonneg U
      · exact le_rfl
  calc _ ≤ ∑ U ∈ (pivots Γ s).filter (Big Γ (dens β s) Fam t), ∑ k : Fin M × Fin M,
        if U ∈ (pivots Γ s).filter (ServesD (H k.1) (H k.2) e w) then bwt σ U else 0 := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨k, hk⟩ := cover U hU
        refine le_trans ?_ (single_le_sum (fun k _ => w0 k U) (mem_univ k))
        rw [ite_eq_left hk]
    _ ≤ ∑ k : Fin M × Fin M, ∑ U ∈ (pivots Γ s).filter (ServesD (H k.1) (H k.2) e w), bwt σ U := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun U hU => (mem_filter.1 hU).2) fun U _ _ => hσ.bwt_nonneg U
    _ ≤ ∑ _k : Fin M × Fin M, (2:ℝ)^(κ*((s:ℝ)^2/2 - (w-1)*s/4 + e*s) + Q) :=
        sum_le_sum fun k _ => served_mass κ0.le hσ hQ _ _ (hH _) (hH _) e w wle
    _ = _ := by
        have e1 : κ*((s:ℝ)^2/2 - (w-1)*s/4 + e*s) + Q =
            κ*((s:ℝ)^2/2 + e*s) - (t - lossC (B+2*q) s - 1 - a - κ)*s/4 + Q := by
          rw [← ew]; ring
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, e1]; push_cast; ring


end FiniteMath.SymmGrid
