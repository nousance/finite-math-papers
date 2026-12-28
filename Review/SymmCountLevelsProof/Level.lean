module

public import Review.SymmCountLevelsProof.Heavy

@[expose] public section

/-! # Counting the pivots of one level by pairs of names -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

variable {s : ℕ}

theorem basis_matrix (K : Submodule ℚ (Fin s → ℚ)) (d : ℕ) (hd : Module.finrank ℚ K = d) :
    ∃ Λ : Matrix (Fin s) (Fin d) ℚ, Λ.rank = d ∧ LinearMap.range Λ.mulVecLin = K := by
  let b := Module.finBasisOfFinrankEq ℚ K hd
  let Λ : Matrix (Fin s) (Fin d) ℚ := Matrix.of fun i j => (b j).1 i
  have h : LinearMap.range Λ.mulVecLin = K := by
    rw [Matrix.range_mulVecLin]
    have e : Set.range Λ.col = K.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [e, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨Λ, by rw [← Matrix.finrank_range_mulVecLin, h, hd], h⟩

theorem factor_through {a b : ℕ} (Λ : Matrix (Fin s) (Fin a) ℚ) (P : Matrix (Fin s) (Fin b) ℚ)
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range Λ.mulVecLin) : ∃ G, P = Λ * G := by
  have : ∀ j, ∃ x, Λ.mulVec x = fun i => P i j := by
    intro j
    have h1 : (fun i => P i j) ∈ LinearMap.range P.mulVecLin :=
      ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    exact h h1
  choose x hx using this
  exact ⟨Matrix.of fun i j => x j i, by ext i j; exact (congrFun (hx j) i).symm⟩

/-- The span of the differences of a set of words. -/
def diffs (Y : Finset (Cube s)) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ {v | ∃ y ∈ Y, ∃ y' ∈ Y, v = value y - value y'}

theorem card_le_diffs (Y : Finset (Cube s)) : Y.card ≤ 2 ^ Module.finrank ℚ (diffs Y) := by
  refine binary_le (diffs Y) Y value ?_ (fun a _ i => value_mem a i)
    (fun a ha b hb => Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
  intro a _ b _ h
  funext i
  have := congrFun h i
  simp only [value] at this
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem diffs_orth (V : Matrix (Fin s) (Fin s) ℚ) (Y₁ Y₂ : Finset (Cube s))
    (h : ∀ x ∈ Y₁, ∀ x' ∈ Y₁, ∀ y ∈ Y₂, ∀ y' ∈ Y₂,
      (value x - value x') ⬝ᵥ V.mulVec (value y - value y') = 0) :
    ∀ u ∈ diffs Y₁, ∀ v ∈ diffs Y₂, u ⬝ᵥ V.mulVec v = 0 := by
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨y, hy, y', hy', rfl⟩ := hv; exact h x hx x' hx' y hy y' hy'
    | zero => rw [Matrix.mulVec_zero, dotProduct_zero]
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul t a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  | zero => rw [zero_dotProduct]
  | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
  | smul t a _ ha => rw [smul_dotProduct, ha, smul_zero]

/-- The kernel named by an integer matrix. -/
def nameSpace {m : ℕ} (H : Matrix (Fin m) (Fin s) ℤ) : Submodule ℚ (Fin s → ℚ) :=
  LinearMap.ker (H.map (Int.cast : ℤ → ℚ)).mulVecLin

/-- What a pair of names has to do for one pivot. -/
def Serves {m₁ m₂ : ℕ} (H₁ : Matrix (Fin m₁) (Fin s) ℤ) (H₂ : Matrix (Fin m₂) (Fin s) ℤ) (e : ℕ)
    (w : ℝ) (U : Board s) : Prop :=
  ∃ Y₁ Y₂ : Finset (Cube s), diffs Y₁ ≤ nameSpace H₁ ∧ diffs Y₂ ≤ nameSpace H₂ ∧
    Module.finrank ℚ (nameSpace H₁) ≤ Module.finrank ℚ (diffs Y₁) + e ∧
    Module.finrank ℚ (nameSpace H₂) ≤ Module.finrank ℚ (diffs Y₂) + e ∧
    (2:ℝ)^w ≤ Y₁.card ∧ (2:ℝ)^w ≤ Y₂.card ∧
    ∀ u ∈ diffs Y₁, ∀ v ∈ diffs Y₂, u ⬝ᵥ (rational U)⁻¹.mulVec v = 0

/-- The conclusion of the named-pivot count at one `s`. -/
def NamedAt (s : ℕ) (Q : ℝ) : Prop :=
  ∀ (d r : ℕ), 2*d ≤ s → ∀ (m₁ m₂ : ℕ) (H₁ : Matrix (Fin m₁) (Fin s) ℤ)
      (H₂ : Matrix (Fin m₂) (Fin s) ℤ), (∀ i j, |H₁ i j| ≤ s) → (∀ i j, |H₂ i j| ≤ s) →
      ∀ (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ), Λ₁.rank = d → Λ₂.rank = d →
      LinearMap.range Λ₁.mulVecLin = LinearMap.ker (H₁.map (Int.cast : ℤ → ℚ)).mulVecLin →
      LinearMap.range Λ₂.mulVecLin = LinearMap.ker (H₂.map (Int.cast : ℤ → ℚ)).mulVecLin →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ IsUnit (entries ℚ U).det ∧
          (Λ₁ᵀ * (entries ℚ U)⁻¹ * Λ₂).rank ≤ r).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + Q)

theorem served_card (hs : 1 ≤ s) {Q : ℝ} (hQ : NamedAt s Q) {m₁ m₂ : ℕ} (H₁ : Matrix (Fin m₁) (Fin s) ℤ)
    (H₂ : Matrix (Fin m₂) (Fin s) ℤ) (h₁ : ∀ i j, |H₁ i j| ≤ s) (h₂ : ∀ i j, |H₂ i j| ≤ s)
    (e : ℕ) (w : ℝ) (hw : w ≤ s/2) :
    (((pivots s).filter (Serves H₁ H₂ e w)).card : ℝ) ≤
      (2:ℝ)^((s:ℝ)^2/2 - (w-1)*s/4 + e*s + Q) := by
  rcases ((pivots s).filter (Serves H₁ H₂ e w)).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  have dims : ∀ {m : ℕ} (H : Matrix (Fin m) (Fin s) ℤ) (Y : Finset (Cube s)), diffs Y ≤ nameSpace H →
      (2:ℝ)^w ≤ Y.card → w ≤ Module.finrank ℚ (nameSpace H) := by
    intro m H Y h1 h2
    have h3 : (Y.card : ℝ) ≤ (2:ℝ)^(Module.finrank ℚ (nameSpace H) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (card_le_diffs Y).trans (Nat.pow_le_pow_right two_pos (Submodule.finrank_mono h1))
    exact (Real.rpow_le_rpow_left_iff one_lt_two).1 (h2.trans h3)
  obtain ⟨-, Y₁, Y₂, a1, a2, -, -, a5, a6, -⟩ := mem_filter.1 h0
  have D₁ := dims H₁ Y₁ a1 a5
  have D₂ := dims H₂ Y₂ a2 a6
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
  refine le_trans (Nat.cast_le.2 (card_le_card fun U hU => ?_))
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
    nlinarith

/-- The catalogue property of Theorem 10.1 at one `s`: `M` names, bit loss `a`, excess `e`. -/
def CatalogueAt (s M e : ℕ) (a : ℝ) : Prop :=
  ∃ (m : Fin M → ℕ) (H : ∀ k, Matrix (Fin (m k)) (Fin s) ℤ), (∀ k i j, |H k i j| ≤ s) ∧
    ∀ P : Finset (Cube s), P.Nonempty → ∃ k, ∃ Y ⊆ P, Y.Nonempty ∧
      (P.card : ℝ) ≤ (2:ℝ)^a * Y.card ∧ diffs Y ≤ nameSpace (H k) ∧
      Module.finrank ℚ (nameSpace (H k)) ≤ Module.finrank ℚ (diffs Y) + e

/-- The pivots with a heavy set of `h` bits. -/
theorem level_card (hs : 1 ≤ s) {β B Q a : ℝ} {M e : ℕ} (hR : RectangleAt β 869 B s) (L : ℕ)
    (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) (hQ : NamedAt s Q) (hC : CatalogueAt s M e a) (h : ℝ)
    (hw : h - B * (s:ℝ)^(1-β) - a ≤ s/2) :
    (((pivots s).filter fun U => ∃ X, (2:ℝ)^h ≤ (heavy U L X).card).card : ℝ) ≤
      (M:ℝ)^2 * (2:ℝ)^((s:ℝ)^2/2 - (h - B * (s:ℝ)^(1-β) - a - 1)*s/4 + e*s + Q) := by
  obtain ⟨m, H, hH, cat⟩ := hC
  set t := B * (s:ℝ)^(1-β) with ht
  set w := h - t - a with hwd
  have cover : ((pivots s).filter fun U => ∃ X, (2:ℝ)^h ≤ (heavy U L X).card) ⊆
      (univ : Finset (Fin M × Fin M)).biUnion fun k => (pivots s).filter (Serves (H k.1) (H k.2) e w) := by
    intro U hU
    obtain ⟨hUp, X, hX⟩ := mem_filter.1 hU
    have p0 : (0:ℝ) < (2:ℝ)^h := by positivity
    have hne : (heavy U L X).Nonempty := card_pos.1 (by exact_mod_cast p0.trans_le hX)
    obtain ⟨X', x1, Y', y1, n1, n2, l1, l2, orth⟩ := heavy_rect hs hR L hη U hUp X hne
    obtain ⟨k₁, Z₁, z1, -, z3, z4, z5⟩ := cat X' n1
    obtain ⟨k₂, Z₂, u1, -, u3, u4, u5⟩ := cat Y' n2
    have big : ∀ {S Z : ℕ}, (2:ℝ)^h ≤ (2:ℝ)^t * S → (S:ℝ) ≤ (2:ℝ)^a * Z → (2:ℝ)^w ≤ Z := by
      intro S Z h1 h2
      have h3 : (2:ℝ)^h ≤ (2:ℝ)^(t+a) * Z := by
        rw [Real.rpow_add two_pos, mul_assoc]
        exact h1.trans (by gcongr)
      have h4 : (2:ℝ)^h = (2:ℝ)^(t+a) * (2:ℝ)^w := by
        rw [← Real.rpow_add two_pos]; congr 1; rw [hwd]; ring
      rw [h4] at h3
      exact le_of_mul_le_mul_left h3 (by positivity)
    have hXle : ((heavy U L X).card : ℝ) ≤ X.card := by exact_mod_cast card_le_card (filter_subset _ _)
    refine mem_biUnion.2 ⟨(k₁, k₂), mem_univ _, mem_filter.2 ⟨hUp, Z₁, Z₂, z4, u4, z5, u5,
      big (hX.trans l1) z3, big (hX.trans (hXle.trans l2)) u3, ?_⟩⟩
    exact diffs_orth _ _ _ fun x hx x' hx' y hy y' hy' =>
      orth x (z1 hx) x' (z1 hx') y (u1 hy) y' (u1 hy')
  calc _ ≤ ((∑ k : Fin M × Fin M, ((pivots s).filter (Serves (H k.1) (H k.2) e w)).card : ℕ) : ℝ) :=
        Nat.cast_le.2 ((card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ _k : Fin M × Fin M, (2:ℝ)^((s:ℝ)^2/2 - (w-1)*s/4 + e*s + Q) := by
        push_cast
        exact sum_le_sum fun k _ => served_card hs hQ _ _ (hH _) (hH _) e w hw
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end FiniteMath.SymmCount
