module

public import Review.SymmNameImplicationsProof.Perp
public import Review.SymmNameFlatsProof.Main

@[expose] public section

/-! # Seams of chain complexes -/

noncomputable section
namespace FiniteMath.SymmName
open Module

variable {t : ℕ}

/-- An integer matrix over the rationals. -/
def rat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := M.map Int.cast

/-- An integer vector over the rationals. -/
def ratVec (v : Fin t → ℤ) : Fin t → ℚ := fun i => v i

/-- The seam of `x`: the cube points that differ from `x` by a rational boundary, that is
`{0,1}^t ∩ (x + B₁)` with `B₁ = im ∂₂ ⊗ ℚ`. -/
def seam {a : ℕ} (D₂ : Matrix (Fin t) (Fin a) ℤ) (x : Fin t → ℚ) : Set (Fin t → ℚ) :=
  {x' | (∀ i, x' i = 0 ∨ x' i = 1) ∧ ∃ y, x' - x = (rat D₂).mulVec y}

/-- Integral cocycles `ζ₁, …, ζ_h` of the complex `C₂ → C₁ → C₀` that represent a basis of its first
rational cohomology: every rational cocycle is a unique combination of them modulo coboundaries. -/
def CohomologyBasis {a c h : ℕ} (D₂ : Matrix (Fin t) (Fin a) ℤ) (D₁ : Matrix (Fin c) (Fin t) ℤ)
    (ζ : Fin h → Fin t → ℤ) : Prop :=
  (∀ j, Matrix.vecMul (ratVec (ζ j)) (rat D₂) = 0) ∧
    ∀ z : Fin t → ℚ, Matrix.vecMul z (rat D₂) = 0 →
      ∃! q : Fin h → ℚ, ∃ y : Fin c → ℚ,
        z = ∑ j, q j • ratVec (ζ j) + Matrix.vecMul y (rat D₁)

/-- The winding vector `κ(x) = (ζ_j · x)_j`. -/
def winding {h : ℕ} (ζ : Fin h → Fin t → ℤ) (x : Fin t → ℚ) : Fin h → ℚ :=
  fun j => ratVec (ζ j) ⬝ᵥ x

variable {a c h : ℕ} {D₂ : Matrix (Fin t) (Fin a) ℤ} {D₁ : Matrix (Fin c) (Fin t) ℤ}

theorem boundary_cycle (hD : D₁ * D₂ = 0) (y : Fin a → ℚ) :
    (rat D₁).mulVec ((rat D₂).mulVec y) = 0 := by
  have : rat D₁ * rat D₂ = 0 := by
    unfold rat
    have e := Matrix.map_mul (L := D₁) (M := D₂) (f := Int.castRingHom ℚ)
    rw [hD] at e
    change D₁.map (Int.castRingHom ℚ) * D₂.map (Int.castRingHom ℚ) = 0
    rw [← e]; ext i j; simp
  rw [Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]

theorem cocycle_boundary {z : Fin t → ℚ} (hz : Matrix.vecMul z (rat D₂) = 0) (y : Fin a → ℚ) :
    z ⬝ᵥ (rat D₂).mulVec y = 0 := by
  rw [Matrix.dotProduct_mulVec, hz, zero_dotProduct]

theorem winding_iff {ζ : Fin h → Fin t → ℤ} (hζ : CohomologyBasis D₂ D₁ ζ) (x x' : Fin t → ℚ)
    (hx : (rat D₁).mulVec x = (rat D₁).mulVec x') :
    winding ζ x = winding ζ x' ↔ ∃ y, x - x' = (rat D₂).mulVec y := by
  constructor
  · intro hw
    obtain ⟨y, hy⟩ := mem_range_of_perp (rat D₂) (x - x') (by
      intro z hz
      obtain ⟨q, ⟨y, hy⟩, -⟩ := hζ.2 z hz
      rw [hy, add_dotProduct, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, hx, sub_self,
        dotProduct_zero, add_zero, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := congrFun hw j
      simp only [winding] at this
      rw [smul_dotProduct, dotProduct_sub, this, sub_self, smul_zero])
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, hy⟩
    funext j
    have := cocycle_boundary (hζ.1 j) y
    rw [← hy, dotProduct_sub, sub_eq_zero] at this
    exact this

theorem seam_eq {ζ : Fin h → Fin t → ℤ} (hD : D₁ * D₂ = 0) (hζ : CohomologyBasis D₂ D₁ ζ)
    (b : Fin c → ℚ) (x : Fin t → ℚ) (hx : (rat D₁).mulVec x = b) :
    {x' : Fin t → ℚ | (∀ i, x' i = 0 ∨ x' i = 1) ∧ (rat D₁).mulVec x' = b ∧
      winding ζ x' = winding ζ x} = seam D₂ x := by
  ext x'
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (winding_iff hζ x' x (h2.trans hx.symm)).1 h3⟩
  · rintro ⟨h1, y, hy⟩
    have h2 : (rat D₁).mulVec x' = (rat D₁).mulVec x := by
      have := boundary_cycle hD y
      rwa [← hy, Matrix.mulVec_sub, sub_eq_zero] at this
    exact ⟨h1, h2.trans hx, (winding_iff hζ x' x h2).2 ⟨y, hy⟩⟩

theorem union_seams (hD : D₁ * D₂ = 0) (b : Fin c → ℚ) (V : Set (Fin t → ℤ))
    (hV : ∀ v ∈ V, Matrix.vecMul (ratVec v) (rat D₂) = 0) (p : (Fin t → ℤ) → ℚ)
    (W₀ : AffineSubspace ℚ (Fin t → ℚ))
    (hW₀ : ∀ x, x ∈ W₀ ↔ (rat D₁).mulVec x = b ∧ ∀ v ∈ V, ratVec v ⬝ᵥ x = p v) :
    ∀ x ∈ cubeSet W₀, seam D₂ x ⊆ cubeSet W₀ := by
  rintro x ⟨hx, _⟩ x' ⟨h1, y, hy⟩
  obtain ⟨hx1, hx2⟩ := (hW₀ x).1 hx
  refine ⟨(hW₀ x').2 ⟨?_, fun v hv => ?_⟩, h1⟩
  · have := boundary_cycle hD y
    rw [← hy, Matrix.mulVec_sub, sub_eq_zero] at this
    rw [this, hx1]
  · have := cocycle_boundary (hV v hv) y
    rw [← hy, dotProduct_sub, sub_eq_zero] at this
    rw [this, hx2 v hv]

theorem seam_name (hD : D₁ * D₂ = 0) (b : Fin c → ℚ) :
    ∃ 𝒮 : Finset (Submodule ℚ (Fin t → ℚ)), 𝒮.card ≤ 2 ^ t ∧
      ∀ (V : Set (Fin t → ℤ)) (_ : ∀ v ∈ V, Matrix.vecMul (ratVec v) (rat D₂) = 0)
        (p : (Fin t → ℤ) → ℚ) (W₀ : AffineSubspace ℚ (Fin t → ℚ))
        (_ : ∀ x, x ∈ W₀ ↔ (rat D₁).mulVec x = b ∧ ∀ v ∈ V, ratVec v ⬝ᵥ x = p v),
        let W := affineSpan ℚ (cubeSet W₀)
        ∀ x ∈ cubeSet W, (∀ x' ∈ cubeSet W, (seam D₂ x').ncard ≤ (seam D₂ x).ncard) →
          (affineSpan ℚ (seam D₂ x)).direction ∈ 𝒮 ∧
          excess (affineSpan ℚ (seam D₂ x)).direction W = 0 ∧
          cost (affineSpan ℚ (seam D₂ x)).direction W ≤
            deficiency W + Real.logb 2 ((seam D₂) '' cubeSet W).ncard := by
  classical
  have hfin := isCube_finite (K := ℚ) (t := t)
  refine ⟨hfin.toFinset.image fun x => (affineSpan ℚ (seam D₂ x)).direction, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    have := card_le_pow (⊤ : Submodule ℚ (Fin t → ℚ)) {x : Fin t → ℚ | ∀ i, x i = 0 ∨ x i = 1}
      (fun _ h => h) (fun _ _ _ _ => trivial)
    simpa using this
  · intro V hV p W₀ hW₀ W x hx hmax
    refine ⟨Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hx.2), ?_⟩
    have hn0 : (cubeSet W₀).Nonempty := by
      rw [← affineSpan_nonempty ℚ]; exact ⟨x, hx.1⟩
    obtain ⟨hcl, hsub⟩ := closed_span (cubeSet W₀) hn0 fun _ h => h.2
    have hWW : W ≤ W₀ := affineSpan_le_of_subset_coe fun _ h => h.1
    have hcube : cubeSet W = cubeSet W₀ :=
      Set.Subset.antisymm (fun _ h => ⟨hWW h.1, h.2⟩) hsub
    have hun := union_seams hD b V hV p W₀ hW₀
    let B₁ : Submodule ℚ (Fin t → ℚ) := LinearMap.range (rat D₂).mulVecLin
    let ψ : (Fin t → ℚ) →ᵃ[ℚ] ((Fin t → ℚ) ⧸ B₁) := B₁.mkQ.toAffineMap
    have hfib : ∀ z ∈ cubeSet W, cubeSet W ∩ ψ ⁻¹' {ψ z} = seam D₂ z := by
      intro z hz
      ext z'
      have key : ψ z' = ψ z ↔ ∃ y, z' - z = (rat D₂).mulVec y := by
        change B₁.mkQ z' = B₁.mkQ z ↔ _
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1.2, key.1 h2⟩
      · intro h1
        exact ⟨hcube ▸ hun z (hcube ▸ hz) h1, key.2 h1.2⟩
    have hF := fibre W hcl ψ (ψ x) (by
      intro c'
      rcases Set.eq_empty_or_nonempty (cubeSet W ∩ ψ ⁻¹' {c'}) with h0 | ⟨z, hz, hzc⟩
      · rw [h0]; simp
      · have : ψ z = c' := hzc
        rw [← this, hfib z hz, hfib x hx]
        exact hmax z hz)
    simp only [hfib x hx] at hF
    refine ⟨hF.2.2.2.1, hF.2.2.2.2.trans (le_of_eq ?_)⟩
    have : (ψ '' cubeSet W).ncard = ((seam D₂) '' cubeSet W).ncard := by
      have hmaps : (seam D₂) '' cubeSet W = (fun q => cubeSet W ∩ ψ ⁻¹' {q}) '' (ψ '' cubeSet W) := by
        rw [Set.image_image]
        exact Set.image_congr fun z hz => (hfib z hz).symm
      rw [hmaps]
      symm
      refine Set.InjOn.ncard_image ?_
      rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
      have he' : cubeSet W ∩ ψ ⁻¹' {ψ z} = cubeSet W ∩ ψ ⁻¹' {ψ z'} := he
      have : z ∈ cubeSet W ∩ ψ ⁻¹' {ψ z'} := by rw [← he']; exact ⟨hz, rfl⟩
      exact this.2
    rw [this]

end FiniteMath.SymmName
