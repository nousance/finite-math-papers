module

public import Review.SymmSharpProof.Pivot
public import Review.SymmCatalogueProof.Names
public import Review.SymmWeightProof.Exact

@[expose] public section

/-! # Paying for the names at a fixed level

The only catalogue inputs are about single subsets of the cube. They do
not refer to pivots, compatibility, or lists. Each excess and each list
size is charged to the same budget after choosing the smaller dimension.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmNaming
open scoped Classical

variable {s d j : ℕ} {β B κ : ℝ}

/-- The affine dimension of a set of words. -/
abbrev dim (X : Finset (Cube s)) : ℕ := Module.finrank ℚ (diffs X)

/-- The intrinsic spread assumption in the two catalogue lemmas. -/
def Spread (p : ℕ) (X : Finset (Cube s)) : Prop :=
  X.Nonempty ∧ ∀ y ∈ X.image intPt, LatSpread p (scaleT s ^ 3) (X.image intPt) y

abbrev Space (s : ℕ) := Submodule ℚ (Fin s → ℚ)

/-- A choice of basis with the height control used in the rational rectangle. -/
def Controlled (V : Space s) : Prop :=
  ∃ Λ : Matrix (Fin s) (Fin (Module.finrank ℚ V)) ℚ,
    LinearMap.range Λ.mulVecLin = V ∧ Tame (s+2) (2*s) Λ

theorem controlled_of_name {V : Space s} (hV : IsName V) : Controlled V := by
  obtain ⟨m, H, hH, rfl⟩ := hV
  let M := H.map (Int.cast : ℤ → ℚ)
  have rk : M.rank + Module.finrank ℚ (nameSpace H) = s := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at h
    exact h
  obtain ⟨Λ, hΛ, hz, ht⟩ := tame_basis (B := s+2) (by omega) M
    (fun i j => ⟨H i j, rfl, (hH i j).trans (by push_cast; omega)⟩) rk
  refine ⟨Λ, Submodule.eq_of_le_of_finrank_le ?_ ?_, ht⟩
  · rintro _ ⟨x, rfl⟩
    change M.mulVec (Λ.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]
  · rw [Matrix.finrank_range_mulVecLin, hΛ]

def Approx (V : Space s) (e : ℝ) (X : Finset (Cube s)) : Prop :=
  diffs X ≤ V ∧ (Module.finrank ℚ V : ℝ) ≤ dim X + e

def Orth (U : Board s) (X Y : Finset (Cube s)) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y,
    (value x - value x') ⬝ᵥ (rational U)⁻¹.mulVec (value y - value y') = 0

def Serves (V W : Space s) (e : ℝ) (U : Board s) : Prop :=
  ∃ X Y : Finset (Cube s), Approx V e X ∧ Approx W e Y ∧ Orth U X Y

/-- The two excesses bound the rank of the cross pairing. -/
theorem approx_rank {V W : Space s} {e : ℝ} {U : Board s} (h : Serves V W e U)
    {a b : ℕ} (Λ₁ : Matrix (Fin s) (Fin a) ℚ) (Λ₂ : Matrix (Fin s) (Fin b) ℚ)
    (r₁ : a = Module.finrank ℚ V) (r₂ : b = Module.finrank ℚ W)
    (l₁ : LinearMap.range Λ₁.mulVecLin = V) (l₂ : LinearMap.range Λ₂.mulVecLin = W) :
    (Λ₁ᵀ * (rational U)⁻¹ * Λ₂).rank ≤ ⌊2*e⌋₊ := by
  obtain ⟨X, Y, ⟨x₁,x₂⟩, ⟨y₁,y₂⟩, orth⟩ := h
  obtain ⟨P₁, p1, p2⟩ := basis_matrix (diffs X) _ rfl
  obtain ⟨P₂, p3, p4⟩ := basis_matrix (diffs Y) _ rfl
  have o : P₁ᵀ * (rational U)⁻¹ * P₂ = 0 := by
    ext i j
    have i1 : (fun k => P₁ k i) ∈ diffs X := by
      rw [← p2]; exact ⟨Pi.single i 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    have i2 : (fun k => P₂ k j) ∈ diffs Y := by
      rw [← p4]; exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    rw [Matrix.mul_assoc]
    exact diffs_orth _ _ _ orth _ i1 _ i2
  have cr := cross_rank (rational U)⁻¹ Λ₁ Λ₂ P₁ P₂ (factor_through Λ₁ P₁ (by rw [p2, l₁]; exact x₁))
    (factor_through Λ₂ P₂ (by rw [p4, l₂]; exact y₁)) o
  rw [p1, p3] at cr
  rw [← r₁] at x₂
  rw [← r₂] at y₂
  have cr' := Nat.cast_le (α := ℝ) |>.mpr cr
  push_cast at cr'
  apply Nat.le_floor
  unfold dim at *
  linarith

/-- Cost of the two names before summing over either catalogue. -/
theorem serves_mass (h : Regime β B s) (κ0 : 0 ≤ κ) {σ : Sym2 (Fin s) → Bool → ℝ}
    (hσ : IsSym ((2:ℝ)^κ) σ) {V W : Space s} (v : Controlled V) (w : Controlled W)
    (dv : d ≤ Module.finrank ℚ V) (dw : d ≤ Module.finrank ℚ W) (hd : 2*d ≤ s)
    {e : ℝ} (e0 : 0 ≤ e) :
    (∑ U ∈ (pivots s).filter (Serves V W e), bwt σ U) ≤
      (2:ℝ)^(κ*((s:ℝ)^2/2 - d*s/4 - s*margin s d/50 + e*s) +
        (costC β B κ + 2*κ + 5)*((s:ℝ)^2/scaleT s)) := by
  obtain ⟨Λ₁,l₁,t₁⟩ := v
  obtain ⟨Λ₂,l₂,t₂⟩ := w
  have r₁ : Λ₁.rank = Module.finrank ℚ V := by rw [← Matrix.finrank_range_mulVecLin, l₁]
  have r₂ : Λ₂.rank = Module.finrank ℚ W := by rw [← Matrix.finrank_range_mulVecLin, l₂]
  have main := strict_bordered h κ0 hσ _ _ (rank_trim Λ₁ r₁ dv) (rank_trim Λ₂ r₂ dw)
    (t₁.submatrix _ _) (t₂.submatrix _ _) hd ⌊2*e⌋₊
  refine le_trans ?_ (main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  · refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hσ.bwt_nonneg U
    obtain ⟨hp, hsrv⟩ := mem_filter.1 hU
    obtain ⟨-, sym, unit⟩ := mem_filter.1 hp
    refine mem_filter.2 ⟨mem_univ _, sym.1, (bordered_rank _ ((Matrix.isUnit_iff_isUnit_det _).1 unit)
      _ _).trans (Nat.add_le_add_left ?_ _)⟩
    exact (Matrix.rank_submatrix_le (Λ₁ᵀ * (rational U)⁻¹ * Λ₂) (Fin.castLE dv) (Fin.castLE dw)).trans
      (approx_rank hsrv Λ₁ Λ₂ rfl rfl l₁ l₂)
  · have bound : (⌊2*e⌋₊:ℝ) * s / 2 ≤ e*s := by
      nlinarith only [mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ 2*e by positivity))
        (Nat.cast_nonneg (α := ℝ) s)]
    gcongr

/-- A catalogue for a single set of cube words. The weight `u` is fixed
independently of the sets that it must cover. For the first catalogue the
parameter bounds dimension. For the second it bounds deficiency in base
`2^κ`. Polynomially many possible dimensions can be included in the list. -/
def EndCatalogue (p : ℕ) (κ C : ℝ) (u : Fin s → Bool → ℝ) (high : Bool) : Prop :=
  ∀ m ≤ s, ∃ L : Finset (Space s), (∀ V ∈ L, Controlled V) ∧
    (L.card : ℝ) ≤ (2:ℝ)^(κ*(m*s/600) + C*((s:ℝ)^2/scaleT s)) ∧
    ∀ X : Finset (Cube s), Spread p X →
      (if high then (2:ℝ)^(κ*((dim X:ℝ) - m)) ≤ mass (wgt u) X else dim X ≤ m) →
      ∃ V ∈ L, Approx V ((m:ℝ)/600 + s/scaleT s) X

/-- A witness at level at least j with smaller dimension d. -/
structure Side (p : ℕ) (κ : ℝ) (u : Fin s → Bool → ℝ) (d j : ℕ) (X : Finset (Cube s)) : Prop where
  spread : Spread p X
  mass_le : (2:ℝ)^(κ*j) ≤ mass (wgt u) X
  lo : d ≤ dim X
  hi : dim X ≤ 2*d
  avail : dim X + j ≤ s

def Witness (p : ℕ) (κ : ℝ) (u : Fin s → Bool → ℝ) (d j : ℕ) (U : Board s) : Prop :=
  ∃ X Y, Side p κ u d j X ∧ Side p κ u d j Y ∧ Orth U X Y

/-- A positive level is certified by a pair of comparable dimensions.
Level zero is included for every pivot. -/
def AtLeast (p : ℕ) (κ : ℝ) (u : Fin s → Bool → ℝ) (j : ℕ) (U : Board s) : Prop :=
  j = 0 ∨ ∃ d, j ≤ d ∧ 2*d ≤ s ∧ Witness p κ u d j U

def level (p : ℕ) (κ : ℝ) (u : Fin s → Bool → ℝ) (U : Board s) : ℕ :=
  Nat.findGreatest (fun j => AtLeast p κ u j U) s

variable {p : ℕ} {u : Fin s → Bool → ℝ} {C : ℝ}

theorem level_attained (U : Board s) : AtLeast p κ u (level p κ u U) U :=
  Nat.findGreatest_spec (P := fun j => AtLeast p κ u j U) (Nat.zero_le s) (Or.inl rfl)

theorem level_half (U : Board s) : 2*level p κ u U ≤ s := by
  rcases level_attained (p := p) (κ := κ) (u := u) U with h | ⟨d,hd,hd',-⟩ <;> omega

/-- One budget for the two sides. -/
def budget (s d j : ℝ) := min d (s/2-j)

theorem choose_catalogue (κ0 : 0 ≤ κ) (low : EndCatalogue p κ C u false)
    (high : EndCatalogue p κ C u true) (hj : j ≤ d) (hd : 2*d ≤ s) :
    ∃ L : Finset (Space s), (∀ V ∈ L, Controlled V) ∧
      (L.card : ℝ) ≤ (2:ℝ)^(κ*(budget s d j*s/300) + C*((s:ℝ)^2/scaleT s)) ∧
      ∀ X, Side p κ u d j X → ∃ V ∈ L, Approx V (budget s d j/300 + s/scaleT s) X := by
  have jd : (j:ℝ) ≤ d := by exact_mod_cast hj
  have ds : 2*(d:ℝ) ≤ s := by exact_mod_cast hd
  rcases le_total (d:ℝ) (s/2-j) with h | h
  · obtain ⟨L, ctrl, sz, hit⟩ := low (2*d) hd
    have b : (↑(2*d:ℕ):ℝ) = 2*budget s d j := by
      rw [budget, min_eq_left h]; push_cast; ring
    rw [b] at sz hit
    refine ⟨L, ctrl, ?_, fun X hX => ?_⟩
    · convert sz using 2
      ring
    · rw [show budget s d j/300 = 2*budget s d j/600 by ring]
      exact hit X hX.spread hX.hi
  · obtain ⟨L, ctrl, sz, hit⟩ := high (s-2*j) (Nat.sub_le _ _)
    have b : (↑(s-2*j:ℕ):ℝ) = 2*budget s d j := by
      rw [budget, min_eq_right h, Nat.cast_sub (by omega : 2*j ≤ s)]; push_cast; ring
    rw [b] at sz hit
    refine ⟨L, ctrl, ?_, fun X hX => ?_⟩
    · convert sz using 2
      ring
    · rw [show budget s d j/300 = 2*budget s d j/600 by ring]
      refine hit X hX.spread ((Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left ?_ κ0)).trans hX.mass_le)
      have av : (dim X:ℝ) + j ≤ s := by exact_mod_cast hX.avail
      rw [budget, min_eq_right h]
      linarith

theorem pay_names {s d j : ℝ} (j0 : 0 ≤ j) (jd : j ≤ d) (ds : 2*d ≤ s) :
    2*(budget s d j*s/300) + (s^2/2 - d*s/4 - s*margin s d/50 + budget s d j/300*s) ≤
      s^2/2 - j*s/4 - s*margin s j/100 := by
  have s0 : 0 ≤ s := by linarith
  have j₁ : margin s j ≤ budget s d j := min_le_min jd le_rfl
  have j₂ : budget s d j ≤ d-j + margin s d := by
    unfold budget margin
    rcases le_total d (s/2-d) with h | h
    · rw [min_eq_left h]; linarith [min_le_left d (s/2-j)]
    · rw [min_eq_right h]; linarith [min_le_right d (s/2-j)]
  linarith [mul_le_mul_of_nonneg_left j₁ s0, mul_le_mul_of_nonneg_left j₂ s0,
    mul_le_mul_of_nonneg_left jd s0]

/-- Exponent at a fixed level before paying for the choice of d. -/
def levelCost (β B κ C : ℝ) (s j : ℕ) : ℝ :=
  κ*((s:ℝ)^2/2 - j*s/4 - s*margin s j/100) +
    (2*C + costC β B κ + 3*κ + 5)*((s:ℝ)^2/scaleT s)

theorem witness_mass (h : Regime β B s) (κ0 : 0 ≤ κ) {σ : Sym2 (Fin s) → Bool → ℝ}
    (hσ : IsSym ((2:ℝ)^κ) σ) (low : EndCatalogue p κ C u false)
    (high : EndCatalogue p κ C u true) (hj : j ≤ d) (hd : 2*d ≤ s) :
    (∑ U ∈ (pivots s).filter (Witness p κ u d j), bwt σ U) ≤ (2:ℝ)^levelCost β B κ C s j := by
  obtain ⟨L, ctrl, sz, hit⟩ := choose_catalogue κ0 low high hj hd
  set b := budget s d j
  have ds : 2*(d:ℝ) ≤ s := by exact_mod_cast hd
  have jd : (j:ℝ) ≤ d := by exact_mod_cast hj
  have b0 : 0 ≤ b := le_min (by positivity) (by linarith)
  let A := L.filter fun V : Space s => d ≤ Module.finrank ℚ V
  let F := fun q : Space s × Space s => (pivots s).filter (Serves q.1 q.2 (b/300 + s/scaleT s))
  let M := κ*((s:ℝ)^2/2 - d*s/4 - s*margin s d/50 + (b/300 + s/scaleT s)*s) +
    (costC β B κ + 2*κ + 5)*((s:ℝ)^2/scaleT s)
  have cov : ∀ U ∈ (pivots s).filter (Witness p κ u d j), ∃ q ∈ A ×ˢ A, U ∈ F q := by
    intro U hU
    obtain ⟨hu, X, Y, hX, hY, ho⟩ := mem_filter.1 hU
    obtain ⟨V, v, vx⟩ := hit X hX
    obtain ⟨W, w, wy⟩ := hit Y hY
    have v' : V ∈ A := mem_filter.2 ⟨v, hX.lo.trans (Submodule.finrank_mono vx.1)⟩
    have w' : W ∈ A := mem_filter.2 ⟨w, hY.lo.trans (Submodule.finrank_mono wy.1)⟩
    exact ⟨(V,W), mem_product.2 ⟨v', w'⟩, mem_filter.2 ⟨hu, X, Y, vx, wy, ho⟩⟩
  have each : ∀ q ∈ A ×ˢ A, ∑ U ∈ F q, bwt σ U ≤ (2:ℝ)^M := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_product.1 hq
    obtain ⟨v,v'⟩ := mem_filter.1 h₁
    obtain ⟨w,w'⟩ := mem_filter.1 h₂
    have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
    exact serves_mass h κ0 hσ (ctrl _ v) (ctrl _ w) v' w' hd (by positivity)
  let N := κ*(b*s/300) + C*((s:ℝ)^2/scaleT s)
  have bound : (A.card:ℝ) ≤ (2:ℝ)^N := (Nat.cast_le.mpr (card_filter_le _ _)).trans sz
  refine (sum_cover _ _ _ _ hσ.bwt_nonneg cov).trans ((sum_le_sum each).trans ?_)
  rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
  calc _ ≤ ((2:ℝ)^N * (2:ℝ)^N) * (2:ℝ)^M := by gcongr
    _ = (2:ℝ)^(N+N+M) := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have paid := mul_le_mul_of_nonneg_left (pay_names (by positivity) jd ds) κ0
      unfold N M levelCost b
      simp only [div_eq_mul_inv] at paid ⊢
      linarith

/-- Strict saving for the total pivot weight at each level. This applies
also when the list weights differ from the pivot weights. -/
theorem level_mass (h : Regime β B s) (κ0 : 0 ≤ κ) {σ : Sym2 (Fin s) → Bool → ℝ}
    (hσ : IsSym ((2:ℝ)^κ) σ) (C0 : 0 ≤ C) (low : EndCatalogue p κ C u false)
    (high : EndCatalogue p κ C u true) (j : ℕ) :
    (∑ U ∈ (pivots s).filter (fun U => level p κ u U = j), bwt σ U) ≤
      (2:ℝ)^(levelCost β B κ C s j + s) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ => hσ.bwt_nonneg U).trans
      ((all_pivots hσ).trans ?_)
    rw [pow_two, ← Real.rpow_natCast 2 s, ← Real.rpow_add two_pos]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have ch : ((s.choose 2 : ℕ):ℝ) ≤ (s:ℝ)^2/2 := by
      rw [Nat.choose_two_right]
      refine Nat.cast_div_le.trans ?_
      have : ((s*(s-1) : ℕ):ℝ) ≤ (s:ℝ)*s := by exact_mod_cast Nat.mul_le_mul_left s (Nat.sub_le s 1)
      push_cast at this ⊢
      linarith
    have tc := costC_nonneg h.β0 h.B0 κ0
    have T0 : 0 < scaleT s := lt_of_lt_of_le zero_lt_one (one_le_scaleT (by positivity))
    have a : 0 ≤ (2*C + costC β B κ + 3*κ + 5)*((s:ℝ)^2/scaleT s) := by positivity
    simp only [levelCost, margin, Nat.cast_zero, sub_zero, min_eq_left (by positivity : 0 ≤ (s:ℝ)/2)]
    linarith [mul_le_mul_of_nonneg_left ch κ0]
  · let T := (range (s+1)).filter fun d => j ≤ d ∧ 2*d ≤ s
    let F := fun d => (pivots s).filter (Witness p κ u d j)
    have cov : ∀ U ∈ (pivots s).filter (fun U => level p κ u U = j), ∃ d ∈ T, U ∈ F d := by
      intro U hU
      obtain ⟨hp,hj'⟩ := mem_filter.1 hU
      have h₁ := level_attained (p := p) (κ := κ) (u := u) U
      rw [hj'] at h₁
      obtain ⟨d,jd,ds,w⟩ := h₁.resolve_left hj.ne'
      exact ⟨d, mem_filter.2 ⟨mem_range.2 (by omega),jd,ds⟩, mem_filter.2 ⟨hp,w⟩⟩
    have each : ∀ d ∈ T, ∑ U ∈ F d, bwt σ U ≤ (2:ℝ)^levelCost β B κ C s j := by
      intro d hd
      obtain ⟨-, jd, ds⟩ := mem_filter.1 hd
      exact witness_mass h κ0 hσ low high jd ds
    have card : (T.card:ℝ) ≤ (2:ℝ)^(s:ℝ) := by
      rw [Real.rpow_natCast]
      have h₁ : T.card ≤ s+1 := (card_filter_le _ _).trans (card_range _).le
      exact_mod_cast h₁.trans (Nat.lt_two_pow_self (n := s))
    refine (sum_cover _ _ _ _ hσ.bwt_nonneg cov).trans ((sum_le_sum each).trans ?_)
    rw [sum_const, nsmul_eq_mul, Real.rpow_add two_pos, mul_comm]
    gcongr

end FiniteMath.SymmWeight.Sharp
