module

public import Review.SymmWeightProof.HeavyDense
public import Review.SymmWeightProof.Regime
public import Review.SymmCountLevelsProof.Level

@[expose] public section

/-! # The orthogonal pair behind a heavy set of columns -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s : ℕ} {β B κ : ℝ}

/-- The weight of a labelled column. -/
def labW (u : Fin s → Fin s → Bool → ℝ) (q : Fin s × Cube s) : ℝ := wgt (u q.1) q.2

/-- The heavy choices at label `c` in the candidate set `X`, for the pivot `U`. -/
def hvy (η : ℝ) (U : Board s) (u : Fin s → Fin s → Bool → ℝ) (X : Finset (Fin s × Cube s)) (c : Fin s) :
    Finset (Fin s × Cube s) :=
  (X ∩ univ.filter fun a => a.1 = c).filter fun a =>
    η * mass (labW u) X < mass (labW u) (X.filter fun b => Compatible U a.2 b.2)

theorem table_bounds (hs : 1 ≤ s) (U : Board s) (hU : U ∈ pivots s) :
    (∀ v : ℚ, v = 0 ∨ v = 1 → ((cubeTable U - Matrix.of fun _ _ => v).rank : ℝ) ≤ 869*s) ∧
    ∀ v : ℚ, v = 0 ∨ v = 1 → ∀ (n : ℕ) (I J : Fin n → Cube s),
      height ((cubeTable U - Matrix.of fun _ _ => v).submatrix I J).det ≤ ((s:ℝ)+2)^((869:ℝ)*s) := by
  obtain ⟨-, hgood, hunit⟩ := mem_filter.1 hU
  have hinv : rational U * (rational U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hV : IntB (s+2) (Matrix.of fun x : Cube s => value x) :=
    IntB.bool (by omega) fun (x : Cube s) i => x i = true
  have hUi : IntB (s+2) (rational U) := IntB.bool (by omega) fun i j => U i j = true
  have tt : Tame (s+2) (3*s) (cubeTable U) := by
    have := (hV.tame.mul (by omega) (hUi.tame.inv (by omega) hinv)).mul (by omega) hV.tame.transpose
    simp only [Fintype.card_fin] at this
    exact this.mono le_rfl (by omega)
  have rk : ∀ v : ℚ, (cubeTable U - Matrix.of fun _ _ => v).rank ≤ 3*s := by
    intro v
    rw [sub_eq_add_neg]
    refine (rank_sum_le _ _).trans ?_
    have r1 : (cubeTable U).rank ≤ s := by
      rw [cubeTable, Matrix.mul_assoc]
      refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
      rw [Fintype.card_fin]
    have r2 : (-(Matrix.of fun _ _ => v) : Matrix (Cube s) (Cube s) ℚ).rank ≤ 1 := by
      have : (-(Matrix.of fun _ _ => v) : Matrix (Cube s) (Cube s) ℚ) =
          (Matrix.of fun _ (_ : Unit) => (1:ℚ)) * (Matrix.of fun (_ : Unit) _ => -v) := by
        ext x y; simp [Matrix.mul_apply]
      rw [this]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
    omega
  refine ⟨fun v _ => ?_, fun v hv n I J => ?_⟩
  · have : ((cubeTable U - Matrix.of fun _ _ => v).rank : ℝ) ≤ 3*s := by exact_mod_cast rk v
    have h3 : (3:ℝ)*s ≤ 869*s := by gcongr; norm_num
    exact this.trans h3
  · by_cases hz : ((cubeTable U - Matrix.of fun _ _ => v).submatrix I J).det = 0
    · rw [hz, height_zero]
      exact Real.one_le_rpow (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]) (by positivity)
    · have hn := (minor_le_rank _ I J hz).trans (rk v)
      have iv : IntB (s+2) (-(Matrix.of fun _ _ => v) : Matrix (Cube s) (Cube s) ℚ) := by
        refine IntB.neg fun i j => ?_
        rcases hv with rfl | rfl
        · exact ⟨0, by simp, by rw [abs_zero]; push_cast; omega⟩
        · exact ⟨1, by simp, by rw [abs_one]; push_cast; omega⟩
      have t3 := tt.add iv.tame
      rw [← sub_eq_add_neg] at t3
      have := (t3.mono (by omega : (s+2) + (s+2) ≤ 6*(s+2)) (by omega : 3*s+0 ≤ 76*s)).height
        (by omega) (3*s) n I J hn
      exact this.trans (bound_pow hs)

/-- The bits lost from a heavy set to one side of its rectangle. -/
def lossC (B : ℝ) (s : ℕ) : ℝ := (7+B)*(s/scaleT s)

theorem heavy_rect_mass (h : Regime β B s) (U : Board s) (hU : U ∈ pivots s)
    (u : Fin s → Fin s → Bool → ℝ) (hu : ∀ c, IsGrid ((2:ℝ)^κ) (u c)) (X : Finset (Fin s × Cube s))
    (c : Fin s) (hone : 1 < mass (labW u) (hvy (dens β s) U u X c)) :
    ∃ (c' : Fin s) (X' Y' : Finset (Cube s)), X'.Nonempty ∧ Y'.Nonempty ∧
      mass (labW u) (hvy (dens β s) U u X c) ≤ (2:ℝ)^lossC B s * mass (wgt (u c)) X' ∧
      mass (labW u) (hvy (dens β s) U u X c) ≤ (2:ℝ)^lossC B s * mass (wgt (u c')) Y' ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x ∈ X', t ≤ wgt (u c) x ∧ wgt (u c) x ≤ 2*t) ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x ∈ Y', t ≤ wgt (u c') x ∧ wgt (u c') x ≤ 2*t) ∧
      ∀ x ∈ X', ∀ x' ∈ X', ∀ y ∈ Y', ∀ y' ∈ Y',
        (value x - value x') ⬝ᵥ (rational U)⁻¹.mulVec (value y - value y') = 0 := by
  have s1 := h.sR
  have η0 := h.dens_pos
  have η1 := h.dens_le
  set η := dens β s with hη
  have w0 : ∀ q, 0 ≤ labW u q := fun q => (hu q.1).wgt_nonneg _
  have cong : mass (labW u) (hvy η U u X c) = mass (labW u)
      ((X ∩ univ.filter fun a => a.1 = c).filter
        fun a => η * mass (labW u) X < mass (labW u) (X.filter fun b => Compatible U a.2 b.2)) := rfl
  obtain ⟨c', S, T, cS, hT, hd⟩ := heavy_dense w0 (fun a b => Compatible U a.2 b.2) c η η0 X (by
    rw [cong] at hone; convert hone)
  have cS' : mass (fun x => labW u (c, x)) S = mass (labW u) (hvy η U u X c) := by
    rw [cS, cong]; congr!
  clear cS
  change η/(2*Fintype.card (Fin s)) * mass (wgt (u c)) S ≤ mass (wgt (u c')) T at hT
  change mass (wgt (u c)) S = _ at cS'
  rw [Fintype.card_fin] at hT
  rw [← cS'] at hone ⊢
  set m := mass (wgt (u c)) S with hm
  have ht := h.tiny
  rw [← hη] at ht
  have sm : (4:ℝ)⁻¹^s ≤ η/2/8*(η/(2*(s:ℝ))) := ht.trans (le_of_eq (by field_simp; norm_num))
  have r1 : η/(2*(s:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have r2 : η/(2*(s:ℝ)) ≤ mass (wgt (u c')) T := by
    refine le_trans ?_ hT
    exact le_mul_of_one_le_right (by positivity) hone.le
  have cW : ∀ S : Finset (Cube s), S.card ≤ 2^s := fun S => by
    have := card_le_univ S; simpa using this
  obtain ⟨tb1, tb2⟩ := table_bounds h.hs U hU
  obtain ⟨X', -, Y', -, nX, nY, mX, mY, uX, uY, v, hv⟩ := rect_mass h.hs h.rect (half_pos η0)
    (by rw [h.rpow_neg]; exact le_of_eq (by ring)) (cubeTable U) tb1 tb2 (hu c).wgt_nonneg
    (hu c).wgt_le_one (hu c').wgt_nonneg (hu c').wgt_le_one S T (cW S) (cW T)
    (sm.trans (mul_le_mul_of_nonneg_left (r1.trans hone.le) (by positivity)))
    (sm.trans (mul_le_mul_of_nonneg_left r2 (by positivity)))
    (hd.trans (le_of_eq (sum_congr rfl fun q _ => by
      simp only [cubeTable_apply]; rfl)))
  have m1 := mass_nonneg (hu c).wgt_nonneg X'
  have m2 := mass_nonneg (hu c').wgt_nonneg Y'
  have ll := h.log_loss
  have q0 : 0 ≤ (s:ℝ)/scaleT s := by linarith [h.one_le_quot]
  have big : 2*(s:ℝ)/η ≤ (2:ℝ)^(2*(s/scaleT s)) := by
    have hx := h.xs
    have xl := h.large
    have : 2*(s:ℝ)/η = (1/32)*(s*(s:ℝ)^β) := by rw [hη]; unfold dens; field_simp; ring
    rw [this]
    have p1 : (s:ℝ)+2 = (2:ℝ)^(scaleT s) := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
    calc (1/32)*(s*(s:ℝ)^β) ≤ (1/32)*(s*s) := by gcongr
      _ ≤ ((s:ℝ)+2)^2 := by nlinarith
      _ = (2:ℝ)^(2*scaleT s) := by
          rw [p1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by have := h.scale_le_quot; linarith)
  have eL : (2:ℝ)^lossC B s = (2:ℝ)^(2*((s:ℝ)/scaleT s)) * (2:ℝ)^((5+B)*(s/scaleT s)) := by
    rw [← Real.rpow_add two_pos]; congr 1; unfold lossC; ring
  refine ⟨c', X', Y', nX, nY, ?_, ?_, uX, uY, fun x hx x' hx' y hy y' hy' => ?_⟩
  · refine mX.trans (mul_le_mul_of_nonneg_right ?_ m1)
    refine ll.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    unfold lossC; nlinarith
  · have e : m = 2*(s:ℝ)/η * (η/(2*s)*m) := by field_simp
    calc m = 2*(s:ℝ)/η * (η/(2*s)*m) := e
      _ ≤ 2*(s:ℝ)/η * (loss β B (η/2) s * mass (wgt (u c')) Y') :=
          mul_le_mul_of_nonneg_left (hT.trans mY) (by positivity)
      _ ≤ (2:ℝ)^(2*((s:ℝ)/scaleT s)) * ((2:ℝ)^((5+B)*(s/scaleT s)) * mass (wgt (u c')) Y') := by
          have := loss_nonneg (β := β) (B := B) (s := s) (half_pos η0)
          gcongr
      _ = _ := by rw [eL]; ring
  · rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← cubeTable_apply,
      ← cubeTable_apply, ← cubeTable_apply, ← cubeTable_apply, hv _ hx _ hy, hv _ hx' _ hy,
      hv _ hx _ hy', hv _ hx' _ hy']
    simp

theorem cube_mass (κ0 : 0 ≤ κ) {u : Fin s → Bool → ℝ} (hu : IsGrid ((2:ℝ)^κ) u) (Y : Finset (Cube s)) :
    mass (wgt u) Y ≤ (2:ℝ)^(κ*Module.finrank ℚ (diffs Y)) := by
  have e : (2:ℝ)^(κ*Module.finrank ℚ (diffs Y)) = ((2:ℝ)^κ)^Module.finrank ℚ (diffs Y) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  rw [e]
  refine affine_mass (Real.one_le_rpow one_le_two κ0) (diffs Y) Y value ?_ (fun a _ i => value_mem a i)
    (fun a ha b hb => Submodule.subset_span ⟨a, ha, b, hb, rfl⟩) hu _ fun x _ => le_of_eq ?_
  · intro a _ b _ h
    funext i
    have := congrFun h i
    simp only [value] at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · refine prod_congr rfl fun i _ => ?_
    unfold bitOf value
    cases hx : x i <;> simp <;> rw [hx]

/-- Orthogonal difference spaces have dimensions adding to at most `s`. -/
theorem orth_dims (U : Board s) (hU : U ∈ pivots s) (X' Y' : Finset (Cube s))
    (orth : ∀ x ∈ X', ∀ x' ∈ X', ∀ y ∈ Y', ∀ y' ∈ Y',
        (value x - value x') ⬝ᵥ (rational U)⁻¹.mulVec (value y - value y') = 0) :
    Module.finrank ℚ (diffs X') + Module.finrank ℚ (diffs Y') ≤ s := by
  obtain ⟨-, -, hunit⟩ := mem_filter.1 hU
  have hinv : rational U * (rational U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hor := diffs_orth _ _ _ orth
  obtain ⟨P₁, p1, p2⟩ := basis_matrix (diffs X') _ rfl
  obtain ⟨P₂, p3, p4⟩ := basis_matrix (diffs Y') _ rfl
  have o : P₁ᵀ * ((rational U)⁻¹ * P₂) = 0 := by
    ext i j
    have i1 : (fun k => P₁ k i) ∈ diffs X' := by
      rw [← p2]; exact ⟨Pi.single i 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    have i2 : (fun k => P₂ k j) ∈ diffs Y' := by
      rw [← p4]; exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    exact hor _ i1 _ i2
  have r := Matrix.rank_add_rank_le_card_of_mul_eq_zero o
  have r2 : P₂.rank ≤ ((rational U)⁻¹ * P₂).rank := by
    have := Matrix.rank_mul_le_right (rational U) ((rational U)⁻¹ * P₂)
    rwa [← Matrix.mul_assoc, hinv, Matrix.one_mul] at this
  rw [Matrix.rank_transpose, Fintype.card_fin, p1] at r
  rw [p3] at r2
  omega

/-- Heavy sets weigh at most `s/2` positions, up to the loss. -/
theorem heavy_half_mass (h : Regime β B s) (κ0 : 0 ≤ κ) (U : Board s) (hU : U ∈ pivots s)
    (u : Fin s → Fin s → Bool → ℝ) (hu : ∀ c, IsGrid ((2:ℝ)^κ) (u c)) (X : Finset (Fin s × Cube s))
    (c : Fin s) (t : ℝ) (t0 : 0 < t) (ht : (2:ℝ)^t ≤ mass (labW u) (hvy (dens β s) U u X c)) :
    t ≤ κ*s/2 + lossC B s := by
  obtain ⟨c', X', Y', -, -, mX, mY, -, -, orth⟩ := heavy_rect_mass h U hU u hu X c
    ((Real.one_lt_rpow one_lt_two t0).trans_le ht)
  have dd := orth_dims U hU X' Y' orth
  have step : ∀ (c : Fin s) (Z : Finset (Cube s)), (2:ℝ)^t ≤ (2:ℝ)^lossC B s * mass (wgt (u c)) Z →
      t ≤ lossC B s + κ*Module.finrank ℚ (diffs Z) := by
    intro c Z hZ
    have h1 := hZ.trans (mul_le_mul_of_nonneg_left (cube_mass κ0 (hu c) Z) (by positivity))
    rw [← Real.rpow_add two_pos] at h1
    exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h1
  have a1 := step c X' (ht.trans mX)
  have a2 := step c' Y' (ht.trans mY)
  have dd' : (Module.finrank ℚ (diffs X') : ℝ) + Module.finrank ℚ (diffs Y') ≤ s := by exact_mod_cast dd
  have := mul_le_mul_of_nonneg_left dd' κ0
  linarith

end FiniteMath.SymmWeight
