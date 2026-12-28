module

public import Review.SymmGridProof.Pivot

@[expose] public section

/-! # The orthogonal pair behind a heavy set of columns -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when loss loss_nonneg Regime dens lights costC pow_two
  costC_nonneg family_mass label_mass heavy_dense lossC batchC sum_le_inj sum_cover rankLoss)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {n s d q n₀ c₀ : ℕ}
  {β B κ : ℝ}

/-- The table `x^T U⁻¹ y` on the words. -/
def cubeTable (Γ : Pool K) (U : Tab Γ s) : Matrix (Word Γ s) (Word Γ s) K :=
  (Matrix.of fun x => value Γ x) * (entries Γ U)⁻¹ * (Matrix.of fun x => value Γ x)ᵀ

theorem cubeTable_apply (U : Tab Γ s) (x y : Word Γ s) :
    cubeTable Γ U x y = value Γ x ⬝ᵥ (entries Γ U)⁻¹.mulVec (value Γ y) := by
  rw [cubeTable, Matrix.mul_assoc]; rfl

theorem table_fine (r₀ : Reg b Γ β B n₀ c₀ q s) (U : Tab Γ s) (hU : U ∈ pivots Γ s) (γ : Γ.Sym) :
    Fine b (tableA n₀ c₀ l) s (cubeTable Γ U - Matrix.of fun _ _ => Γ.val γ) := by
  have hs := r₀.base.hs
  have hn := r₀.n1
  have hc := r₀.c1
  obtain ⟨-, -, hunit⟩ := mem_filter.1 hU
  have hinv : entries Γ U * (entries Γ U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hinv' : (entries Γ U)⁻¹ * entries Γ U = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have c1 : 1 ≤ c₀*(s+2) := Nat.mul_pos hc (by omega)
  have N0 : s*l ≤ n₀*s := by rw [Nat.mul_comm s l]; exact Nat.mul_le_mul_right s hn
  have hΓ' : Γ.Int b (c₀*(s+2)) := ⟨fun x => (r₀.int.1 x).mono (Nat.le_mul_of_pos_right _ (by omega)),
    r₀.int.2.mono (Nat.le_mul_of_pos_right _ (by omega))⟩
  have hV : IntK b (c₀*(s+2)) (Matrix.of fun x : Word Γ s => value Γ x) := fun x i => hΓ'.1 _
  have hUi : IntK b (c₀*(s+2)) (entries Γ U) := fun i j => hΓ'.1 _
  have tt : TameK b (c₀*(s+2)) (3*(n₀*s)) (cubeTable Γ U) := by
    have := (hV.tame.mul c1 (hUi.tame.inv_of_equiv c1 hinv hinv')).mul c1 hV.tame.transpose
    simp only [Fintype.card_fin] at this
    exact this.mono le_rfl (by omega)
  have iv : IntK b (c₀*(s+2)) (-(Matrix.of fun _ _ => Γ.val γ) : Matrix (Word Γ s) (Word Γ s) K) := by
    intro i j
    change IntB _ (reg b (-Γ.val γ))
    rw [map_neg]; exact (hΓ'.1 γ).neg
  have t3 := tt.add iv.tame
  rw [← sub_eq_add_neg] at t3
  refine TameK.fine hs (by omega) (t3.mono (by ring_nf; omega : _ ≤ (6*c₀)*(s+2)) (by ring_nf; omega : _ ≤ (62*n₀)*s)) ?_
  have e : cubeTable Γ U - Matrix.of (fun _ _ => Γ.val γ) =
      Matrix.fromCols (Matrix.of fun x => value Γ x) (Matrix.of fun _ (_ : Unit) => (1:K)) *
        Matrix.fromRows ((entries Γ U)⁻¹ * (Matrix.of fun x => value Γ x)ᵀ) (Matrix.of fun (_ : Unit) _ => -Γ.val γ) := by
    rw [Matrix.fromCols_mul_fromRows, cubeTable, Matrix.mul_assoc, sub_eq_add_neg]
    congr 1
    ext x y; simp [Matrix.mul_apply]
  rw [e]
  refine (big_rank_mul _ _).trans ?_
  have : Fintype.card (Fin s ⊕ Unit) ≤ 3*s := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  calc _ ≤ 3*s*l := Nat.mul_le_mul_right l this
    _ = _ := by ring

/-- The weight of a labelled column. -/
def labW (u : Fin s → Fin s → Γ.Sym → ℝ) (q : Fin s × Word Γ s) : ℝ := wgt (u q.1) q.2

/-- The heavy choices at label `c` in the candidate set `X`, for the pivot `U`. -/
def hvy (η : ℝ) (U : Tab Γ s) (u : Fin s → Fin s → Γ.Sym → ℝ) (X : Finset (Fin s × Word Γ s)) (c : Fin s) :
    Finset (Fin s × Word Γ s) :=
  (X ∩ univ.filter fun a => a.1 = c).filter fun a =>
    η * mass (labW u) X < mass (labW u) (X.filter fun b => Compatible Γ U a.2 b.2)

theorem heavy_rect_mass (r₀ : Reg b Γ β B n₀ c₀ q s) (U : Tab Γ s) (hU : U ∈ pivots Γ s)
    (u : Fin s → Fin s → Γ.Sym → ℝ) (hu : ∀ c, IsGrid ((2:ℝ)^κ) (u c)) (X : Finset (Fin s × Word Γ s))
    (c : Fin s) (hone : 1 < mass (labW u) (hvy (dens β s) U u X c)) :
    ∃ (c' : Fin s) (X' Y' : Finset (Word Γ s)), X'.Nonempty ∧ Y'.Nonempty ∧
      mass (labW u) (hvy (dens β s) U u X c) ≤ (2:ℝ)^lossC (B+2*q) s * mass (wgt (u c)) X' ∧
      mass (labW u) (hvy (dens β s) U u X c) ≤ (2:ℝ)^lossC (B+2*q) s * mass (wgt (u c')) Y' ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x ∈ X', t ≤ wgt (u c) x ∧ wgt (u c) x ≤ 2*t) ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x ∈ Y', t ≤ wgt (u c') x ∧ wgt (u c') x ≤ 2*t) ∧
      ∀ x ∈ X', ∀ x' ∈ X', ∀ y ∈ Y', ∀ y' ∈ Y',
        (value Γ x - value Γ x') ⬝ᵥ (entries Γ U)⁻¹.mulVec (value Γ y - value Γ y') = 0 := by
  have h := r₀.base
  have s1 := h.sR
  have η0 := h.dens_pos
  have η1 := h.dens_le
  set η := dens β s with hη
  have w0 : ∀ q, 0 ≤ labW u q := fun q => (hu q.1).wgt_nonneg _
  have cong : mass (labW u) (hvy η U u X c) = mass (labW u)
      ((X ∩ univ.filter fun a => a.1 = c).filter
        fun a => η * mass (labW u) X < mass (labW u) (X.filter fun b => Compatible Γ U a.2 b.2)) := rfl
  obtain ⟨c', S, T, cS, hT, hd⟩ := heavy_dense w0 (fun a b => Compatible Γ U a.2 b.2) c η η0 X (by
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
  have sm : (4:ℝ)⁻¹^(q*s) ≤ η/2/8*(η/(2*(s:ℝ))) := ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left s r₀.q1)).trans ht).trans (le_of_eq (by field_simp; norm_num))
  have r1 : η/(2*(s:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have r2 : η/(2*(s:ℝ)) ≤ mass (wgt (u c')) T := by
    refine le_trans ?_ hT
    exact le_mul_of_one_le_right (by positivity) hone.le
  have cW : ∀ S : Finset (Word Γ s), S.card ≤ 2^(q*s) := fun S => by
    refine (card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Nat.pow_mul]
    exact Nat.pow_le_pow_left r₀.size _
  obtain ⟨X', -, Y', -, nX, nY, mX, mY, uX, uY, v, hv⟩ := rect_mass h.hs r₀.q1 r₀.rect (half_pos η0)
    (by rw [h.rpow_neg]; linarith) (cubeTable Γ U) (table_fine r₀ U hU) (hu c).wgt_nonneg
    (hu c).wgt_le_one (hu c').wgt_nonneg (hu c').wgt_le_one S T (cW S) (cW T)
    (sm.trans (mul_le_mul_of_nonneg_left (r1.trans hone.le) (by positivity)))
    (sm.trans (mul_le_mul_of_nonneg_left r2 (by positivity)))
    (hd.trans (le_of_eq (sum_congr rfl fun q _ => by
      simp only [cubeTable_apply]; rfl)))
  have m1 := mass_nonneg (hu c).wgt_nonneg X'
  have m2 := mass_nonneg (hu c').wgt_nonneg Y'
  have ll := r₀.log_lossK
  have q0 : 0 ≤ (s:ℝ)/scaleT s := by linarith [h.one_le_quot]
  have big : 2*(s:ℝ)/η ≤ (2:ℝ)^(2*(s/scaleT s)) := by
    have hx := h.xs
    have xl := h.large
    have : 2*(s:ℝ)/η = (1/32)*(s*(s:ℝ)^β) := by rw [hη]; unfold FiniteMath.SymmWeight.dens; field_simp; ring
    rw [this]
    have p1 : (s:ℝ)+2 = (2:ℝ)^(scaleT s) := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
    calc (1/32)*(s*(s:ℝ)^β) ≤ (1/32)*(s*s) := by gcongr
      _ ≤ ((s:ℝ)+2)^2 := by nlinarith
      _ = (2:ℝ)^(2*scaleT s) := by
          rw [p1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by have := h.scale_le_quot; linarith)
  have eL : (2:ℝ)^lossC (B+2*q) s = (2:ℝ)^(2*((s:ℝ)/scaleT s)) * (2:ℝ)^((5+(B+2*q))*(s/scaleT s)) := by
    rw [← Real.rpow_add two_pos]; congr 1; unfold lossC; ring
  refine ⟨c', X', Y', nX, nY, ?_, ?_, uX, uY, fun x hx x' hx' y hy y' hy' => ?_⟩
  · refine mX.trans (mul_le_mul_of_nonneg_right ?_ m1)
    refine ll.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    unfold lossC; nlinarith
  · have e : m = 2*(s:ℝ)/η * (η/(2*s)*m) := by field_simp
    calc m = 2*(s:ℝ)/η * (η/(2*s)*m) := e
      _ ≤ 2*(s:ℝ)/η * (lossK q β B (η/2) s * mass (wgt (u c')) Y') :=
          mul_le_mul_of_nonneg_left (hT.trans mY) (by positivity)
      _ ≤ (2:ℝ)^(2*((s:ℝ)/scaleT s)) * ((2:ℝ)^((5+(B+2*q))*(s/scaleT s)) * mass (wgt (u c')) Y') := by
          have := lossK_nonneg (q := q) (β := β) (B := B) (s := s) (half_pos η0)
          gcongr
      _ = _ := by rw [eL]; ring
  · rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← cubeTable_apply,
      ← cubeTable_apply, ← cubeTable_apply, ← cubeTable_apply, hv _ hx _ hy, hv _ hx' _ hy,
      hv _ hx _ hy', hv _ hx' _ hy']
    simp

theorem cube_mass (κ0 : 0 ≤ κ) {u : Fin s → Γ.Sym → ℝ} (hu : IsGrid ((2:ℝ)^κ) u) (Y : Finset (Word Γ s)) :
    mass (wgt u) Y ≤ (2:ℝ)^(κ*Module.finrank K (diffs Γ Y)) := by
  have e : (2:ℝ)^(κ*Module.finrank K (diffs Γ Y)) = ((2:ℝ)^κ)^Module.finrank K (diffs Γ Y) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  rw [e]
  refine affine_mass (Real.one_le_rpow one_le_two κ0) (diffs Γ Y) Y (value Γ) (fun _ _ _ _ h => value_inj h)
    (fun a _ i => ⟨a i, rfl⟩) (fun a ha b hb => Submodule.subset_span ⟨a, ha, b, hb, rfl⟩) hu _ fun x _ => le_of_eq ?_
  exact prod_congr rfl fun i _ => congrArg (u i) (Γ.symOf_val (x i)).symm

/-- Orthogonal difference spaces have dimensions adding to at most `s`. -/
theorem orth_dims (U : Tab Γ s) (hU : U ∈ pivots Γ s) (X' Y' : Finset (Word Γ s))
    (orth : ∀ x ∈ X', ∀ x' ∈ X', ∀ y ∈ Y', ∀ y' ∈ Y',
        (value Γ x - value Γ x') ⬝ᵥ (entries Γ U)⁻¹.mulVec (value Γ y - value Γ y') = 0) :
    Module.finrank K (diffs Γ X') + Module.finrank K (diffs Γ Y') ≤ s := by
  obtain ⟨-, -, hunit⟩ := mem_filter.1 hU
  have hinv : entries Γ U * (entries Γ U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hor := diffs_orth _ _ _ orth
  obtain ⟨P₁, p1, p2⟩ := basis_matrix (diffs Γ X') _ rfl
  obtain ⟨P₂, p3, p4⟩ := basis_matrix (diffs Γ Y') _ rfl
  have o : P₁ᵀ * ((entries Γ U)⁻¹ * P₂) = 0 := by
    ext i j
    have i1 : (fun k => P₁ k i) ∈ diffs Γ X' := by
      rw [← p2]; exact ⟨Pi.single i 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    have i2 : (fun k => P₂ k j) ∈ diffs Γ Y' := by
      rw [← p4]; exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    exact hor _ i1 _ i2
  have r := Matrix.rank_add_rank_le_card_of_mul_eq_zero o
  have r2 : P₂.rank ≤ ((entries Γ U)⁻¹ * P₂).rank := by
    have := Matrix.rank_mul_le_right (entries Γ U) ((entries Γ U)⁻¹ * P₂)
    rwa [← Matrix.mul_assoc, hinv, Matrix.one_mul] at this
  rw [Matrix.rank_transpose, Fintype.card_fin, p1] at r
  rw [p3] at r2
  omega

/-- Heavy sets weigh at most `s/2` positions, up to the loss. -/
theorem heavy_half_mass (r₀ : Reg b Γ β B n₀ c₀ q s) (κ0 : 0 ≤ κ) (U : Tab Γ s) (hU : U ∈ pivots Γ s)
    (u : Fin s → Fin s → Γ.Sym → ℝ) (hu : ∀ c, IsGrid ((2:ℝ)^κ) (u c)) (X : Finset (Fin s × Word Γ s))
    (c : Fin s) (t : ℝ) (t0 : 0 < t) (ht : (2:ℝ)^t ≤ mass (labW u) (hvy (dens β s) U u X c)) :
    t ≤ κ*s/2 + lossC (B+2*q) s := by
  obtain ⟨c', X', Y', -, -, mX, mY, -, -, orth⟩ := heavy_rect_mass r₀ U hU u hu X c
    ((Real.one_lt_rpow one_lt_two t0).trans_le ht)
  have dd := orth_dims U hU X' Y' orth
  have step : ∀ (c : Fin s) (Z : Finset (Word Γ s)), (2:ℝ)^t ≤ (2:ℝ)^lossC (B+2*q) s * mass (wgt (u c)) Z →
      t ≤ lossC (B+2*q) s + κ*Module.finrank K (diffs Γ Z) := by
    intro c Z hZ
    have h1 := hZ.trans (mul_le_mul_of_nonneg_left (cube_mass κ0 (hu c) Z) (by positivity))
    rw [← Real.rpow_add two_pos] at h1
    exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h1
  have a1 := step c X' (ht.trans mX)
  have a2 := step c' Y' (ht.trans mY)
  have dd' : (Module.finrank K (diffs Γ X') : ℝ) + Module.finrank K (diffs Γ Y') ≤ s := by exact_mod_cast dd
  have := mul_le_mul_of_nonneg_left dd' κ0
  linarith


end FiniteMath.SymmGrid
