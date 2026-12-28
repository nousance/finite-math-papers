module

public import Review.SymmCountControlProof.Named
public import Review.SymmCountPivotProof.Count

@[expose] public section

/-! # Levels: the rectangle of a heavy pair, trimming names, and their cross rank -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

/-- `pair_bound` before the dimension count: the rectangle itself. -/
theorem pair_rect {β A B η : ℝ} {s : ℕ} (hR : RectangleAt β A B s) (hη : (s:ℝ)^(-β) ≤ η/4)
    {W : Type} [Fintype W] (F : Matrix W W ℚ)
    (hrank : ∀ v : ℚ, v = 0 ∨ v = 1 → ((F - Matrix.of fun _ _ => v).rank : ℝ) ≤ A*s)
    (hheight : ∀ v : ℚ, v = 0 ∨ v = 1 → ∀ (n : ℕ) (I : Fin n → W) (J : Fin n → W),
      height ((F - Matrix.of fun _ _ => v).submatrix I J).det ≤ ((s:ℝ)+2)^(A*s))
    (S T : Finset W) (hS : S.Nonempty) (hT : T.Nonempty)
    (hd : η/2 * (S.card * T.card) ≤
      (((S ×ˢ T).filter fun q => F q.1 q.2 = 0 ∨ F q.1 q.2 = 1).card : ℝ)) :
    ∃ X' ⊆ S, ∃ Y' ⊆ T, X'.Nonempty ∧ Y'.Nonempty ∧
      (S.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * X'.card ∧
      (T.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * Y'.card ∧
      ∃ v : ℚ, ∀ x ∈ X', ∀ y ∈ Y', F x y = v := by
  obtain ⟨v, hv, hdv⟩ : ∃ v : ℚ, (v = 0 ∨ v = 1) ∧
      η/4 * (S.card * T.card) ≤ (((S ×ˢ T).filter fun q => F q.1 q.2 = v).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have e0 := hcon 0 (Or.inl rfl)
    have e1 := hcon 1 (Or.inr rfl)
    have : (((S ×ˢ T).filter fun q => F q.1 q.2 = 0 ∨ F q.1 q.2 = 1).card : ℝ) ≤
        ((S ×ˢ T).filter fun q => F q.1 q.2 = 0).card + ((S ×ˢ T).filter fun q => F q.1 q.2 = 1).card := by
      rw [filter_or]; exact_mod_cast card_union_le _ _
    linarith
  have iS : Nonempty S := hS.to_subtype
  have iT : Nonempty T := hT.to_subtype
  let C : Matrix S T ℚ := (F - Matrix.of fun _ _ => v).submatrix Subtype.val Subtype.val
  have hC : ∀ x y, C x y = F x.1 y.1 - v := fun _ _ => rfl
  let E : Finset (S × T) := univ.filter fun q => C q.1 q.2 = 0
  have cE : ((S ×ˢ T).filter fun q => F q.1 q.2 = v).card ≤ E.card := by
    refine card_le_card_of_surjOn (fun q : S × T => (q.1.1, q.2.1)) ?_
    rintro ⟨x, y⟩ hq
    obtain ⟨hq, h⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨hx, hy⟩ := mem_product.1 hq
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [hC]; exact sub_eq_zero.2 h⟩), rfl⟩
  have r1 : C.rank ≤ (F - Matrix.of fun _ _ => v).rank := Matrix.rank_submatrix_le _ _ _
  have r2 : (C.rank : ℝ) ≤ A*s := le_trans (Nat.cast_le.2 r1) (hrank v hv)
  have r3 : ∀ (n : ℕ) (I : Fin n → S) (J : Fin n → T), Function.Injective I → Function.Injective J →
      height (C.submatrix I J).det ≤ ((s:ℝ)+2)^(A*s) := fun n I J _ _ =>
    hheight v hv n (fun i => (I i).1) (fun j => (J j).1)
  have r4 : ∀ q ∈ E, C q.1 q.2 = 0 := fun q hq => (mem_filter.1 hq).2
  have r5 : η/4 * (Fintype.card S * Fintype.card T) ≤ (E.card : ℝ) := by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hdv.trans (Nat.cast_le.2 cE)
  obtain ⟨X', Y', nX, nY, hz, -, lX, lY⟩ := hR S T C r2 r3 E r4 (η/4) hη r5
  rw [Fintype.card_coe] at lX lY
  have un : ∀ {n m : ℕ} {t : ℝ}, 0 < n → 0 < m → Real.logb 2 ((n:ℝ)/m) ≤ t → (n:ℝ) ≤ (2:ℝ)^t * m := by
    intro n m t hn hm h
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rwa [Real.logb_le_iff_le_rpow one_lt_two (by positivity), div_le_iff₀ hm'] at h
  have uX := un hS.card_pos nX.card_pos lX
  have uY := un hT.card_pos nY.card_pos lY
  refine ⟨X'.map (Function.Embedding.subtype _), ?_, Y'.map (Function.Embedding.subtype _), ?_,
    nX.map, nY.map, by rwa [card_map], by rwa [card_map], v, ?_⟩
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    have := hz x hx' y hy'
    rw [hC] at this
    exact sub_eq_zero.1 this

variable {s : ℕ}

/-- The table `x^T U⁻¹ y` on the cube. -/
def cubeTable (U : Board s) : Matrix (Cube s) (Cube s) ℚ :=
  (Matrix.of fun x => value x) * (rational U)⁻¹ * (Matrix.of fun x => value x)ᵀ

theorem cubeTable_apply (U : Board s) (x y : Cube s) :
    cubeTable U x y = value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) := by
  rw [cubeTable, Matrix.mul_assoc]; rfl

/-- A heavy pair contains a rectangle with orthogonal difference directions. -/
theorem heavy_rect {β B : ℝ} (hs : 1 ≤ s) (hR : RectangleAt β 869 B s) (L : ℕ)
    (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) (U : Board s) (hU : U ∈ pivots s) (X : Finset (Cube s))
    (hH : (heavy U L X).Nonempty) :
    ∃ X' ⊆ heavy U L X, ∃ Y' ⊆ X, X'.Nonempty ∧ Y'.Nonempty ∧
      ((heavy U L X).card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * X'.card ∧
      (X.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * Y'.card ∧
      ∀ x ∈ X', ∀ x' ∈ X', ∀ y ∈ Y', ∀ y' ∈ Y',
        (value x - value x') ⬝ᵥ (rational U)⁻¹.mulVec (value y - value y') = 0 := by
  obtain ⟨-, hgood, hunit⟩ := mem_filter.1 hU
  have sym := hgood.1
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
  have hXne : X.Nonempty := hH.mono (filter_subset _ _)
  obtain ⟨X', h1, Y', h2, n1, n2, l1, l2, v, hv⟩ := pair_rect hR hη (cubeTable U) (by
    intro v _
    have : ((cubeTable U - Matrix.of fun _ _ => v).rank : ℝ) ≤ 3*s := by exact_mod_cast rk v
    have h3 : (3:ℝ)*s ≤ 869*s := by gcongr; norm_num
    exact this.trans h3) (by
    intro v hv n I J
    by_cases hz : ((cubeTable U - Matrix.of fun _ _ => v).submatrix I J).det = 0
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
      exact this.trans (bound_pow hs)) (heavy U L X) X hH hXne (by
    have e : (((heavy U L X) ×ˢ X).filter fun q => cubeTable U q.1 q.2 = 0 ∨ cubeTable U q.1 q.2 = 1).card
        = ∑ y ∈ heavy U L X, (X.filter fun x => Compatible U x y).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun y _ => ?_
      rw [card_filter]
      refine sum_congr rfl fun x _ => ?_
      have : (cubeTable U y x = 0 ∨ cubeTable U y x = 1) ↔ Compatible U x y := by
        rw [cubeTable_apply, ← compatible_symm sym y x]; rfl
      simp only [this]
    rw [e]
    push_cast
    calc (2:ℝ)⁻¹^L/2 * ((heavy U L X).card * X.card) ≤ ∑ _y ∈ heavy U L X, (2:ℝ)⁻¹^L * X.card := by
          rw [sum_const, nsmul_eq_mul]
          have : (0:ℝ) ≤ (2:ℝ)⁻¹^L * ((heavy U L X).card * X.card) := by positivity
          linarith
      _ ≤ _ := sum_le_sum fun y hy => (mem_filter.1 hy).2.le)
  refine ⟨X', h1, Y', h2, n1, n2, l1, l2, fun x hx x' hx' y hy y' hy' => ?_⟩
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← cubeTable_apply,
    ← cubeTable_apply, ← cubeTable_apply, ← cubeTable_apply, hv _ hx _ hy, hv _ hx' _ hy,
    hv _ hx _ hy', hv _ hx' _ hy']
  simp

/-- The pairing of two name bases has rank at most the sum of the excesses over two
subspaces which are orthogonal under `V`. -/
theorem cross_rank {d₁ d₂ a b : ℕ} (V : Matrix (Fin s) (Fin s) ℚ) (Λ₁ : Matrix (Fin s) (Fin d₁) ℚ)
    (Λ₂ : Matrix (Fin s) (Fin d₂) ℚ) (P₁ : Matrix (Fin s) (Fin a) ℚ) (P₂ : Matrix (Fin s) (Fin b) ℚ)
    (h₁ : ∃ G, P₁ = Λ₁ * G) (h₂ : ∃ G, P₂ = Λ₂ * G) (h0 : P₁ᵀ * V * P₂ = 0) :
    (Λ₁ᵀ * V * Λ₂).rank + P₁.rank + P₂.rank ≤ d₁ + d₂ := by
  obtain ⟨G₁, rfl⟩ := h₁
  obtain ⟨G₂, rfl⟩ := h₂
  -- Frobenius: rank (G₁ᵀ M) + rank (M G₂) ≥ rank M when G₁ᵀ M G₂ = 0, seen on kernels
  set M := Λ₁ᵀ * V * Λ₂ with hM
  have z : G₁ᵀ * (M * G₂) = 0 := by
    rw [← h0, hM, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have r1 := Matrix.rank_add_rank_le_card_of_mul_eq_zero z
  rw [Fintype.card_fin, Matrix.rank_transpose] at r1
  have r2 : (Λ₁ * G₁).rank ≤ G₁.rank := Matrix.rank_mul_le_right _ _
  have r3 : (Λ₂ * G₂).rank ≤ G₂.rank := Matrix.rank_mul_le_right _ _
  -- rank M ≤ rank (M G₂) + (d₂ - rank G₂)
  have r4 : M.rank + G₂.rank ≤ (M * G₂).rank + d₂ := by
    have k1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have k2 := LinearMap.finrank_range_add_finrank_ker
      (M.mulVecLin.domRestrict (LinearMap.range G₂.mulVecLin))
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at k1
    rw [Matrix.finrank_range_mulVecLin] at k2
    have k3 : Module.finrank ℚ (LinearMap.range
        (M.mulVecLin.domRestrict (LinearMap.range G₂.mulVecLin))) ≤ (M * G₂).rank := by
      rw [← Matrix.finrank_range_mulVecLin]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, by simp [Matrix.mulVec_mulVec]⟩
    have k4 : Module.finrank ℚ (LinearMap.ker
        (M.mulVecLin.domRestrict (LinearMap.range G₂.mulVecLin))) ≤
        Module.finrank ℚ (LinearMap.ker M.mulVecLin) := by
      refine LinearMap.finrank_le_finrank_of_injective
        (f := ((Submodule.subtype _).comp (Submodule.subtype _)).codRestrict _ (fun x => x.2)) ?_
      intro x y h
      have h' := congrArg (fun z => (z.1 : Fin d₂ → ℚ)) h
      exact Subtype.ext (Subtype.ext h')
    omega
  omega

/-- Names can be trimmed to any smaller dimension by appending coordinate equations. -/
theorem trim_name {m D d : ℕ} (hs : 1 ≤ s) (H : Matrix (Fin m) (Fin s) ℤ) (hH : ∀ i j, |H i j| ≤ s)
    (hD : Module.finrank ℚ (LinearMap.ker (H.map (Int.cast : ℤ → ℚ)).mulVecLin) = D) (hd : d ≤ D) :
    ∃ (m' : ℕ) (H' : Matrix (Fin m') (Fin s) ℤ), (∀ i j, |H' i j| ≤ s) ∧
      LinearMap.ker (H'.map (Int.cast : ℤ → ℚ)).mulVecLin ≤
        LinearMap.ker (H.map (Int.cast : ℤ → ℚ)).mulVecLin ∧
      Module.finrank ℚ (LinearMap.ker (H'.map (Int.cast : ℤ → ℚ)).mulVecLin) = d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k generalizing m with
  | zero => exact ⟨m, H, hH, le_rfl, by simpa using hD⟩
  | succ k ih =>
    set S := LinearMap.ker (H.map (Int.cast : ℤ → ℚ)).mulVecLin with hS
    have hne : S ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hD; omega
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff S).1 hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    let H₁ : Matrix (Fin (m+1)) (Fin s) ℤ :=
      Matrix.of fun a c => if h : a.1 < m then H ⟨a.1, h⟩ c else if c = i then 1 else 0
    have H₁l : ∀ (j : Fin m) c, H₁ j.castSucc c = H j c := fun j c => by simp [H₁]
    have H₁r : ∀ c, H₁ (Fin.last m) c = if c = i then 1 else 0 := fun c => by simp [H₁]
    have mem : ∀ y, y ∈ LinearMap.ker (H₁.map (Int.cast : ℤ → ℚ)).mulVecLin ↔ y ∈ S ∧ y i = 0 := by
      intro y
      rw [hS, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        funext_iff, funext_iff, Fin.forall_fin_succ']
      refine and_congr (forall_congr' fun j => ?_) ?_
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, H₁l, Pi.zero_apply]
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, H₁r, Pi.zero_apply]
        simp
    have hb : ∀ a c, |H₁ a c| ≤ s := by
      intro a c
      refine Fin.lastCases ?_ (fun j => ?_) a
      · rw [H₁r]
        have : (1:ℤ) ≤ s := by exact_mod_cast hs
        split_ifs
        · rwa [abs_one]
        · rw [abs_zero]; omega
      · rw [H₁l]; exact hH j c
    set S₁ := LinearMap.ker (H₁.map (Int.cast : ℤ → ℚ)).mulVecLin with hS₁
    have le1 : S₁ ≤ S := fun y hy => ((mem y).1 hy).1
    -- the coordinate form drops the dimension by one
    let φ : S →ₗ[ℚ] ℚ := (LinearMap.proj i).comp S.subtype
    have d1 : Module.finrank ℚ S₁ = d + k := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 : LinearMap.range φ = ⊤ := by
        refine LinearMap.range_eq_top.2 fun t => ⟨(t / x i) • ⟨x, hx⟩, ?_⟩
        change (t / x i) * x i = t
        exact div_mul_cancel₀ t hi
      have h3 : Module.finrank ℚ (LinearMap.ker φ) = Module.finrank ℚ S₁ := by
        have : S₁ = (LinearMap.ker φ).map S.subtype := by
          ext y
          rw [hS₁, mem]
          constructor
          · rintro ⟨a, b⟩; exact ⟨⟨y, a⟩, b, rfl⟩
          · rintro ⟨⟨z, a⟩, b, rfl⟩; exact ⟨a, b⟩
        rw [this]
        exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ S.injective_subtype _))
      rw [h2, finrank_top, Module.finrank_self, h3, hD] at h1
      omega
    obtain ⟨m', H', a1, a2, a3⟩ := ih H₁ hb d1 (Nat.le_add_right _ _)
    exact ⟨m', H', a1, a2.trans le1, a3⟩

end FiniteMath.SymmCount
