module

public import Review.SymmBlockRankProof.Restrict
public import Review.SymmNameImplicationsProof.Perp
public import Review.SymmBiasProof.Law

@[expose] public section

/-! # One frame controls every large rectangle -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount FiniteMath.SymmName
open scoped Classical

variable {s : ℕ}

abbrev Vec (s : ℕ) := Submodule ℚ (Fin s → ℚ)

theorem inf_dim {X Y C : Vec s} (hX : X ≤ C) (hY : Y ≤ C) :
    finrank ℚ X + finrank ℚ Y ≤ finrank ℚ (X ⊓ Y : Vec s) + finrank ℚ C := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have h2 := Submodule.finrank_mono (sup_le hX hY)
  omega

/-- Two spaces pair to zero after giving up `r` dimensions. -/
def Near (M : Matrix (Fin s) (Fin s) ℚ) (A B : Vec s) (r : ℝ) : Prop :=
  ∃ A₀ ≤ A, ∃ B₀ ≤ B, (finrank ℚ A : ℝ) + finrank ℚ B ≤ finrank ℚ A₀ + finrank ℚ B₀ + r ∧
    ∀ a ∈ A₀, ∀ b ∈ B₀, a ⬝ᵥ M *ᵥ b = 0

theorem Near.symm {M : Matrix (Fin s) (Fin s) ℚ} (hM : Mᵀ = M) {A B : Vec s} {r : ℝ} (h : Near M A B r) :
    Near M B A r := by
  obtain ⟨A₀, a, B₀, b, h1, h2⟩ := h
  refine ⟨B₀, b, A₀, a, by linarith, fun x hx y hy => ?_⟩
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hM]; exact h2 y hy x hx

theorem Near.rank_le {U : Board s} {f g : Frame s} {r : ℝ} (h : Near (rational U) (space f) (space g) r) :
    ((prod f g U).rank : ℝ) ≤ r := by
  obtain ⟨A₀, a, B₀, b, h1, h2⟩ := h
  obtain ⟨P₁, p1, p2⟩ := basis_matrix A₀ _ rfl
  obtain ⟨P₂, p3, p4⟩ := basis_matrix B₀ _ rfl
  obtain ⟨F₁, -, f2⟩ := basis_matrix (space f) _ rfl
  obtain ⟨F₂, -, f4⟩ := basis_matrix (space g) _ rfl
  have o : P₁ᵀ * rational U * P₂ = 0 := by
    ext i j
    have i1 : (fun k => P₁ k i) ∈ A₀ := by
      rw [← p2]; exact ⟨Pi.single i 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    have i2 : (fun k => P₂ k j) ∈ B₀ := by
      rw [← p4]; exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
    rw [Matrix.mul_assoc]
    exact h2 _ i1 _ i2
  have cr := cross_rank (rational U) F₁ F₂ P₁ P₂ (factor_through F₁ P₁ (by rw [p2, f2]; exact a))
    (factor_through F₂ P₂ (by rw [p4, f4]; exact b)) o
  rw [p1, p3] at cr
  obtain ⟨G₁, g1⟩ := factor_through F₁ (mat f) (by rw [f2]; exact le_rfl)
  obtain ⟨G₂, g2⟩ := factor_through F₂ (mat g) (by rw [f4]; exact le_rfl)
  have e1 : prod f g U = G₁ᵀ * (F₁ᵀ * rational U * F₂) * G₂ := by
    rw [prod, g1, g2, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have : (prod f g U).rank ≤ (F₁ᵀ * rational U * F₂).rank := by
    rw [e1]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have t1 : ((prod f g U).rank : ℝ) + finrank ℚ A₀ + finrank ℚ B₀ ≤ finrank ℚ (space f) + finrank ℚ (space g) := by
    exact_mod_cast (by omega : (prod f g U).rank + finrank ℚ A₀ + finrank ℚ B₀ ≤ _)
  linarith

theorem Near.self {M : Matrix (Fin s) (Fin s) ℚ} {A B : Vec s} {r : ℝ} (h : Near M A B r) :
    Near M A A (r + finrank ℚ A - finrank ℚ (A ⊓ B : Vec s)) := by
  obtain ⟨A₀, a, B₀, b, h1, h2⟩ := h
  refine ⟨A₀, a, B₀ ⊓ (A ⊓ B), inf_le_right.trans inf_le_left, ?_, fun x hx y hy => h2 x hx y hy.1⟩
  have := inf_dim b (inf_le_right : A ⊓ B ≤ B)
  have : (finrank ℚ B₀ : ℝ) + finrank ℚ (A ⊓ B : Vec s) ≤ finrank ℚ (B₀ ⊓ (A ⊓ B) : Vec s) + finrank ℚ B := by
    exact_mod_cast this
  linarith

theorem mat_inj {f : Frame s} {y y' : Fin s → ℚ} (h : pr f *ᵥ y = y) (h' : pr f *ᵥ y' = y')
    (e : mat f *ᵥ y = mat f *ᵥ y') : y = y' := by
  have := congrArg (fun v => pr f *ᵥ v) e
  simp only [mulVec_mulVec, pr_mul_mat, h, h'] at this
  exact this

theorem mem_pr {f : Frame s} {y : Fin s → ℚ} : y ∈ LinearMap.range (pr f).mulVecLin ↔ pr f *ᵥ y = y := by
  constructor
  · rintro ⟨x, rfl⟩; rw [mulVecLin_apply, mulVec_mulVec, pr_mul_pr]
  · intro h; exact ⟨y, h⟩

/-- The projection of a set of words to a frame nearly orthogonal to its differences. -/
theorem project_card (f : Frame s) (P : Finset (Cube s)) :
    ∃ m : ℕ, (P.image fun x => (mat f)ᵀ *ᵥ value x).card ≤ 4^m ∧
      m + finrank ℚ (space f ⊓ perp (diffs P) : Vec s) ≤ (inside f).card := by
  let D : Vec s := (diffs P).map (mat f)ᵀ.mulVecLin
  let R : Vec s := LinearMap.range (pr f).mulVecLin
  let Y : Vec s := R ⊓ (perp (diffs P)).comap (mat f).mulVecLin
  have hDR : D ≤ R := by
    rintro _ ⟨x, -, rfl⟩
    rw [mem_pr, mulVecLin_apply, mulVec_mulVec]
    congr 1
    rw [← pr_transpose, ← transpose_mul, mat_mul_pr]
  have dj : D ⊓ Y = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨⟨x, hx, rfl⟩, hv⟩
    have := mem_perp.1 (Submodule.mem_comap.1 (Submodule.mem_inf.1 hv).2) x hx
    refine dotProduct_self_eq_zero.1 ?_
    rw [mulVecLin_apply] at this
    conv_lhs => rw [mulVecLin_apply, dotProduct_comm]
    rw [mulVec_transpose, ← dotProduct_mulVec]
    conv_lhs => rw [dotProduct_comm]
    rw [mulVecLin_apply, mulVec_transpose] at this
    exact this
  have h1 : finrank ℚ D + finrank ℚ Y ≤ (inside f).card := by
    have a := Submodule.finrank_sup_add_finrank_inf_eq D Y
    have b : finrank ℚ (D ⊔ Y : Vec s) ≤ finrank ℚ R := Submodule.finrank_mono (sup_le hDR inf_le_left)
    rw [dj, finrank_bot] at a
    have : finrank ℚ R = (inside f).card := by rw [finrank_range_mulVecLin, pr_rank]
    omega
  have h2 : finrank ℚ (space f ⊓ perp (diffs P) : Vec s) ≤ finrank ℚ Y := by
    have : (space f ⊓ perp (diffs P) : Vec s) ≤ Y.map (mat f).mulVecLin := by
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      refine ⟨pr f *ᵥ x, ⟨mem_pr.2 (by rw [mulVec_mulVec, pr_mul_pr]), ?_⟩, ?_⟩
      · refine Submodule.mem_comap.2 ?_
        rw [mulVecLin_apply, mulVec_mulVec, mat_mul_pr]; exact hx
      · rw [mulVecLin_apply, mulVec_mulVec, mat_mul_pr]; rfl
    exact (Submodule.finrank_mono this).trans (Submodule.finrank_map_le _ _)
  obtain ⟨J, j1, j2⟩ := SymmBias.coord_select D
  refine ⟨finrank ℚ D, ?_, by omega⟩
  choose V v1 v2 using projection_mem f
  calc (P.image fun x => (mat f)ᵀ *ᵥ value x).card ≤ (Fintype.piFinset fun c : J => V c.1).card := by
        refine card_le_card_of_injOn (fun y (c : J) => y c.1) ?_ ?_
        · intro y hy
          obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
          exact mem_coe.2 (Fintype.mem_piFinset.2 fun c => v2 c.1 x)
        · intro y hy y' hy' h
          obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hy)
          obtain ⟨x', hx', rfl⟩ := mem_image.1 (mem_coe.1 hy')
          refine sub_eq_zero.1 (j2 _ ?_ fun i hi => ?_)
          · rw [← mulVec_sub]
            exact ⟨_, Submodule.subset_span ⟨x, hx, x', hx', rfl⟩, rfl⟩
          · exact sub_eq_zero.2 (congrFun h ⟨i, hi⟩)
    _ ≤ 4^J.card := by
        rw [Fintype.card_piFinset]
        refine (prod_le_prod' fun c _ => v1 c.1).trans ?_
        rw [prod_const, card_univ, Fintype.card_coe]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) j1

/-- A frame nearly orthogonal to a large set of words. -/
theorem frame_of_set (P : Finset (Cube s)) (hP : P.Nonempty) (w : ℝ) (hw : (2:ℝ)^w ≤ P.card) :
    ∃ f : Frame s, (inside f).card + finrank ℚ (diffs P) = s ∧
      ((inside f).card : ℝ) ≤ finrank ℚ (space f ⊓ perp (diffs P) : Vec s) + 46*(finrank ℚ (diffs P) - w) := by
  obtain ⟨J, j1, j2⟩ := SymmBias.coord_select (diffs P)
  set δ := J.card with hδ
  let e : Fin δ ≃ J := J.equivFin.symm
  let ρ : diffs P →ₗ[ℚ] (Fin δ → ℚ) := LinearMap.pi fun k => (LinearMap.proj (e k).1).comp (diffs P).subtype
  have ρ0 : LinearMap.ker ρ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    refine Subtype.ext (j2 v.1 v.2 fun i hi => ?_)
    have := congrFun hv (e.symm ⟨i, hi⟩)
    simpa [ρ] using this
  have dδ : finrank ℚ (diffs P) = δ := by
    refine le_antisymm ?_ j1
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 ρ0)
    rwa [finrank_fin_fun] at this
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ρ ρ0
  let B : Matrix (Fin δ) (Fin s) ℚ := Matrix.of fun k i => (g (Pi.single k 1)).1 i
  have hB : ∀ v ∈ diffs P, (fun k => v (e k).1) ᵥ* B = v := by
    intro v hv
    have h1 : g (ρ ⟨v, hv⟩) = ⟨v, hv⟩ := LinearMap.congr_fun hg ⟨v, hv⟩
    rw [LinearMap.pi_apply_eq_sum_univ g] at h1
    have h2 := congrArg Subtype.val h1
    ext i
    have h3 := congrFun h2 i
    rw [Submodule.coe_sum, Finset.sum_apply] at h3
    rw [vecMul, dotProduct]
    refine Eq.trans (sum_congr rfl fun k _ => ?_) h3
    have : (fun j => if k = j then (1:ℚ) else 0) = Pi.single k 1 := by
      ext j; rw [Pi.single_apply]; simp only [eq_comm]
    rw [this]; rfl
  obtain ⟨x₀, hx₀⟩ := hP
  let b : Fin s → ℚ := value x₀ - (fun k => value x₀ (e k).1) ᵥ* B
  have w0 : w ≤ δ := by
    have h1 := card_le_diffs P
    rw [dδ] at h1
    have : (2:ℝ)^w ≤ (2:ℝ)^(δ:ℝ) := hw.trans (by rw [Real.rpow_natCast]; exact_mod_cast h1)
    exact (Real.rpow_le_rpow_left_iff one_lt_two).1 this
  have hgood : (2:ℝ)^((δ:ℝ)-(δ-w)) ≤ (SymmBlock.good B b).card := by
    rw [sub_sub_cancel]
    refine hw.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun x k => x (e k).1) ?_ ?_))
    · intro x hx
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i => ?_⟩)
      have h1 := hB _ (Submodule.subset_span ⟨x, hx, x₀, hx₀, rfl⟩)
      have h2 : SymmBlock.val (fun k => x (e k).1) ᵥ* B + b = value x := by
        have : SymmBlock.val (fun k => x (e k).1) = fun k => value x (e k).1 := rfl
        rw [this]
        have h3 : (fun k => (value x - value x₀) (e k).1) =
            (fun k => value x (e k).1) - fun k => value x₀ (e k).1 := rfl
        rw [h3, sub_vecMul] at h1
        change _ + (value x₀ - _) = _
        rw [add_sub_left_comm, h1]; abel
      rw [h2]; exact value_mem x i
    · intro x hx y hy hxy
      have h1 := j2 _ (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩) fun i hi => by
        have := congrFun hxy (e.symm ⟨i, hi⟩)
        simp only [Equiv.apply_symm_apply] at this
        simp only [Pi.sub_apply, value, this, sub_self]
      have h2 := sub_eq_zero.1 h1
      funext i
      have := congrFun h2 i
      simp only [value] at this
      cases ha : x i <;> cases hb : y i <;> simp_all
  obtain ⟨P₀, ⟨s1, s2⟩, hr⟩ := SymmBlock.affine_map (by linarith) B b hgood
  -- the frame
  have ch : ∀ i, ∃ q : Fin s × Fin 3, (∀ k, P₀ k i ≠ 0 → q.1 = (e k).1 ∧ sg q.2 = - P₀ k i) ∧
      ((∀ k, P₀ k i = 0) → sg q.2 = 0) := by
    intro i
    by_cases h : ∃ k, P₀ k i ≠ 0
    · obtain ⟨k, hk⟩ := h
      have : ∃ a, sg a = - P₀ k i := by
        rcases s1 k i with h | h | h
        · exact absurd h hk
        · exact ⟨2, by rw [h]; rfl⟩
        · exact ⟨1, by rw [h]; simp [sg]⟩
      obtain ⟨a, ha⟩ := this
      refine ⟨((e k).1, a), fun k' hk' => ?_, fun h => absurd (h k) hk⟩
      rw [s2 k k' i hk hk'] at *
      exact ⟨rfl, ha⟩
    · push Not at h
      exact ⟨(i, 0), fun k hk => absurd (h k) hk, fun _ => rfl⟩
  choose q q1 q2 using ch
  let f : Frame s := (fun i => decide (i ∉ J), fun i => (q i).1, fun i => (q i).2)
  have fin : inside f = Jᶜ := by ext i; simp [inside, f]
  have cin : (inside f).card + δ = s := by
    rw [fin, card_compl, Fintype.card_fin]
    have := card_le_univ J; rw [Fintype.card_fin] at this; omega
  have eoff : ∀ k i, i ∉ J → off f (e k).1 i = - P₀ k i := by
    intro k i hi
    simp only [off, of_apply, f]
    by_cases h : P₀ k i = 0
    · rw [h, neg_zero]
      split_ifs with h1
      · by_cases h2 : ∀ k, P₀ k i = 0
        · exact q2 i h2
        · push Not at h2
          obtain ⟨k', hk'⟩ := h2
          have := h1.2.2.trans (q1 i k' hk').1
          have : k = k' := e.injective (Subtype.ext this)
          rw [this] at h; exact absurd h hk'
      · rfl
    · rw [if_pos ⟨by simpa using hi, by simp [(e k).2], (q1 i k h).1.symm⟩]
      exact (q1 i k h).2
  refine ⟨f, by rw [dδ]; exact cin, ?_⟩
  let R : Vec s := LinearMap.range (pr f).mulVecLin
  let Y : Vec s := R ⊓ LinearMap.ker (B - P₀).mulVecLin
  have key : ∀ v ∈ diffs P, ∀ y ∈ Y, v ⬝ᵥ mat f *ᵥ y = 0 := by
    intro v hv y hy
    have y1 := mem_pr.1 hy.1
    have y2 : (B - P₀) *ᵥ y = 0 := hy.2
    have ys : ∀ i ∈ J, y i = 0 := by
      intro i hi
      rw [← y1, pr, mulVec_diagonal]; simp [f, hi]
    have e1 : ∀ i, i ∉ J → (v ᵥ* mat f) i = v i - ∑ k, v (e k).1 * P₀ k i := by
      intro i hi
      have h1 : (v ᵥ* mat f) i = v i + ∑ r, v r * off f r i := by
        rw [mat, vecMul_add, Pi.add_apply, pr, vecMul_diagonal]
        congr 1
        simp [f, hi]
      rw [h1, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      have h2 : ∑ r, v r * off f r i = ∑ r ∈ J, v r * off f r i := by
        refine (sum_subset (subset_univ J) fun r _ hr => ?_).symm
        have : off f r i = 0 := by
          by_contra h
          have := (off_ne h).2.1
          simp [f, hr] at this
        rw [this, mul_zero]
      rw [h2, ← sum_coe_sort J, ← e.sum_comp]
      exact sum_congr rfl fun k _ => by rw [eoff k i hi, mul_neg]
    rw [dotProduct_mulVec]
    calc (v ᵥ* mat f) ⬝ᵥ y = ((fun k => v (e k).1) ᵥ* (B - P₀)) ⬝ᵥ y := by
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ J
          · rw [ys i hi, mul_zero, mul_zero]
          · rw [e1 i hi, vecMul_sub, hB v hv]; rfl
      _ = 0 := by rw [← dotProduct_mulVec, y2, dotProduct_zero]
  have d1 : finrank ℚ Y ≤ finrank ℚ (space f ⊓ perp (diffs P) : Vec s) := by
    let φ : Y →ₗ[ℚ] (space f ⊓ perp (diffs P) : Vec s) :=
      LinearMap.codRestrict _ ((mat f).mulVecLin.comp Y.subtype) fun y => ⟨⟨y.1, rfl⟩, mem_perp.2 fun v hv => by
        rw [dotProduct_comm]; exact key v hv y.1 y.2⟩
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun y y' h => ?_
    have := congrArg Subtype.val h
    exact Subtype.ext (mat_inj (mem_pr.1 y.2.1) (mem_pr.1 y'.2.1) this)
  have d2 := inf_dim (le_top : R ≤ ⊤) (le_top : LinearMap.ker (B - P₀).mulVecLin ≤ ⊤)
  have d3 := LinearMap.finrank_range_add_finrank_ker (B - P₀).mulVecLin
  have d4 : finrank ℚ R = (inside f).card := by rw [finrank_range_mulVecLin, pr_rank]
  rw [finrank_range_mulVecLin, finrank_fin_fun] at d3
  rw [finrank_top, finrank_fin_fun, d4] at d2
  have d5 : (inside f).card ≤ finrank ℚ Y + (B - P₀).rank := by
    change _ ≤ finrank ℚ (R ⊓ _ : Vec s) + _
    omega
  have d6 : ((inside f).card : ℝ) ≤ finrank ℚ (space f ⊓ perp (diffs P) : Vec s) + (B - P₀).rank := by
    exact_mod_cast d5.trans (Nat.add_le_add_right d1 _)
  rw [dδ]; linarith

end FiniteMath.SymmBlockRank
