module

public import Review.WalkRangeProof.Cap
public import Review.WalkRangeProof.Descent
public import Review.WalkRangeProof.Frame
public import Review.WalkRangeProof.Inversion
public import Review.WalkRangeProof.Packing
public import Review.WalkRangeProof.Paths

@[expose] public section

/-!
# The Fourier comparison

The integral of the upper factors over a set of columns with three disjoint bases is
compared with the integral of the lazy factors. Either some deletion destroys the three
bases, in which case independent blocks split off, or every deletion estimate holds and
bounds the projection entries. A path of factors then gives the comparison. For step
probabilities of at least one tenth the path works for every set of columns.
-/

noncomputable section
namespace LazyWalk.Range

open MeasureTheory Finset
open scoped Classical

variable {I : Type} {n : ℕ} {a : I → Fin n → ℤ}

/-- Every small or late projection entry has a path with the required inequalities. -/
theorem exists_path {a₀ l : ℝ} (h₀ : 8 / 25 ≤ a₀) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (h : l ≤ 4 / 5 * a₀ ∨ 7 / 10 ≤ a₀ ∧ l ≤ 19 / 20 * a₀ ∨ 4 / 5 ≤ a₀) :
    ∃ be be' κ : ℝ → ℝ, (∀ x : ℝ, 0 < x → HasDerivAt be (be' x) x) ∧
      ContinuousOn be' (Set.Ioi 0) ∧ be 1 = 1 / 8 ∧
      ∀ x, a₀ ≤ x → x ≤ 1 → 0 ≤ be x ∧ Slack x l (be x) (be' x) (κ x) ∧
        ∀ t, 0 ≤ t → t ≤ 1 → 0 < fac x (be x) t := by
  by_cases hb : 4 / 5 ≤ a₀ ∧ 19 / 25 < l
  · refine ⟨high l, highSlope l, highTurn l, ?_, ?_, high_one l, ?_⟩
    · intro x _
      have h₁ := ((hasDerivAt_id x).div_const 8).add (((hasDerivAt_id x).const_sub 1).mul
        (((hasDerivAt_id x).const_mul (29 / 50 : ℝ)).sub_const (23 / 25 * l)))
      refine h₁.congr_deriv ?_
      unfold highSlope
      simp only [id_eq]
      ring
    · unfold highSlope; fun_prop
    · intro x hx hx'
      have b := high_bounds (hb.1.trans hx) hx' (by linarith [hb.2]) hl'
      exact ⟨b.1, slack_high (hb.1.trans hx) hx' (by linarith [hb.2]) hl',
        fun t ht ht' => fac_pos (by linarith) hx' b.2 ht ht'⟩
  · have hreg (x : ℝ) (hx : a₀ ≤ x) :
        l ≤ 4 / 5 * x ∨ 7 / 10 ≤ x ∧ l ≤ 19 / 20 * x ∧ l ≤ 19 / 25 := by
      rcases h with h | ⟨h₁, h₂⟩ | h
      · exact Or.inl (by linarith)
      · refine Or.inr ⟨by linarith, by linarith, ?_⟩
        by_contra! hc
        exact hb ⟨by linarith, hc⟩
      · have : l ≤ 19 / 25 := by
          by_contra! hc
          exact hb ⟨h, hc⟩
        exact Or.inr ⟨by linarith, by linarith, this⟩
    refine ⟨low l, lowSlope l, lowTurn l, ?_, ?_, low_one l, ?_⟩
    · intro x hx
      have h₁ := ((hasDerivAt_id x).div_const 8).add (((hasDerivAt_id x).const_sub 1).mul
        ((((hasDerivAt_id x).div_const 50).add_const (9 * l / 20)).sub
          ((hasDerivAt_const x (7 * l ^ 2)).div ((hasDerivAt_id x).const_mul 8)
            (by simp only [id_eq]; positivity))))
      refine h₁.congr_deriv ?_
      unfold lowSlope
      simp only [id_eq, Pi.sub_apply, Pi.div_apply]
      field_simp
      ring
    · unfold lowSlope
      refine ContinuousOn.add (ContinuousOn.sub continuousOn_const (ContinuousOn.sub (by fun_prop)
        (ContinuousOn.div (by fun_prop) (by fun_prop) ?_))) (ContinuousOn.mul (by fun_prop)
          (ContinuousOn.add (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_))) <;>
      · intro x hx
        have : (0 : ℝ) < x := hx
        positivity
    · intro x hx hx'
      have b := low_bounds (h₀.trans hx) hx' hl ((hreg x hx).imp_right fun h => ⟨h.1, h.2.1⟩)
      exact ⟨b.1, slack_low (h₀.trans hx) hx' hl (hreg x hx),
        fun t ht ht' => fac_pos (by linarith) hx' b.2 ht ht'⟩

lemma projector_entry_bounds {ι : Type} [Fintype ι] {c : ι → Fin n → ℤ} {P : Matrix ι ι ℝ}
    {U : ι → Fin n → ℝ} {k : ℕ} (hP : RowSpace c P U k) (i : ι) : 0 ≤ P i i ∧ P i i ≤ 1 := by
  have h : P i i = ∑ j, P j i ^ 2 := by
    have h₁ := congrFun (congrFun hP.idem i) i
    rw [Matrix.mul_apply] at h₁
    rw [← h₁]
    refine sum_congr rfl fun j _ => ?_
    rw [show P i j = P j i from congrFun (congrFun hP.symm j) i, sq]
  have h₀ : 0 ≤ P i i := h ▸ sum_nonneg fun j _ => sq_nonneg _
  have h₁ : P i i ^ 2 ≤ P i i := by
    conv_rhs => rw [h]
    exact single_le_sum (f := fun j => P j i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact ⟨h₀, by nlinarith⟩

lemma range_restrict (J : Finset I) :
    Set.range (rat fun i : J => a i) = rat a '' (J : Set I) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

/-- The path estimate for a set of columns whose projection entries lie in the region. -/
theorem compare_of_entries (J : Finset I) {a₀ p : ℝ} (h₀ : 8 / 25 ≤ a₀) (h₁ : a₀ ≤ 1)
    (hp : 8 * p ≤ a₀)
    (hent : ∀ (P : Matrix J J ℝ) (U : J → Fin n → ℝ),
      RowSpace (fun i : J => a i) P U (rk ℚ (rat a) J) → ∀ i : J, P i i ≤ 4 / 5 * a₀ ∨
        7 / 10 ≤ a₀ ∧ P i i ≤ 19 / 20 * a₀ ∨ 4 / 5 ≤ a₀) :
    topInt a J ^ 2 ≤ a₀ ^ rk ℚ (rat a) J * lazyInt p a J ^ 2 := by
  obtain ⟨P, U, hP⟩ := exists_rowSpace fun i : J => a i
  rw [range_restrict] at hP
  change RowSpace _ P U (rk ℚ (rat a) J) at hP
  have hb := projector_entry_bounds hP
  choose be be' κ hd hc h1 hx using fun i : J =>
    exists_path h₀ (hb i).1 (hb i).2 (hent P U hP i)
  have h := path_compare hP (by linarith : 0 < a₀) h₁ hd hc (fun i x h h' => (hx i x h h').2.2)
    (fun i x h h' => (hx i x h h').2.1)
  have e₁ : (∫ θ : T n, ∏ i : J, fac 1 (be i 1) (tt (a i) θ)) = topInt a J := by
    unfold topInt
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [h1]
    exact prod_coe_sort J fun i => fac 1 (1 / 8) (tt (a i) θ)
  have e₂ : (∫ θ : T n, ∏ i : J, fac a₀ (be i a₀) (tt (a i) θ)) ≤ lazyInt p a J := by
    unfold lazyInt
    refine integral_mono (integrable_cont (continuous_finsetProd _ fun i _ => by
      unfold fac; fun_prop)) (integrable_cont (continuous_finsetProd _ fun i _ =>
        continuous_lz p (a i))) fun θ => ?_
    simp only
    rw [← prod_coe_sort J fun i => lz p (tt (a i) θ)]
    refine prod_le_prod₀ (fun i _ => ((hx i a₀ le_rfl h₁).2.2 _ (tt_nonneg _ _) (tt_le_one _ _)).le)
      fun i _ => ?_
    have ht := tt_nonneg (a i) θ
    have h₂ := mul_nonneg (hx i a₀ le_rfl h₁).1 (sq_nonneg (tt (a i) θ))
    unfold fac lz
    nlinarith
  have e₃ : 0 ≤ ∫ θ : T n, ∏ i : J, fac a₀ (be i a₀) (tt (a i) θ) :=
    integral_nonneg fun θ => prod_nonneg fun i _ =>
      ((hx i a₀ le_rfl h₁).2.2 _ (tt_nonneg _ _) (tt_le_one _ _)).le
  rw [e₁] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e₃ e₂ 2) (by positivity))

/-- From step probability 1/10 no condition on the columns is needed. -/
theorem compare_large (J : Finset I) {p : ℝ} (hp : 1 / 10 ≤ p) (hle : p ≤ 1 / 8) :
    topInt a J ^ 2 ≤ (8 * p) ^ rk ℚ (rat a) J * lazyInt p a J ^ 2 :=
  compare_of_entries J (by linarith) (by linarith) le_rfl fun _ _ _ _ =>
    Or.inr (Or.inr (by linarith))

lemma topInt_pos (J : Finset I) : 0 < topInt a J := by
  have hlow (θ : T n) : (3 / 8 : ℝ) ^ J.card ≤ ∏ i ∈ J, top (tt (a i) θ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => top_lower (tt_nonneg _ _) (tt_le_one _ _)
  have h₁ := integral_mono (integrable_const _) (integrable_cont
    (continuous_finsetProd J fun i _ => continuous_top (a i))) hlow
  rw [integral_const, probReal_univ, one_smul] at h₁
  exact lt_of_lt_of_le (by positivity) h₁

/-- Deletion estimates bound every projection entry. -/
theorem compare_of_deletions (J : Finset I) {a₀ p : ℝ} (h₀ : 8 / 25 ≤ a₀) (h₁ : a₀ ≤ 4 / 5)
    (hp : 8 * p ≤ a₀)
    (hdel : ∀ i ∈ J, topInt a (J.erase i) ≤ 4 / (4 - a₀) * topInt a J) :
    topInt a J ^ 2 ≤ a₀ ^ rk ℚ (rat a) J * lazyInt p a J ^ 2 := by
  refine compare_of_entries J h₀ (by linarith) hp fun P U hP i => ?_
  have hd : ∫ θ : T n, ∏ j ∈ univ.erase i, top (tt (a j) θ) ≤
      4 / (4 - a₀) * ∫ θ : T n, ∏ j : J, top (tt (a j) θ) := by
    have e₁ (θ : T n) : ∏ j : J, top (tt (a j) θ) = ∏ j ∈ J, top (tt (a j) θ) :=
      prod_coe_sort J fun i => top (tt (a i) θ)
    have e₂ (θ : T n) : ∏ j ∈ univ.erase i, top (tt (a (j : I)) θ) =
        ∏ j ∈ J.erase i, top (tt (a j) θ) := by
      have hn := (top_tt_pos (a i) θ).ne'
      apply mul_left_cancel₀ hn
      rw [mul_prod_erase univ (fun j : J => top (tt (a j) θ)) (mem_univ i), e₁,
        mul_prod_erase J (fun j => top (tt (a j) θ)) i.2]
    simp only [e₁, e₂]
    exact hdel i i.2
  rcases le_or_gt a₀ (7 / 10) with h | h
  · exact Or.inl (diagonal_cap hP i (by linarith) (by linarith) (by norm_num) (by norm_num)
      (capCert_low h₀ h) (by convert hd))
  · exact Or.inr (Or.inl ⟨h.le, diagonal_cap hP i (by linarith) (by linarith) (by norm_num)
      (by norm_num) (capCert_high h.le h₁) (by convert hd)⟩)

/-- The mean of the cube of an upper factor. -/
def cube : ℝ := 235785 / 524288

private def prim (t : ℝ) : ℝ :=
  288503 / 524288 - 104713 / 786432 * t - 6197 / 196608 * t ^ 2 + 285 / 32768 * t ^ 3 +
    31 / 12288 * t ^ 4 + 1 / 6144 * t ^ 5

/-- A column orthogonal to the rest, along some direction, contributes its own mean. -/
private lemma split_one {Φ : T n → ℝ} (hΦ : Continuous Φ) (e : Fin n → ℤ) (u : Fin n → ℝ)
    (he : pair e u = 1) (hu : ∀ θ z, Φ (θ + sh u z) = Φ θ) :
    ∫ θ, Φ θ * top (tt e θ) ^ 3 = cube * ∫ θ, Φ θ := by
  have ct : Continuous fun θ : T n => top (tt e θ) := continuous_top e
  have h := ibp (G := fun θ => Φ θ * (yy e θ * prim (tt e θ)))
    (G' := fun θ => Φ θ * (top (tt e θ) ^ 3 - cube)) (hΦ.mul (by unfold prim; fun_prop))
    (hΦ.mul ((ct.pow 3).sub continuous_const)) u ?_
  · have h₁ : (fun θ => Φ θ * (top (tt e θ) ^ 3 - cube)) =
        fun θ => Φ θ * top (tt e θ) ^ 3 - cube * Φ θ := by funext θ; ring
    have c₁ : Continuous fun θ => Φ θ * top (tt e θ) ^ 3 := hΦ.mul (ct.pow 3)
    have c₂ : Continuous fun θ => cube * Φ θ := continuous_const.mul hΦ
    rw [h₁, integral_minus c₁ c₂, integral_const_mul, sub_eq_zero] at h
    exact h
  · intro θ
    simp only [hu]
    have dt := tt_deriv e θ u
    have h0 : θ + sh u 0 = θ := by rw [sh_zero, add_zero]
    have dp : HasDerivAt (fun z => prim (tt e (θ + sh u z)))
        (2 * yy e θ * (-(104713 / 786432) - 2 * (6197 / 196608) * tt e θ +
          3 * (285 / 32768) * tt e θ ^ 2 + 4 * (31 / 12288) * tt e θ ^ 3 +
          5 * (1 / 6144) * tt e θ ^ 4)) 0 := by
      have d := ((((((dt.const_mul (104713 / 786432)).const_sub (288503 / 524288)).sub
        ((dt.pow 2).const_mul (6197 / 196608))).add ((dt.pow 3).const_mul (285 / 32768))).add
        ((dt.pow 4).const_mul (31 / 12288))).add ((dt.pow 5).const_mul (1 / 6144)))
      refine d.congr_deriv ?_
      simp only [h0, he]
      push_cast
      ring
    refine (((yy_deriv e θ u).mul dp).const_mul (Φ θ)).congr_deriv ?_
    simp only [h0, he]
    have hy := yy_sq e θ
    rw [top_eq]
    unfold cube prim
    linear_combination (2 * Φ θ * (-(104713 / 786432) - 2 * (6197 / 196608) * tt e θ +
          3 * (285 / 32768) * tt e θ ^ 2 + 4 * (31 / 12288) * tt e θ ^ 3 +
          5 * (1 / 6144) * tt e θ ^ 4)) * hy

private lemma tt_invariant (e : Fin n → ℤ) (u : Fin n → ℝ) (h : pair e u = 0) (θ : T n) (z : ℝ) :
    tt e (θ + sh u z) = tt e θ := by
  rw [tt_sh, h]
  simp

/-- A direction orthogonal to all given columns and pairing to one with another column. -/
private lemma exists_direction {d : I} {S : Finset I}
    (h : rat a d ∉ Submodule.span ℚ (rat a '' (S : Set I))) :
    ∃ u : Fin n → ℝ, pair (a d) u = 1 ∧ ∀ i ∈ S, pair (a i) u = 0 := by
  obtain ⟨f, hf, hS⟩ := Submodule.exists_le_ker_of_notMem h
  let u : Fin n → ℝ := fun l => ((f (Pi.single l 1) / f (rat a d) : ℚ) : ℝ)
  have hu (i : I) : pair (a i) u = ((f (rat a i) / f (rat a d) : ℚ) : ℝ) := by
    have h₁ : f (rat a i) = ∑ l, (a i l : ℚ) * f (Pi.single l 1) := by
      conv_lhs => rw [pi_eq_sum_univ' (rat a i), map_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    unfold pair u
    rw [h₁, sum_div]
    push_cast
    exact sum_congr rfl fun l _ => by ring
  refine ⟨u, by rw [hu, div_self hf, Rat.cast_one], fun i hi => ?_⟩
  have h₂ : f (rat a i) = 0 := hS (Submodule.subset_span ⟨i, hi, rfl⟩)
  rw [hu, h₂, zero_div, Rat.cast_zero]

private lemma split_block {H B : Finset I}
    (hB : ∀ d ∈ B, rat a d ∉ Submodule.span ℚ (rat a '' (H ∪ B.erase d : Finset I))) :
    ∫ θ : T n, (∏ i ∈ H, top (tt (a i) θ)) * (∏ i ∈ B, top (tt (a i) θ)) ^ 3 =
      cube ^ B.card * topInt a H := by
  have gen (S : Finset I) (hS : S ⊆ B) :
      ∫ θ : T n, (∏ i ∈ H, top (tt (a i) θ)) * (∏ i ∈ S, top (tt (a i) θ)) ^ 3 =
        cube ^ S.card * topInt a H := by
    induction S using Finset.induction_on with
    | empty => simp [topInt]
    | insert d S hdS ih =>
      have hdB := hS (mem_insert_self d S)
      obtain ⟨u, hu, hu'⟩ := exists_direction (hB d hdB)
      have hzero (i) (hi : i ∈ H ∪ S) (θ : T n) (z : ℝ) : tt (a i) (θ + sh u z) = tt (a i) θ := by
        refine tt_invariant _ _ (hu' i ?_) θ z
        rcases mem_union.mp hi with hi | hi
        · exact mem_union_left _ hi
        · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hdS (h ▸ hi),
            hS (mem_insert_of_mem hi)⟩)
      have h := split_one (Φ := fun θ => (∏ i ∈ H, top (tt (a i) θ)) *
        (∏ i ∈ S, top (tt (a i) θ)) ^ 3)
        ((continuous_finsetProd _ fun i _ => continuous_top (a i)).mul
          ((continuous_finsetProd _ fun i _ => continuous_top (a i)).pow 3)) (a d) u hu
        (fun θ z => by
          have e₁ : ∏ i ∈ H, top (tt (a i) (θ + sh u z)) = ∏ i ∈ H, top (tt (a i) θ) :=
            prod_congr rfl fun i hi => by rw [hzero i (mem_union_left _ hi) θ z]
          have e₂ : ∏ i ∈ S, top (tt (a i) (θ + sh u z)) = ∏ i ∈ S, top (tt (a i) θ) :=
            prod_congr rfl fun i hi => by rw [hzero i (mem_union_right _ hi) θ z]
          rw [e₁, e₂])
      rw [ih ((subset_insert _ _).trans hS)] at h
      rw [card_insert_of_notMem hdS, pow_succ', mul_assoc, ← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      simp only
      rw [prod_insert hdS]
      ring
  exact gen B subset_rfl

/-- Three blocks of independent columns split off at the cost of the third moment. -/
private lemma split_blocks {H : Finset I} {B : Fin 3 → Finset I} {r : ℕ}
    (hc : ∀ b, (B b).card = r) (hBB : ∀ b c, b ≠ c → Disjoint (B b) (B c))
    (hHB : ∀ b, Disjoint H (B b))
    (hB : ∀ b, ∀ d ∈ B b,
      rat a d ∉ Submodule.span ℚ (rat a '' (H ∪ (B b).erase d : Finset I))) :
    topInt a (H ∪ univ.biUnion B) ≤ cube ^ r * topInt a H := by
  let x := fun (b : Fin 3) (θ : T n) => ∏ i ∈ B b, top (tt (a i) θ)
  let y := fun θ : T n => ∏ i ∈ H, top (tt (a i) θ)
  have cx (b) : Continuous (x b) := continuous_finsetProd _ fun i _ => continuous_top (a i)
  have cy : Continuous y := continuous_finsetProd _ fun i _ => continuous_top (a i)
  have hpt (θ) : ∏ i ∈ H ∪ univ.biUnion B, top (tt (a i) θ) ≤
      (y θ * x 0 θ ^ 3 + y θ * x 1 θ ^ 3 + y θ * x 2 θ ^ 3) / 3 := by
    rw [prod_union ((disjoint_biUnion_right _ _ _).mpr fun b _ => hHB b),
      prod_biUnion fun b _ c _ hbc => hBB b c hbc, Fin.prod_univ_three]
    have hy : 0 ≤ y θ := prod_nonneg fun i _ => (top_tt_pos _ _).le
    have hx (b) : 0 ≤ x b θ := prod_nonneg fun i _ => (top_tt_pos _ _).le
    have h₁ : x 0 θ * x 1 θ * x 2 θ ≤ (x 0 θ ^ 3 + x 1 θ ^ 3 + x 2 θ ^ 3) / 3 := by
      have h₂ : 0 ≤ (x 0 θ + x 1 θ + x 2 θ) * ((x 0 θ - x 1 θ) ^ 2 + (x 1 θ - x 2 θ) ^ 2 +
          (x 2 θ - x 0 θ) ^ 2) :=
        mul_nonneg (add_nonneg (add_nonneg (hx 0) (hx 1)) (hx 2)) (by positivity)
      linarith
    calc _ ≤ y θ * ((x 0 θ ^ 3 + x 1 θ ^ 3 + x 2 θ ^ 3) / 3) := mul_le_mul_of_nonneg_left h₁ hy
      _ = _ := by ring
  have ci (b) : Integrable fun θ => y θ * x b θ ^ 3 := integrable_cont (cy.mul ((cx b).pow 3))
  have h := integral_mono (integrable_cont (continuous_finsetProd _ fun i _ =>
    continuous_top (a i))) ((((ci 0).add (ci 1)).add (ci 2)).div_const 3) hpt
  rw [integral_div] at h
  have hs := integral_add ((ci 0).add (ci 1)) (ci 2)
  have hs' := integral_add (ci 0) (ci 1)
  have hv (b) : ∫ θ, y θ * x b θ ^ 3 = cube ^ r * topInt a H := by
    rw [← hc b]
    exact split_block (hB b)
  simp only [Pi.add_apply] at hs hs' h
  rw [hs, hs', hv, hv, hv] at h
  refine h.trans_eq ?_
  ring

/-- The comparison for a set of columns with three disjoint bases. -/
theorem compare_full {p s a₀ : ℝ} (hp : 0 ≤ p) (h₀ : 8 / 25 ≤ a₀) (h₁ : a₀ ≤ 4 / 5)
    (hpa : 8 * p ≤ a₀) (hs : 0 < s) (hsa : s ^ 2 * a₀ = 1) (hm : s * cube ≤ (1 - 2 * p) ^ 3)
    (J : Finset I) (hJ : Full ℚ (rat a) J) :
    s ^ rk ℚ (rat a) J * topInt a J ≤ lazyInt p a J := by
  induction hN : J.card using Nat.strong_induction_on generalizing J with
  | _ N ih =>
  subst hN
  have hle : p ≤ 1 / 4 := by linarith
  have hq : 0 < 1 - 2 * p := by linarith
  have hcube : 0 < cube := by unfold cube; norm_num
  by_cases hdel : ∀ i ∈ J, Full ℚ (rat a) (J.erase i)
  · by_contra! hbad
    have hcmp := compare_of_deletions (a := a) J h₀ h₁ hpa fun i hi => by
      have h₂ := ih _ (card_erase_lt_of_mem hi) (J.erase i) (hdel i hi) rfl
      rw [hJ.rk_erase i] at h₂
      have h₃ := lazyInt_insert hp hle a (notMem_erase i J)
      rw [insert_erase hi] at h₃
      have h₄ : s ^ rk ℚ (rat a) J * ((1 - 2 * p) * topInt a (J.erase i)) ≤
          s ^ rk ℚ (rat a) J * topInt a J := by
        calc _ = (1 - 2 * p) * (s ^ rk ℚ (rat a) J * topInt a (J.erase i)) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left h₂ hq.le).trans (h₃.trans hbad.le)
      have h₅ := le_of_mul_le_mul_left h₄ (pow_pos hs _)
      have h₆ := topInt_pos (a := a) (J.erase i)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    have h₂ : (s ^ rk ℚ (rat a) J * topInt a J) ^ 2 ≤ lazyInt p a J ^ 2 := by
      calc _ = (s ^ 2) ^ rk ℚ (rat a) J * topInt a J ^ 2 := by ring
        _ ≤ (s ^ 2) ^ rk ℚ (rat a) J * (a₀ ^ rk ℚ (rat a) J * lazyInt p a J ^ 2) :=
          mul_le_mul_of_nonneg_left hcmp (by positivity)
        _ = (s ^ 2 * a₀) ^ rk ℚ (rat a) J * lazyInt p a J ^ 2 := by rw [mul_pow]; ring
        _ = _ := by rw [hsa, one_pow, one_mul]
    exact absurd ((le_abs_self _).trans (abs_le_of_sq_le_sq h₂ (lazyInt_nonneg hp hle a J)))
      (not_le.mpr hbad)
  · push Not at hdel
    obtain ⟨i₀, hi₀, hn⟩ := hdel
    obtain ⟨H, B, r, hH, hr, hrk, hc, hBB, hHB, hJeq, hB⟩ := tight hJ hn
    have hcard : (univ.biUnion B).card = 3 * r := by
      rw [card_biUnion fun b _ c _ hbc => hBB b c hbc]
      simp [hc]
    have hdis : Disjoint H (univ.biUnion B) := (disjoint_biUnion_right _ _ _).mpr fun b _ => hHB b
    have hJc : J.card = H.card + 3 * r := by rw [hJeq, card_union_of_disjoint hdis, hcard]
    have h₂ := ih H.card (by omega) H hH rfl
    have h₃ : topInt a J ≤ cube ^ r * topInt a H := by
      rw [hJeq]; exact split_blocks hc hBB hHB hB
    have h₄ : (1 - 2 * p) ^ (3 * r) * lazyInt p a H ≤ lazyInt p a J := by
      have h₅ := lazyInt_subset hp hle a (s := H) (t := J) (hJeq ▸ subset_union_left)
      rwa [show J \ H = univ.biUnion B by rw [hJeq, union_sdiff_cancel_left hdis], hcard] at h₅
    rw [← hrk]
    calc _ ≤ s ^ (rk ℚ (rat a) H + r) * (cube ^ r * topInt a H) :=
          mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = (s * cube) ^ r * (s ^ rk ℚ (rat a) H * topInt a H) := by rw [pow_add, mul_pow]; ring
      _ ≤ ((1 - 2 * p) ^ 3) ^ r * lazyInt p a H :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hm r) h₂
            (mul_nonneg (by positivity) (topInt_pos H).le) (by positivity)
      _ ≤ _ := by rw [← pow_mul]; exact h₄

end LazyWalk.Range
