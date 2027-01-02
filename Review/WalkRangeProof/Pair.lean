module

public import Review.WalkRangeProof.Compare
public import Review.WalkRangeProof.Count
public import Review.WalkRangeProof.Induction

@[expose] public section

/-!
# A correlated pair from the reverse inequality

Apply the packing to all columns. If they contain three disjoint bases, the Fourier
comparison contradicts the reverse inequality. Otherwise it bounds the law of the signs
on the columns outside a subspace. The count of masks and the energy estimate then
force two signs with a large conditional correlation.
-/

noncomputable section
namespace LazyWalk.Range

open Finset Matrix Submodule
open scoped Classical

variable {I N : Type} [Fintype I] {k : ℕ} {A : Matrix N I ℚ} {a : I → Fin k → ℤ}

/-- The integral columns a satisfy the same integer relations as the columns of A. -/
def SameRelations (A : Matrix N I ℚ) (a : I → Fin k → ℤ) : Prop :=
  ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0

lemma SameRelations.sub {J : Type} [Fintype J] (h : SameRelations A a) (u : J → I)
    (hu : Function.Injective u) : SameRelations (A.submatrix id u) (a ∘ u) := by
  intro c
  let C := Function.extend u c 0
  have compress {V : Type} [AddCommGroup V] (v : I → V) :
      ∑ j, c j • v (u j) = ∑ i, C i • v i :=
    Fintype.sum_of_injective u hu _ _
      (by simp +contextual [C]) (by simp [C, hu.extend_apply])
  have h₁ : (A.submatrix id u).mulVec (fun i => (c i : ℚ)) = A.mulVec (fun i => (C i : ℚ)) := by
    rw [Matrix.mulVec_eq_sum, Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul, Int.cast_smul_eq_zsmul]
    exact compress A.col
  rw [h₁, ← h C]
  exact Iff.of_eq (congrArg (· = 0) (compress a))

omit [Fintype I] in
private lemma image_prod {J : Type} [Fintype J] (u : J → I) (hu : Function.Injective u)
    (f : I → ℝ) : ∏ j, f (u j) = ∏ i ∈ univ.image u, f i :=
  (prod_image fun _ _ _ _ h => hu h).symm

/-- A fair atom of a set of columns is at most the integral of its upper factors. -/
lemma signMass_le_topInt {J : Type} [Fintype J] (h : SameRelations A a) (u : J → I)
    (hu : Function.Injective u) (b : N → ℚ) :
    signMass (A.submatrix id u) b ≤ topInt a (univ.image u) := by
  obtain ⟨s, hs⟩ := signMass_le_bitCount (A.submatrix id u) (a ∘ u) (h.sub u hu) b
  refine hs.trans ((bitCount_le (a ∘ u) s).trans_eq ?_)
  unfold topInt
  congr 1
  funext θ
  exact image_prod u hu fun i => top (tt (a i) θ)

lemma lazyMass_eq_lazyInt {J : Type} [Fintype J] (h : SameRelations A a) (u : J → I)
    (hu : Function.Injective u) (p : ℝ) :
    lazyMass p (A.submatrix id u) = lazyInt p a (univ.image u) := by
  rw [lazyMass_eq_return (A.submatrix id u) (a ∘ u) (h.sub u hu), returnMass_eq]
  unfold lazyInt
  congr 1
  funext θ
  exact image_prod u hu fun i => lz p (tt (a i) θ)

/-- Integral columns with the relations of A over the rationals and full rank. -/
lemma exists_columns [Fintype N] (A : Matrix N I ℚ) :
    ∃ a : I → Fin A.rank → ℤ, SameRelations A a ∧ span ℚ (Set.range (rat a)) = ⊤ := by
  obtain ⟨a, -, h⟩ := normalize_columns_rat A
  refine ⟨a, fun c => ?_, ?_⟩
  · rw [← h]
    simp only [funext_iff, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Int.cast_mul, ← Int.cast_sum, Int.cast_eq_zero]
  · let V : Matrix (Fin A.rank) I ℚ := Matrix.of fun j i => (a i j : ℚ)
    have hker : LinearMap.ker V.mulVecLin = LinearMap.ker A.mulVecLin := by
      ext c
      rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        ← h c, Matrix.mulVec_eq_sum]
      simp only [op_smul_eq_smul]
      rfl
    have h₁ := V.mulVecLin.finrank_range_add_finrank_ker
    have h₂ := A.mulVecLin.finrank_range_add_finrank_ker
    rw [hker, V.finrank_range_mulVecLin] at h₁
    rw [A.finrank_range_mulVecLin] at h₂
    have hr : V.rank = A.rank := by omega
    refine eq_top_of_finrank_eq ?_
    change Module.finrank ℚ (span ℚ (Set.range V.col)) = _
    rw [V.finrank_span_range_col, hr, Module.finrank_pi, Fintype.card_fin]

lemma rk_univ {a : I → Fin k → ℤ} (h : span ℚ (Set.range (rat a)) = ⊤) :
    rk ℚ (rat a) univ = k := by
  unfold rk
  rw [coe_univ, Set.image_univ, h, finrank_top, Module.finrank_pi, Fintype.card_fin]

lemma signMass_lt_topInt {b : N → ℚ} (h : SameRelations A a)
    (ht : span ℚ (Set.range (rat a)) = ⊤) (hk : 0 < k) : signMass A b < topInt a univ := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hz
    have h₁ : span ℚ (Set.range (rat a)) ≤ ⊥ := by
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have : rat a i = 0 := by funext l; simp [rat, hz i]
      rw [this]; exact zero_mem _
    rw [ht] at h₁
    have h₂ := congrArg (fun W : Submodule ℚ (Fin k → ℚ) => Module.finrank ℚ W) (le_bot_iff.mp h₁)
    rw [finrank_top, finrank_bot, Module.finrank_pi, Fintype.card_fin] at h₂
    omega
  obtain ⟨s, hs⟩ := signMass_le_bitCount A a h b
  exact hs.trans_lt (bitCount_lt a s i hi)

/-- Numerical input: the factor s against the cost of a lazy pair. -/
structure Numbers (p s : ℝ) : Prop where
  one_step : s < 2 * (1 - 2 * p)
  threshold : 1 / mergeAlpha p - 1 ≤ 1
  gain : Real.log (s / (2 * (1 - 2 * p) ^ 3)) <
    Real.log 2 * ((1 - (1 / mergeAlpha p - 1) ^ 2) / 4)

variable [Fintype N] {p s : ℝ} {b : N → ℚ}

omit [Fintype I] in
/-- The reverse inequality forces a pair with a large conditional correlation. -/
theorem pair_of_full (hp : 0 < p) (hle : p ≤ 1 / 4) (hs : 0 < s) (hnum : Numbers p s)
    (hfull : ∀ {I : Type} {n : ℕ} (a : I → Fin n → ℤ) (J : Finset I), Full ℚ (rat a) J →
      s ^ rk ℚ (rat a) J * topInt a J ≤ lazyInt p a J) : HasPair p s b := by
  intro I _ A hr hm hrev
  by_contra! hc
  set ρ := 1 / mergeAlpha p - 1 with hρdef
  have hq : 0 < 1 - 2 * p := by linarith
  have hρ : 0 ≤ ρ := by
    have ha := mergeAlpha_pos p
    rw [hρdef, sub_nonneg, le_div_iff₀ ha, one_mul]
    unfold mergeAlpha
    nlinarith
  obtain ⟨a, hrel, htop⟩ := exists_columns A
  have hrk := rk_univ htop
  have hZ : lazyMass p A = lazyInt p a univ := by
    have h := lazyMass_eq_lazyInt hrel id Function.injective_id p
    rwa [image_id, Matrix.submatrix_id_id] at h
  obtain ⟨E, U, hE, hEU, hout, hUle⟩ := exists_packing (K := ℚ) (m := 3) (rat a) univ
  let H := univ.filter fun i => rat a i ∈ U
  have hHle : span ℚ (rat a '' (H : Set I)) ≤ U := by
    refine span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (mem_filter.mp hi).2
  have hEin (c : Fin 3) : span ℚ (rat a '' (((E c).filter fun i => rat a i ∈ U : Finset I) :
      Set I)) = U := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact (mem_filter.mp hi).2
    · refine (hEU c).trans (span_mono (Set.image_mono ?_))
      intro i hi
      exact mem_filter.mpr hi
  have hHU : span ℚ (rat a '' (H : Set I)) = U := by
    refine le_antisymm hHle ((hEin 0).symm.le.trans (span_mono (Set.image_mono ?_)))
    exact coe_subset.mpr (filter_subset_filter _ (subset_univ _))
  have hHfull : Full ℚ (rat a) H := by
    refine ⟨fun c => (E c).filter fun i => rat a i ∈ U,
      ⟨fun c => filter_subset_filter _ (subset_univ _), fun c d h =>
        (hE.disj c d h).mono (filter_subset _ _) (filter_subset _ _), fun c =>
        (hE.indep c).mono (coe_subset.mpr (filter_subset _ _))⟩, fun c => ?_⟩
    rw [hHU, hEin c]
  have hF := hfull a H hHfull
  -- the outside columns, listed first
  let O := {i : I // rat a i ∉ U}
  let N₀ := Fintype.card O
  let m₀ := Fintype.card {i : I // ¬ rat a i ∉ U}
  let e : Exact.Split I N₀ 0 m₀ :=
    (Equiv.sumCongr (Fintype.equivFin O).symm ((Equiv.emptySum (Fin 0) (Fin m₀)).trans
      (Fintype.equivFin {i : I // ¬ rat a i ∉ U}).symm)).trans
      (Equiv.sumCompl fun i => rat a i ∉ U)
  have hidx (j : Exact.Visible N₀ 0) : rat a (Exact.index e j) ∉ U := by
    rcases j with j | j
    · exact ((Fintype.equivFin O).symm j).2
    · exact j.elim0
  have hrest (j : Fin m₀) : rat a (Exact.rest e j) ∈ U :=
    not_not.mp ((Fintype.equivFin {i : I // ¬ rat a i ∉ U}).symm j).2
  have hrestinj : Function.Injective (Exact.rest e) :=
    e.injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  have himage : univ.image (Exact.rest e) = H := by
    ext i
    simp only [mem_image, mem_univ, true_and, H, mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact hrest j
    · intro hi
      obtain ⟨j, rfl⟩ := e.surjective i
      rcases j with j | j | j
      · exact absurd hi (hidx (.inl j))
      · exact j.elim0
      · exact ⟨j, rfl⟩
  have hcardH : N₀ + H.card = Fintype.card I := by
    have h₁ : H.card = m₀ := by
      rw [← himage, card_image_of_injective _ hrestinj, card_univ, Fintype.card_fin]
    rw [h₁, ← Fintype.card_congr e]
    simp
  have hsub : (univ \ H).card = N₀ := by
    rw [card_univ_sdiff]; omega
  have hlow := lazyInt_subset hp.le hle a (subset_univ H)
  rw [hsub] at hlow
  -- coordinates on the quotient
  obtain ⟨t, L, ht, hker⟩ := Exact.quotient_coordinates (V := Fin A.rank → ℚ) (H := ⊤)
    (U := U) le_top
  rw [top_inf_eq] at hker
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at ht
  have hrkH : rk ℚ (rat a) H = Module.finrank ℚ U := by unfold rk; rw [hHU]
  let D : Matrix (Fin t) (Exact.Visible N₀ 0) ℚ :=
    Matrix.of fun i j => L (rat a (Exact.index e j)) i
  have hDcol : D.col = L ∘ rat a ∘ Exact.index e := rfl
  have hDtop : span ℚ (Set.range D.col) = ⊤ := by
    have h₁ : LinearMap.range L = ⊤ := by
      refine eq_top_of_finrank_eq ?_
      have h₂ := L.finrank_range_add_finrank_ker
      rw [hker, Module.finrank_pi, Fintype.card_fin] at h₂
      rw [Module.finrank_pi, Fintype.card_fin]
      omega
    refine top_unique ?_
    rw [← h₁, LinearMap.range_eq_map, ← htop, Submodule.map_span]
    refine span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    rcases j with j | j | j
    · exact subset_span ⟨.inl j, rfl⟩
    · exact j.elim0
    · have h₂ : L (rat a (Exact.rest e j)) = 0 := by
        rw [← LinearMap.mem_ker, hker]
        exact hrest j
      change L (rat a (Exact.rest e j)) ∈ _
      rw [h₂]
      exact zero_mem _
  let S : Fin 3 → Finset (Exact.Visible N₀ 0) := fun c => univ.filter fun j => Exact.index e j ∈ E c
  have hS (c : Fin 3) : LinearIndepOn ℚ D.col (S c : Set (Exact.Visible N₀ 0)) := by
    have h₁ : LinearIndepOn ℚ (rat a) (((E c).filter fun i => rat a i ∉ U : Finset I) : Set I) :=
      (hE.indep c).mono (coe_subset.mpr (filter_subset _ _))
    have h₂ : Disjoint (span ℚ (rat a '' (((E c).filter fun i => rat a i ∉ U : Finset I) :
        Set I))) (LinearMap.ker L) := by
      refine Disjoint.mono_right (hker.le.trans (hEin c).symm.le) ?_
      have h₃ := (hE.indep c).linearIndependent.disjoint_span_image
        (s := {i | rat a i ∉ U}) (t := {i | rat a i ∈ U})
        (Set.disjoint_left.mpr fun i h h' => h h')
      refine h₃.mono (span_mono ?_) (span_mono ?_)
      · rintro _ ⟨i, hi, rfl⟩
        obtain ⟨h4, h5⟩ := mem_filter.mp hi
        exact ⟨⟨i, h4⟩, h5, rfl⟩
      · rintro _ ⟨i, hi, rfl⟩
        obtain ⟨h4, h5⟩ := mem_filter.mp hi
        exact ⟨⟨i, h4⟩, h5, rfl⟩
    have h₃ := h₁.map_injOn L (LinearMap.injOn_of_disjoint_ker le_rfl h₂)
    rw [hDcol]
    refine (LinearIndepOn.comp_of_image (v := L ∘ rat a) (f := Exact.index e) ?_
      (Exact.index_inj e).injOn)
    refine h₃.mono ?_
    rintro _ ⟨j, hj, rfl⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2, hidx j⟩
  have hcov (j) : ∃ c, j ∈ S c := by
    by_contra! h
    refine hidx j (hout _ (mem_univ _) fun c hc => h c ?_)
    exact mem_filter.mpr ⟨mem_univ _, hc⟩
  have hcardV : Fintype.card (Exact.Visible N₀ 0) = N₀ := by simp [Exact.Visible]
  have hNge : t ≤ N₀ := by
    have h₁ := D.rank_le_card_width
    rwa [← D.finrank_span_range_col, hDtop, finrank_top, Module.finrank_pi, Fintype.card_fin,
      hcardV] at h₁
  have hNle : N₀ ≤ 3 * t := by
    have h₁ (c) : (S c).card ≤ t := by
      have h₂ := (hS c).linearIndependent.fintype_card_le_finrank
      rw [Module.finrank_pi, Fintype.card_fin] at h₂
      refine le_of_eq_of_le ?_ h₂
      rw [← Set.toFinset_card, toFinset_coe]
    have h₂ : (univ : Finset (Exact.Visible N₀ 0)) ⊆ univ.biUnion S := fun j _ => by
      obtain ⟨c, hc⟩ := hcov j
      exact mem_biUnion.mpr ⟨c, mem_univ c, hc⟩
    have h₃ := (card_le_card h₂).trans card_biUnion_le
    rw [card_univ, hcardV] at h₃
    have h₄ : ∑ c, (S c).card ≤ ∑ _c : Fin 3, t := sum_le_sum fun c _ => h₁ c
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h₄
    omega
  -- all columns inside: the Fourier comparison is strict
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · have hH : H = univ := by
      refine eq_univ_of_card H ?_
      omega
    rw [hH, hrk] at hF
    have h₁ : s ^ A.rank * signMass A b < s ^ A.rank * topInt a univ :=
      mul_lt_mul_of_pos_left (signMass_lt_topInt hrel htop hr) (by positivity)
    rw [hZ] at hrev
    linarith
  obtain ⟨h, hh⟩ := Nat.exists_eq_add_of_le hNge
  let Q := (s / 2) ^ t / (1 - 2 * p) ^ N₀
  have hQ : 0 < Q := by positivity
  have hatom (w : Exact.Visible N₀ 0 → Bit) : Exact.law A b e w ≤ Q / 2 ^ h := by
    rw [Exact.law_eq_residual]
    have h₁ : signMass (Exact.residual A e) (Exact.remainingTarget A b e w) ≤ topInt a H := by
      rw [← himage]
      exact signMass_le_topInt hrel (Exact.rest e) hrestinj _
    have h₂ : s ^ rk ℚ (rat a) H * topInt a H * (1 - 2 * p) ^ N₀ ≤ s ^ A.rank * signMass A b := by
      rw [← hZ] at hlow
      calc _ ≤ lazyInt p a H * (1 - 2 * p) ^ N₀ := mul_le_mul_of_nonneg_right hF (by positivity)
        _ = (1 - 2 * p) ^ N₀ * lazyInt p a H := mul_comm _ _
        _ ≤ _ := hlow.trans hrev
    have h₃ : A.rank = t + rk ℚ (rat a) H := by omega
    rw [(congrArg (s ^ ·) h₃).trans (pow_add s _ _)] at h₂
    have h₄ : topInt a H * (1 - 2 * p) ^ N₀ ≤ s ^ t * signMass A b := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hs (rk ℚ (rat a) H))
      calc _ = s ^ rk ℚ (rat a) H * topInt a H * (1 - 2 * p) ^ N₀ := by ring
        _ ≤ _ := h₂
        _ = _ := by ring
    have h₅ : Q / 2 ^ h = s ^ t / ((1 - 2 * p) ^ N₀ * 2 ^ N₀) := by
      simp only [Q]
      rw [div_pow, div_div, div_div]
      congr 1
      rw [show (2 : ℝ) ^ N₀ = 2 ^ t * 2 ^ h by rw [← pow_add, ← hh]]
      ring
    rw [h₅, div_le_div_iff₀ (by positivity) (by positivity), Nat.add_zero]
    calc _ ≤ topInt a H * ((1 - 2 * p) ^ N₀ * 2 ^ N₀) :=
          mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = topInt a H * (1 - 2 * p) ^ N₀ * 2 ^ N₀ := by ring
      _ ≤ s ^ t * signMass A b * 2 ^ N₀ := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = _ := by ring
  -- all visible patterns satisfy one projected system
  have haff : ∃ z : Fin t → ℚ, ∀ w, 0 < Exact.law A b e w →
      D *ᵥ (fun j => (sign (w j) : ℚ)) = z := by
    have hsum (x : I → Bit) : D *ᵥ (fun j => (sign ((x ∘ Exact.index e) j) : ℚ)) =
        L (∑ i, (sign (x i) : ℚ) • rat a i) := by
      rw [map_sum, ← e.sum_comp (fun i => L ((sign (x i) : ℚ) • rat a i)), Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      have h₁ : ∑ j : Fin m₀, L ((sign (x (e (.inr (.inr j)))) : ℚ) •
          rat a (e (.inr (.inr j)))) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        rw [map_smul, show L (rat a (e (.inr (.inr j)))) = 0 from by
          rw [← LinearMap.mem_ker, hker]; exact hrest j, smul_zero]
      rw [h₁, Matrix.mulVec_eq_sum, Fintype.sum_sum_type]
      simp only [univ_eq_empty, sum_empty, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, op_smul_eq_smul]
      rfl
    by_cases hx : ∃ x, Exact.hits A b x
    · obtain ⟨x₀, hx₀⟩ := hx
      refine ⟨L (∑ i, (sign (x₀ i) : ℚ) • rat a i), fun w hw => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Exact.law_supported A b e w hw
      rw [hsum]
      congr 1
      have h₁ : (∑ i, (sign (x i) - sign (x₀ i)) • a i) = 0 := by
        apply (hrel _).mpr
        have hd := sub_eq_zero.mpr (Eq.trans hx hx₀.symm)
        rw [← Matrix.mulVec_sub] at hd
        simpa only [Int.cast_sub, Pi.sub_def] using hd
      rw [← sub_eq_zero, ← sum_sub_distrib]
      funext l
      have h₂ := congrFun h₁ l
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h₂
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, rat,
        ← sub_mul]
      exact_mod_cast h₂
    · refine ⟨0, fun w hw => ?_⟩
      obtain ⟨x, hx', -⟩ := Exact.law_supported A b e w hw
      exact absurd ⟨x, hx'⟩ hx
  have hfin := atoms_lower (h := h) D S hS hcov hDtop (Exact.law A b e)
    (Exact.law_nonneg A b e) (Exact.law_sum_classical A b e hm) (hcardV.trans hh) hQ hatom haff
    hρ hnum.threshold (by
      intro i j hij
      rw [Exact.law_corr]
      exact hc _ _ ((Exact.index_inj e).ne hij))
  -- the two estimates contradict each other
  have hlogQ : Real.log Q = t * Real.log (s / (2 * (1 - 2 * p))) + h * -Real.log (1 - 2 * p) := by
    have h₁ : Q = (s / (2 * (1 - 2 * p))) ^ t * ((1 - 2 * p) ^ h)⁻¹ := by
      simp only [Q]
      rw [hh, pow_add, div_pow, div_pow, mul_pow]
      field_simp
    rw [h₁, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv, Real.log_pow]
    ring
  have hX : Real.log (s / (2 * (1 - 2 * p))) < 0 :=
    Real.log_neg (by positivity) ((div_lt_one (by positivity)).mpr hnum.one_step)
  have hg : Real.log (s / (2 * (1 - 2 * p) ^ 3)) =
      Real.log (s / (2 * (1 - 2 * p))) + 2 * -Real.log (1 - 2 * p) := by
    have h₁ : s / (2 * (1 - 2 * p) ^ 3) = s / (2 * (1 - 2 * p)) * ((1 - 2 * p) ^ 2)⁻¹ := by
      field_simp
    rw [h₁, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hgain := hnum.gain
  rw [hg] at hgain
  rw [hlogQ] at hfin
  set X := Real.log (s / (2 * (1 - 2 * p)))
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hhR : (h : ℝ) ≤ 2 * t := by
    have : h ≤ 2 * t := by omega
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · rw [h0] at hfin
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero] at hfin
    nlinarith
  · have hposR : (0 : ℝ) < h := by exact_mod_cast hpos
    have h₁ : 2 * (t * X) ≤ h * X := by nlinarith
    have h₂ := mul_lt_mul_of_pos_left hgain hposR
    have h₃ : (h : ℝ) * (Real.log 2 * ((1 - ρ ^ 2) / 4)) =
        Real.log 2 * ((1 - ρ ^ 2) * h / 4) := by ring
    linarith

end LazyWalk.Range
