module

public import Review.SymmNameCoreProof.Ranks

@[expose] public section

/-! # The projected flat of the core reduction -/

noncomputable section
namespace FiniteMath.SymmName
open Finset Module

variable {t m : ℕ}

theorem closed_pick (g : Fin m → Fin t) (W : AffineSubspace ℚ (Fin t → ℚ)) (hW : Closed W) :
    Closed (W.map (pick g).toAffineMap) := by
  have h1 : W.map (pick g).toAffineMap = affineSpan ℚ (pick g '' cubeSet W) := by
    conv_lhs => rw [← hW.2]
    rw [AffineSubspace.map_span]; rfl
  rw [h1]
  refine (closed_span _ (hW.1.image _) ?_).1
  rintro _ ⟨x, hx, rfl⟩ j
  exact hx.2 (g j)

theorem direction_pick (g : Fin m → Fin t) (W : AffineSubspace ℚ (Fin t → ℚ)) :
    (W.map (pick g).toAffineMap).direction = W.direction.map (pick g) := by
  rw [AffineSubspace.map_direction]; rfl

/-- Pulling a name back through the projection. -/
theorem cost_pick {g : Fin m → Fin t} (hg : Function.Injective g) {X : Finset (Fin t)}
    (hX : ∀ i, i ∈ X ↔ i ∉ Set.range g) (W : AffineSubspace ℚ (Fin t → ℚ))
    (S : Submodule ℚ (Fin m → ℚ)) :
    cost (S.comap (pick g)) W = cost S (W.map (pick g).toAffineMap) + 3 * vrank (cols W.direction) X := by
  set D := W.direction with hD
  have h1 := map_ker (pick g) (S.comap (pick g))
  have h2 := map_ker (pick g) (S.comap (pick g) ⊓ D)
  have h3 := dim_pick hX D
  have h4 := vrank_cols D X
  have e1 : (S.comap (pick g)).map (pick g) = S := Submodule.map_comap_eq_of_surjective (pick_surj hg) S
  have e2 : S.comap (pick g) ⊓ LinearMap.ker (pick g) = supp X := by
    rw [← ker_pick hX]
    refine inf_eq_right.2 fun x hx => ?_
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]; exact zero_mem _
  have e3 : (S.comap (pick g) ⊓ D).map (pick g) = S ⊓ D.map (pick g) := by
    ext y; constructor
    · rintro ⟨x, ⟨h, h'⟩, rfl⟩; exact ⟨h, x, h', rfl⟩
    · rintro ⟨h, x, h', rfl⟩; exact ⟨x, ⟨h, h'⟩, rfl⟩
  have e4 : S.comap (pick g) ⊓ D ⊓ LinearMap.ker (pick g) = D ⊓ supp X := by
    rw [inf_right_comm, e2, inf_comm]
  rw [e1, e2, finrank_supp] at h1
  rw [e3, e4] at h2
  unfold cost loss excess dim
  rw [direction_pick, ← hD]
  rify at h1 h2 h3 h4
  linarith

theorem nsmul_eq_mul_card {α : Type*} (s : Finset α) (c : ℕ) : ∑ _a ∈ s, c = s.card * c := by simp

/-- The number of cube points of `W` over one point of the projection. -/
theorem fibre_count (W : AffineSubspace ℚ (Fin t → ℚ)) {g : Fin m → Fin t} {X : Finset (Fin t)}
    (hX : ∀ i, i ∈ X ↔ i ∉ Set.range g) (l : ℕ) (hl : 0 < l)
    (hmin : ∀ J ⊆ X, 2*l * vrank (cols W.direction) X ≤ 2*l * vrank (cols W.direction) (X \ J) + J.card)
    (z : Fin m → ℚ) :
    (cubeSet W ∩ pick g ⁻¹' {z}).ncard * 2^(2*l*vrank (cols W.direction) X) ≤
      2^X.card * ((2*l).choose l)^(vrank (cols W.direction) X) := by
  classical
  set D := W.direction with hD
  let v : X → (Fin t → ℚ) ⧸ D := fun i => cols D i
  have hv : ∀ S : Finset X, vrank v S = vrank (cols D) (S.map (Function.Embedding.subtype _)) := by
    intro S
    have e : v '' (S : Set X) =
        cols D '' ((S.map (Function.Embedding.subtype _) : Finset (Fin t)) : Set (Fin t)) := by
      rw [coe_map, Set.image_image]; rfl
    unfold vrank; rw [e]
  have hu : vrank v univ = vrank (cols D) X := by
    rw [hv]; congr 1; ext; simp
  rcases (cubeSet W ∩ pick g ⁻¹' {z}).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0]; simp
  have hsum : ∀ x ∈ cubeSet W ∩ pick g ⁻¹' {z}, ∑ i : X, x i • v i = ∑ i : X, x₀ i • v i := by
    intro x hx
    have h1 : x - x₀ ∈ D := W.vsub_mem_direction hx.1.1 hx₀.1.1
    have h2 : ∑ i, (x - x₀) i • cols D i = 0 := by
      have : (0 : (Fin t → ℚ) ⧸ D) = D.mkQ (x - x₀) := by
        rw [eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h1
      rw [this]
      have e : x - x₀ = ∑ i, (x - x₀) i • Pi.single i (1:ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [e, map_sum]
      simp [cols]
    have h3 : ∑ i ∈ X, (x - x₀) i • cols D i = 0 := by
      rw [← h2]
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      rw [hX, not_not] at hi
      obtain ⟨j, rfl⟩ := hi
      have : x (g j) = x₀ (g j) := congrFun (hx.2.trans hx₀.2.symm) j
      simp [this]
    rw [← sum_coe_sort] at h3
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, sub_eq_zero] at h3
    exact h3
  have key := atom v l hl (by
    intro J
    rw [hu, hv]
    have := hmin (J.map (Function.Embedding.subtype _)) (by intro i; simp; tauto)
    rw [card_map] at this
    have e : Jᶜ.map (Function.Embedding.subtype _) = X \ J.map (Function.Embedding.subtype _) := by
      ext i
      simp only [mem_map, mem_compl, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right,
        exists_eq_right, mem_sdiff, not_exists]
      exact ⟨fun ⟨h, h'⟩ => ⟨h, fun _ => h'⟩, fun ⟨h, h'⟩ => ⟨h, h' h⟩⟩
    rw [e]; exact this) (∑ i : X, x₀ i • v i)
  rw [hu, Fintype.card_coe] at key
  refine le_trans (Nat.mul_le_mul_right _ ?_) key
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun x (i : X) => decide (x i = 1)) ?_ ?_ (Finset.finite_toSet _)
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← hsum x hx]
    refine sum_congr rfl fun i _ => ?_
    rcases hx.1.2 i with h | h <;> simp [h]
  · intro x hx y hy hxy
    funext i
    by_cases hi : i ∈ X
    · have := congrFun hxy ⟨i, hi⟩
      simp only [decide_eq_decide] at this
      rcases hx.1.2 i with h | h <;> rcases hy.1.2 i with h' | h' <;> simp_all
    · rw [hX, not_not] at hi
      obtain ⟨j, rfl⟩ := hi
      exact congrFun (hx.2.trans hy.2.symm) j

theorem binom_164 : 16 * (2*82).choose 82 < 2^(2*82) := by decide +kernel

theorem rate_pick (W : AffineSubspace ℚ (Fin t → ℚ)) (hW : Closed W) {g : Fin m → Fin t} {X : Finset (Fin t)}
    (hX : ∀ i, i ∈ X ↔ i ∉ Set.range g)
    (hmin : ∀ J ⊆ X, 164 * vrank (cols W.direction) X ≤ 164 * vrank (cols W.direction) (X \ J) + J.card) :
    rate W + 4 * vrank (cols W.direction) X ≤ rate (W.map (pick g).toAffineMap) + X.card ∧
    (0 < vrank (cols W.direction) X →
      rate W + 4 * vrank (cols W.direction) X < rate (W.map (pick g).toAffineMap) + X.card) := by
  classical
  set W₀ := W.map (pick g).toAffineMap with hW₀
  set h := vrank (cols W.direction) X with hh
  have hc := closed_pick g W hW
  have hbig : (cubeSet W).ncard * 2^(2*82*h) ≤ (cubeSet W₀).ncard * (2^X.card * ((2*82).choose 82)^h) := by
    have h1 : (cubeSet_finite W).toFinset.card = ∑ z ∈ (cubeSet_finite W₀).toFinset,
        ((cubeSet_finite W).toFinset.filter fun x => pick g x = z).card := by
      refine card_eq_sum_card_fiberwise fun x hx => ?_
      simp only [Set.Finite.coe_toFinset] at hx ⊢
      exact ⟨⟨x, hx.1, rfl⟩, fun j => hx.2 (g j)⟩
    rw [Set.ncard_eq_toFinset_card _ (cubeSet_finite W), h1, sum_mul,
      Set.ncard_eq_toFinset_card _ (cubeSet_finite W₀), ← nsmul_eq_mul_card]
    refine sum_le_sum fun z _ => ?_
    refine le_trans (le_of_eq ?_) (fibre_count W hX 82 (by norm_num) hmin z)
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp
  set C := (2*82).choose 82 with hC
  have hC0 : 0 < C := Nat.choose_pos (by norm_num)
  have hp : 0 < (cubeSet W).ncard := ncard_pos hW
  have hp0 : 0 < (cubeSet W₀).ncard := ncard_pos hc
  have a1 : (cubeSet W).ncard * 16^h * C^h ≤ (cubeSet W).ncard * 2^(2*82*h) := by
    rw [mul_assoc, ← mul_pow, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left binom_164.le _)
  have a2 : 0 < h → (cubeSet W).ncard * 16^h * C^h < (cubeSet W).ncard * 2^(2*82*h) := by
    intro h0
    rw [mul_assoc, ← mul_pow, pow_mul]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left binom_164 h0.ne') hp
  have b1 : (cubeSet W).ncard * 16^h ≤ (cubeSet W₀).ncard * 2^X.card := by
    refine Nat.le_of_mul_le_mul_right (c := C^h) ?_ (by positivity)
    rw [mul_assoc (cubeSet W₀).ncard]; exact a1.trans hbig
  have b2 : 0 < h → (cubeSet W).ncard * 16^h < (cubeSet W₀).ncard * 2^X.card := by
    intro h0
    refine Nat.lt_of_mul_lt_mul_right (a := C^h) ?_
    rw [mul_assoc (cubeSet W₀).ncard]; exact (a2 h0).trans_le hbig
  have hp' : (0:ℝ) < (cubeSet W).ncard := by exact_mod_cast hp
  have hp0' : (0:ℝ) < (cubeSet W₀).ncard := by exact_mod_cast hp0
  have e1 : rate W + 4 * h = Real.logb 2 ((cubeSet W).ncard * 16^h) := by
    rw [Real.logb_mul hp'.ne' (by positivity), Real.logb_pow, show (16:ℝ) = 2^(4:ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    unfold rate; push_cast; ring
  have e2 : rate W₀ + X.card = Real.logb 2 ((cubeSet W₀).ncard * 2^X.card) := by
    rw [Real.logb_mul hp0'.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    unfold rate; push_cast; ring
  rw [e1, e2]
  exact ⟨Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast b1),
    fun h0 => Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast b2 h0)⟩

/-- Relations project to dimension at least `|T|/164` on every coordinate set `T`. -/
def Core (W : AffineSubspace ℚ (Fin t → ℚ)) : Prop :=
  ∀ T : Finset (Fin t), T.card ≤ 164 * finrank ℚ ((perp W.direction).map (res T))

theorem core_mono {W' W : AffineSubspace ℚ (Fin t → ℚ)} (h : W' ≤ W) (hW : Core W) : Core W' := by
  intro T
  refine (hW T).trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono ?_))
  exact Submodule.map_mono (perp_anti (AffineSubspace.direction_le h))

theorem core_exists (W : AffineSubspace ℚ (Fin t → ℚ)) (hW : Closed W) :
    ∃ (Y : Finset (Fin t)) (h : ℕ),
      Core (W.map (pick (Y.orderEmbOfFin rfl)).toAffineMap) ∧
      finrank ℚ (perp W.direction) =
        finrank ℚ (perp (W.map (pick (Y.orderEmbOfFin rfl)).toAffineMap).direction) + h ∧
      deficiency (W.map (pick (Y.orderEmbOfFin rfl)).toAffineMap) + 3 * h ≤ deficiency W ∧
      (0 < h → deficiency (W.map (pick (Y.orderEmbOfFin rfl)).toAffineMap) + 3 * h < deficiency W) ∧
      ∀ S, cost (S.comap (pick (Y.orderEmbOfFin rfl))) W =
        cost S (W.map (pick (Y.orderEmbOfFin rfl)).toAffineMap) + 3 * h := by
  classical
  set R := vrank (cols W.direction) with hR
  obtain ⟨X, -, hmin⟩ := exists_min_image (univ : Finset (Finset (Fin t)))
    (fun X => 164 * (R X : ℤ) - X.card) ⟨∅, mem_univ _⟩
  let g : Fin Xᶜ.card → Fin t := Xᶜ.orderEmbOfFin rfl
  have hg : Function.Injective g := (Xᶜ.orderEmbOfFin rfl).injective
  have hX : ∀ i, i ∈ X ↔ i ∉ Set.range g := by
    intro i
    rw [show Set.range g = (Xᶜ : Finset (Fin t)) from range_orderEmbOfFin _ rfl]; simp
  have h3 := dim_pick hX W.direction
  have h1 := rate_pick W hW hX (by
    intro J hJ
    have := hmin (X \ J) (mem_univ _)
    have e := card_sdiff_add_card_eq_card hJ
    simp only [hR] at this
    omega)
  refine ⟨Xᶜ, R X, ?_, ?_, ?_, ?_, cost_pick hg hX W⟩
  · intro T
    change T.card ≤ 164 * finrank ℚ ((perp (W.map (pick g).toAffineMap).direction).map (res T))
    have h2 := rank_contract hg hX W.direction T
    have h4 := hmin (X ∪ T.image g) (mem_univ _)
    have e3 : (X ∪ T.image g).card = X.card + T.card := by
      rw [card_union_of_disjoint, card_image_of_injective _ hg]
      rw [disjoint_left]; intro i hi hi'
      obtain ⟨j, -, rfl⟩ := mem_image.1 hi'
      exact (hX _).1 hi ⟨j, rfl⟩
    rw [direction_pick]
    simp only [hR] at h4
    omega
  · change finrank ℚ (perp W.direction) = finrank ℚ (perp (W.map (pick g).toAffineMap).direction) + R X
    have a := finrank_perp W.direction
    have b := finrank_perp (W.direction.map (pick g))
    have c := card_compl X
    have d := card_le_univ X
    rw [direction_pick]
    simp only [Fintype.card_fin] at a b c d
    simp only [hR]
    omega
  · change deficiency (W.map (pick g).toAffineMap) + 3 * R X ≤ deficiency W
    have := h1.1
    unfold deficiency dim
    rw [direction_pick]
    rify at h3
    linarith
  · intro h0
    change deficiency (W.map (pick g).toAffineMap) + 3 * R X < deficiency W
    have := h1.2 h0
    unfold deficiency dim
    rw [direction_pick]
    rify at h3
    linarith

end FiniteMath.SymmName
