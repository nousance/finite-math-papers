module

public import Review.SymmNameSharpProof.Count

@[expose] public section

/-! # The flat of pairs `(x, x + v)` and the cost of a name -/

noncomputable section
namespace FiniteMath.SymmName
open Module
open scoped Classical

variable {m : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

/-- The map `(x,y) ↦ y - x`. -/
def diffMap (m : ℕ) : (Fin (m+m) → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun p i := p (Fin.natAdd m i) - p (Fin.castAdd m i)
  map_add' p q := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c p := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The diagonal embedding. -/
def pairMap (m : ℕ) : ((Fin m → ℚ) × (Fin m → ℚ)) →ₗ[ℚ] (Fin (m+m) → ℚ) where
  toFun p := Fin.append p.1 (p.1 + p.2)
  map_add' p q := by
    ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simp; ring
  map_smul' c p := by
    ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simp; ring

theorem pairMap_inj (m : ℕ) : Function.Injective (pairMap m) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h1 : p.1 = 0 := by
    funext i; have := congrFun hp (Fin.castAdd m i); simpa [pairMap] using this
  have h2 : p.2 = 0 := by
    funext i; have := congrFun hp (Fin.natAdd m i); simpa [pairMap, h1] using this
  exact Prod.ext h1 h2

theorem diff_pair (p : (Fin m → ℚ) × (Fin m → ℚ)) : diffMap m (pairMap m p) = p.2 := by
  ext i; simp [diffMap, pairMap]

theorem pair_of (p : Fin (m+m) → ℚ) :
    pairMap m (fun i => p (Fin.castAdd m i), diffMap m p) = p := by
  ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [diffMap, pairMap]

/-- The direction of the flat. -/
def pairs (V : Submodule ℚ (Fin m → ℚ)) : Submodule ℚ (Fin (m+m) → ℚ) := V.comap (diffMap m)

theorem pairs_eq (V : Submodule ℚ (Fin m → ℚ)) :
    pairs V = (Submodule.prod ⊤ V).map (pairMap m) := by
  ext p
  constructor
  · intro h
    exact ⟨(fun i => p (Fin.castAdd m i), diffMap m p), ⟨trivial, h⟩, pair_of p⟩
  · rintro ⟨q, ⟨_, h⟩, rfl⟩
    change diffMap m _ ∈ V
    rw [diff_pair]; exact h

theorem finrank_pairs (V : Submodule ℚ (Fin m → ℚ)) : finrank ℚ (pairs V) = m + finrank ℚ V := by
  rw [pairs_eq, ← (Submodule.equivMapOfInjective (pairMap m) (pairMap_inj m) _).finrank_eq,
    (Submodule.prodEquiv ⊤ V).finrank_eq, Module.finrank_prod, finrank_top, finrank_fin_fun]

/-- Rank and nullity on a subspace. -/
theorem rank_ker (T : Submodule ℚ (Fin (m+m) → ℚ)) : finrank ℚ T =
    finrank ℚ (T ⊓ pairs ⊥ : Submodule ℚ (Fin (m+m) → ℚ)) + finrank ℚ (T.map (diffMap m)) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((diffMap m).domRestrict T)
  have h1 : LinearMap.range ((diffMap m).domRestrict T) = T.map (diffMap m) :=
    LinearMap.range_domRestrict _ _
  have h2 : (LinearMap.ker ((diffMap m).domRestrict T)).map T.subtype = T ⊓ pairs ⊥ := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, h, rfl⟩
      exact ⟨hy, h⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨x, h⟩, h', rfl⟩
  have h3 : finrank ℚ (LinearMap.ker ((diffMap m).domRestrict T)) =
      finrank ℚ (T ⊓ pairs ⊥ : Submodule ℚ (Fin (m+m) → ℚ)) := by
    rw [← h2]
    exact (Submodule.equivMapOfInjective _ T.injective_subtype _).finrank_eq
  rw [h1, h3] at h
  omega

theorem cost_lower (V : Submodule ℚ (Fin m → ℚ)) (W : AffineSubspace ℚ (Fin (m+m) → ℚ))
    (hW : W.direction = pairs V) (S : Submodule ℚ (Fin (m+m) → ℚ)) :
    (finrank ℚ V : ℝ) + 3 * finrank ℚ (S.map (diffMap m)) -
      4 * finrank ℚ (S.map (diffMap m) ⊓ V : Submodule ℚ (Fin m → ℚ)) ≤ cost S W := by
  have h1 := rank_ker S
  have h2 := rank_ker (S ⊓ pairs V)
  have h3 : S ⊓ pairs V ⊓ pairs ⊥ = S ⊓ pairs ⊥ := by
    have h0 : pairs (m := m) ⊥ ≤ pairs V := Submodule.comap_mono bot_le
    rw [inf_assoc, inf_eq_right.2 h0]
  have h4 : finrank ℚ ((S ⊓ pairs V).map (diffMap m)) ≤
      finrank ℚ (S.map (diffMap m) ⊓ V : Submodule ℚ (Fin m → ℚ)) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, ⟨hx, hv⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hv⟩
  have h5 : finrank ℚ (S ⊓ pairs ⊥ : Submodule ℚ (Fin (m+m) → ℚ)) ≤ m := by
    have := Submodule.finrank_mono (inf_le_right : S ⊓ pairs (m := m) ⊥ ≤ pairs ⊥)
    rw [finrank_pairs, finrank_bot] at this
    exact this
  rw [h3] at h2
  have h6 := finrank_pairs V
  unfold cost loss excess dim
  rw [hW]
  have e1 : (finrank ℚ S : ℝ) = finrank ℚ (S ⊓ pairs ⊥ : Submodule ℚ (Fin (m+m) → ℚ)) +
    finrank ℚ (S.map (diffMap m)) := by exact_mod_cast h1
  have e2 : (finrank ℚ (S ⊓ pairs V : Submodule ℚ (Fin (m+m) → ℚ)) : ℝ) =
    finrank ℚ (S ⊓ pairs ⊥ : Submodule ℚ (Fin (m+m) → ℚ)) +
    finrank ℚ ((S ⊓ pairs V).map (diffMap m)) := by exact_mod_cast h2
  have e4 : (finrank ℚ ((S ⊓ pairs V).map (diffMap m)) : ℝ) ≤
    finrank ℚ (S.map (diffMap m) ⊓ V : Submodule ℚ (Fin m → ℚ)) := by exact_mod_cast h4
  have e5 : (finrank ℚ (S ⊓ pairs ⊥ : Submodule ℚ (Fin (m+m) → ℚ)) : ℝ) ≤ m := by exact_mod_cast h5
  have e6 : (finrank ℚ (pairs V) : ℝ) = m + finrank ℚ V := by exact_mod_cast h6
  linarith

theorem direction_eq (V : Submodule ℚ (Fin m → ℚ)) (W : AffineSubspace ℚ (Fin (m+m) → ℚ))
    (hW : ∀ p, p ∈ W ↔ diffMap m p ∈ V) : W.direction = pairs V := by
  have : W = (pairs V).toAffineSubspace := by
    ext p; rw [hW]; rfl
  rw [this, Submodule.toAffineSubspace_direction]

/-- A Boolean word as a rational vector. -/
def word (b : Fin m → Bool) : Fin m → ℚ := fun i => if b i then 1 else 0

theorem pair_cube (x v : Fin m → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hv : ∀ i, x i + v i = 0 ∨ x i + v i = 1) :
    ∀ i, pairMap m (x, v) i = 0 ∨ pairMap m (x, v) i = 1 := by
  intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa [pairMap] using hx i
  · simpa [pairMap] using hv i

theorem flat_closed {k : ℕ} (ω : Fin k → Fin m → Bool) (W : AffineSubspace ℚ (Fin (m+m) → ℚ))
    (hW : ∀ p, p ∈ W ↔ diffMap m p ∈ Submodule.span ℚ (Set.range fun j => signs (ω j))) :
    Closed W := by
  set V := Submodule.span ℚ (Set.range fun j => signs (ω j))
  have h0 : (0 : Fin (m+m) → ℚ) ∈ cubeSet W := ⟨(hW 0).2 (by rw [map_zero]; exact V.zero_mem),
    fun i => Or.inl rfl⟩
  refine ⟨⟨0, h0⟩, le_antisymm (affineSpan_le_of_subset_coe fun _ h => h.1) fun p hp => ?_⟩
  set A := affineSpan ℚ (cubeSet W)
  have hA0 : (0 : Fin (m+m) → ℚ) ∈ A := subset_affineSpan ℚ _ h0
  have hin : ∀ x v : Fin m → ℚ, (∀ i, x i = 0 ∨ x i = 1) → (∀ i, x i + v i = 0 ∨ x i + v i = 1) →
      v ∈ V → pairMap m (x, v) ∈ A.direction := by
    intro x v hx hv hvV
    have h1 : pairMap m (x, v) ∈ cubeSet W :=
      ⟨(hW _).2 (by rw [diff_pair]; exact hvV), pair_cube x v hx hv⟩
    have := A.vsub_mem_direction (subset_affineSpan ℚ _ h1) hA0
    simpa using this
  have hdiag : ∀ x : Fin m → ℚ, pairMap m (x, 0) ∈ A.direction := by
    intro x
    have hx : (x, (0 : Fin m → ℚ)) = ∑ i, x i • (Pi.single i (1:ℚ), (0 : Fin m → ℚ)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; ext j; simp [Finset.sum_apply, Pi.single_apply]
      · rw [Prod.snd_sum]; simp
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (hin _ _ ?_ ?_ V.zero_mem)
    all_goals intro j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  have hver : ∀ v ∈ V, pairMap m (0, v) ∈ A.direction := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      have h1 := hin (word fun i => !(ω j i)) (signs (ω j)) (by intro i; cases h : ω j i <;> simp [word, h])
        (by intro i; cases h : ω j i <;> simp [word, signs, h]) (Submodule.subset_span ⟨j, rfl⟩)
      have h2 := A.direction.sub_mem h1 (hdiag (word fun i => !(ω j i)))
      rw [← map_sub] at h2
      simpa using h2
    | zero => rw [show ((0 : Fin m → ℚ), (0 : Fin m → ℚ)) = 0 from rfl, map_zero]; exact Submodule.zero_mem _
    | add v w _ _ hv hw =>
      have := A.direction.add_mem hv hw
      rw [← map_add] at this; simpa using this
    | smul c v _ hv =>
      have := A.direction.smul_mem c hv
      rw [← map_smul] at this; simpa using this
  have hpd : p ∈ A.direction := by
    rw [← pair_of p]
    have h1 := A.direction.add_mem (hdiag fun i => p (Fin.castAdd m i)) (hver _ ((hW p).1 hp))
    rw [← map_add] at h1
    simpa using h1
  have := AffineSubspace.vadd_mem_of_mem_direction hpd hA0
  simpa using this

theorem flat_deficiency (V : Submodule ℚ (Fin m → ℚ)) (W : AffineSubspace ℚ (Fin (m+m) → ℚ))
    (hW : ∀ p, p ∈ W ↔ diffMap m p ∈ V) : deficiency W ≤ finrank ℚ V := by
  have h1 : dim W = m + finrank ℚ V := by
    unfold dim; rw [direction_eq V W hW, finrank_pairs]
  have h2 : (m:ℝ) ≤ rate W := by
    let f : (Fin m → Bool) → (Fin (m+m) → ℚ) := fun b => pairMap m (word b, 0)
    have hf : Function.Injective f := by
      intro b b' h
      have h3 := congrArg Prod.fst (pairMap_inj m h)
      funext i
      have h4 := congrFun h3 i
      simp only [word] at h4
      cases h5 : b i <;> cases h6 : b' i <;> simp_all
    have hsub : Set.range f ⊆ cubeSet W := by
      rintro _ ⟨b, rfl⟩
      refine ⟨(hW _).2 (by rw [diff_pair]; exact V.zero_mem), pair_cube _ _ ?_ ?_⟩
      all_goals intro i; cases h : b i <;> simp [word, h]
    have hc : 2^m ≤ (cubeSet W).ncard := by
      refine le_trans (le_of_eq ?_) (Set.ncard_le_ncard hsub (cubeSet_finite W))
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]; simp
    unfold rate
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by positivity) hc)),
      Real.rpow_natCast]
    exact_mod_cast hc
  unfold deficiency
  rw [h1]; push_cast; linarith

end FiniteMath.SymmName
