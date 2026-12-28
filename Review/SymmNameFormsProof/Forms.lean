module

public import Review.SymmNameFormsProof.Values
public import Review.SymmNameFlatsProof.Defs

@[expose] public section

/-! # Counting forms on a spread set from one constant rectangle -/

noncomputable section
namespace FiniteMath.SymmForms
open Finset Module FiniteMath.SymmName

variable {d : ℕ}

theorem ncard_fintype {α : Type*} (s : Set α) [Fintype s] : s.ncard = Fintype.card s := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The affine forms with values in `T` on `Z`. -/
def forms (Z : Set (Fin d → ℝ)) (T : Finset ℝ) : Set ((Fin d → ℝ) →ᵃ[ℝ] ℝ) := {f | ∀ z ∈ Z, f z ∈ T}

theorem eq_of_eqOn {Z : Set (Fin d → ℝ)} (hZ : affineSpan ℝ Z = ⊤) {f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ}
    (h : ∀ z ∈ Z, f z = g z) : f = g := by
  have h1 : affineSpan ℝ Z ≤ (affineSpan ℝ {(0:ℝ)}).comap (f - g) :=
    affineSpan_le_of_subset_coe fun z hz => by
      have : (f - g) z = 0 := by rw [FunLike.coe_sub, Pi.sub_apply, h z hz, sub_self]
      change (f - g) z ∈ affineSpan ℝ {(0:ℝ)}
      rw [this]; exact subset_affineSpan ℝ _ rfl
  ext z
  have h2 : z ∈ affineSpan ℝ Z := by rw [hZ]; exact AffineSubspace.mem_top _ _ _
  have h3 := h1 h2
  have h4 : (f - g) z = 0 := (AffineSubspace.mem_affineSpan_singleton _ _).1 h3
  rw [FunLike.coe_sub, Pi.sub_apply] at h4
  exact sub_eq_zero.1 h4

theorem forms_finite {Z : Set (Fin d → ℝ)} (hf : Z.Finite) (hZ : affineSpan ℝ Z = ⊤) (T : Finset ℝ) :
    (forms Z T).Finite := by
  have := hf.to_subtype
  have : Finite (Z → T) := inferInstance
  let e : forms Z T → (Z → T) := fun f z => ⟨f.1 z, f.2 z z.2⟩
  have he : Function.Injective e := by
    intro f g h
    refine Subtype.ext (eq_of_eqOn hZ fun z hz => ?_)
    exact congrArg Subtype.val (congrFun h ⟨z, hz⟩)
  have := Finite.of_injective e he
  exact Set.toFinite _

theorem eval_fac {I J : Type} [Fintype I] [Fintype J] (z : I → Fin d → ℝ) (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    Fac (d+1) fun i j => f j (z i) := by
  classical
  refine ⟨Option (Fin d), inferInstance, fun i k => k.elim 1 (z i),
    fun k j => k.elim (f j 0) fun k => (f j).linear (Pi.single k 1), by simp, fun i j => ?_⟩
  dsimp only
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, one_mul]
  have h1 : f j (z i) = (f j).linear (z i) + f j 0 := by
    have := (f j).map_vadd 0 (z i)
    simpa using this
  have h2 : z i = ∑ k, z i k • (Pi.single k (1:ℝ) : Fin d → ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  rw [h1, add_comm]; congr 1
  conv_lhs => rw [h2, map_sum]
  simp

/-- The count from one constant rectangle. -/
theorem forms_card (K : ℝ) (hK : 0 < K) (Z : Set (Fin d → ℝ)) (hfin : Z.Finite) (hZ : affineSpan ℝ Z = ⊤)
    (hsp : Spread K Z) (T : Finset ℝ) (hT : T.Nonempty) (L : ℝ) (hL : 0 ≤ L) (A : Set (Fin d → ℝ)) (hAZ : A ⊆ Z)
    (hA : (Z.ncard : ℝ) ≤ 2^L * A.ncard) (S : Finset ((Fin d → ℝ) →ᵃ[ℝ] ℝ)) (hS : ∀ f ∈ S, ∀ z ∈ Z, f z ∈ T)
    (v : ℝ) (hv : ∀ z ∈ A, ∀ f ∈ S, f z = v) : (S.card : ℝ) ≤ (T.card : ℝ)^(K*L) := by
  classical
  have hZn : Z.Nonempty := by rw [← affineSpan_nonempty ℝ, hZ]; exact ⟨0, AffineSubspace.mem_top _ _ _⟩
  have hZ0 : (0:ℝ) < Z.ncard := by exact_mod_cast (Set.ncard_pos hfin).2 hZn
  have hAfin := hfin.subset hAZ
  have hAn : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl
    rw [Set.ncard_empty, Nat.cast_zero, mul_zero] at hA; linarith
  obtain ⟨a₀, ha₀⟩ := hAn
  set F := affineSpan ℝ A with hF
  set W := F.direction with hW
  have hWd : finrank ℝ W ≤ d := by simpa using Submodule.finrank_le W
  set e := d - finrank ℝ W with he
  have heL : (e:ℝ) ≤ K * L := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0]; push_cast; positivity
    have h1 := hsp F e (by
      rw [hZ, inf_top_eq, ← AffineSubspace.nonempty_iff_ne_bot]
      exact ⟨a₀, subset_affineSpan ℝ _ ha₀⟩) h0 (by
      rw [hZ, inf_top_eq]
      unfold dim
      rw [AffineSubspace.direction_top, finrank_top, finrank_fin_fun]
      change finrank ℝ W + e = d
      omega)
    have h2 : (A.ncard : ℝ) ≤ (Z ∩ F).ncard := by
      exact_mod_cast Set.ncard_le_ncard (Set.subset_inter hAZ (subset_affineSpan ℝ A))
        (hfin.subset Set.inter_subset_left)
    have h3 : (Z.ncard:ℝ) ≤ 2^(L + -(e:ℝ)/K) * Z.ncard := by
      rw [Real.rpow_add (by norm_num), mul_assoc]
      exact hA.trans (mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity))
    have h4 : (1:ℝ) ≤ 2^(L + -(e:ℝ)/K) := by
      by_contra h; push Not at h; nlinarith
    have h5 : 0 ≤ L + -(e:ℝ)/K := by
      by_contra h; push Not at h
      have := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) h
      linarith
    have h6 : (e:ℝ)/K ≤ L := by rw [neg_div] at h5; linarith
    rw [div_le_iff₀ hK] at h6; linarith
  -- evaluation of the linear parts at the points of `Z`
  have := hfin.fintype
  let en : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  let Ψ : W.dualAnnihilator →ₗ[ℝ] (Fin (Fintype.card Z) → ℝ) :=
    { toFun := fun φ k => φ.1 ((en k : Fin d → ℝ) - a₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨J, hJ, hinj⟩ := coord_select (LinearMap.range Ψ)
  have hJe : J.card ≤ e := by
    refine hJ.trans ((LinearMap.finrank_range_le Ψ).trans ?_)
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [finrank_fin_fun] at this
    omega
  have hcount : S.card ≤ (Fintype.piFinset fun _ : J => T).card := by
    refine card_le_card_of_injOn (fun f k => f (en k)) ?_ ?_
    · intro f hf
      rw [mem_coe, Fintype.mem_piFinset]
      exact fun k => hS f hf _ (en k).2
    · intro f hf g hg h
      have h0 : ∀ z ∈ A, (f - g) z = 0 := fun z hz => by
        rw [FunLike.coe_sub, Pi.sub_apply, hv z hz f hf, hv z hz g hg, sub_self]
      have hlin : ∀ x y, (f - g).linear (x - y) = (f - g) x - (f - g) y := fun x y => (f - g).linearMap_vsub x y
      have hann : (f - g).linear ∈ W.dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        have : W ≤ LinearMap.ker (f - g).linear := by
          rw [hW, hF, direction_affineSpan, vectorSpan_def, Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          change (f - g).linear (x - y) = 0
          rw [hlin, h0 x hx, h0 y hy, sub_self]
        exact fun w hw => this hw
      have hzero := hinj (Ψ ⟨_, hann⟩) ⟨_, rfl⟩ (by
        intro k hk
        change (f - g).linear ((en k : Fin d → ℝ) - a₀) = 0
        rw [hlin, h0 a₀ ha₀, sub_zero, FunLike.coe_sub, Pi.sub_apply, sub_eq_zero]
        exact congrFun h ⟨k, hk⟩)
      refine eq_of_eqOn hZ fun z hz => ?_
      obtain ⟨k, hk⟩ := en.surjective ⟨z, hz⟩
      have h1 : (f - g).linear ((en k : Fin d → ℝ) - a₀) = 0 := congrFun hzero k
      rw [hk, hlin, h0 a₀ ha₀, sub_zero, FunLike.coe_sub, Pi.sub_apply, sub_eq_zero] at h1
      exact h1
  have hT1 : (1:ℝ) ≤ T.card := by exact_mod_cast card_pos.2 hT
  have h1 : (Fintype.piFinset fun _ : J => T).card = T.card ^ J.card := by
    rw [Fintype.card_piFinset]; simp
  rw [h1] at hcount
  calc (S.card : ℝ) ≤ (T.card:ℝ)^J.card := by exact_mod_cast hcount
    _ ≤ (T.card:ℝ)^e := pow_le_pow_right₀ hT1 hJe
    _ = (T.card:ℝ)^(e:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT1 heL

/-- The Sudakov-Tomon theorem. -/
def SudakovTomon : Prop :=
  ∃ C : ℝ, ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
      (2:ℝ)^(-(C * Real.sqrt M.rank)) * m ≤ A.card ∧ (2:ℝ)^(-(C * Real.sqrt M.rank)) * n ≤ B.card ∧
        ∀ i ∈ A, ∀ j ∈ B, M i j = v

theorem binary (hST : SudakovTomon) : ∃ c₀ : ℝ, ∀ (d : ℕ) (K : ℝ) (Z : Set (Fin d → ℝ)), 1 ≤ K → Z.Finite →
    affineSpan ℝ Z = ⊤ → Spread K Z →
      ((forms Z {0, 1}).ncard : ℝ) ≤ 2^(c₀ * (K+1) * Real.sqrt (d+1)) := by
  classical
  obtain ⟨C, hC⟩ := hST
  refine ⟨|C|, fun d K Z hK hfin hZ hsp => ?_⟩
  have hSf := forms_finite hfin hZ {0, 1}
  have := hSf.fintype
  have := hfin.fintype
  let z := (Fintype.equivFin Z).symm
  let f := (Fintype.equivFin (forms Z ({0, 1} : Finset ℝ))).symm
  let M : Matrix (Fin (Fintype.card Z)) (Fin (Fintype.card (forms Z ({0, 1} : Finset ℝ)))) ℝ :=
    Matrix.of fun i j => (f j).1 (z i)
  have hMr : M.rank ≤ d + 1 := rank_of_fac (eval_fac (fun i => (z i : Fin d → ℝ)) fun j => (f j).1)
  obtain ⟨A, B, v, hA, hB, hv⟩ := hC _ _ M fun i j => by
    have := (f j).2 (z i) (z i).2
    change (f j).1 (z i) = 0 ∨ (f j).1 (z i) = 1
    simpa using this
  set L := |C| * Real.sqrt (d+1) with hL
  have hL0 : 0 ≤ L := by positivity
  have hCL : C * Real.sqrt M.rank ≤ L := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
    exact_mod_cast hMr
  have hinv : ∀ (a b : ℝ), 0 ≤ a → (2:ℝ)^(-(C * Real.sqrt M.rank)) * a ≤ b → a ≤ 2^L * b := by
    intro a b ha h
    have h1 : (2:ℝ)^(-L) * a ≤ b := (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) ha).trans h
    calc a = 2^L * (2^(-L) * a) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hA' := hinv _ _ (Nat.cast_nonneg _) hA
  have hB' := hinv _ _ (Nat.cast_nonneg _) hB
  let em₁ : Fin (Fintype.card Z) ↪ (Fin d → ℝ) := z.toEmbedding.trans (Function.Embedding.subtype _)
  let em₂ : Fin (Fintype.card (forms Z ({0, 1} : Finset ℝ))) ↪ ((Fin d → ℝ) →ᵃ[ℝ] ℝ) :=
    f.toEmbedding.trans (Function.Embedding.subtype _)
  have hcount := forms_card K (by linarith) Z hfin hZ hsp {0, 1} ⟨0, by simp⟩ L hL0 (A.map em₁ : Finset (Fin d → ℝ))
    (by intro x hx; obtain ⟨i, -, rfl⟩ := mem_map.1 (mem_coe.1 hx); exact (z i).2)
    (by rw [Set.ncard_coe_finset, card_map, ncard_fintype]; exact hA')
    (B.map em₂) (by intro g hg; obtain ⟨j, -, rfl⟩ := mem_map.1 hg; exact (f j).2) v
    (by
      intro x hx g hg
      obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hg
      exact hv i hi j hj)
  rw [card_map] at hcount
  rw [ncard_fintype]
  refine hB'.trans ?_
  have h2 : ((({0, 1} : Finset ℝ).card : ℕ) : ℝ) = 2 := by rw [card_pair zero_ne_one]; norm_num
  rw [h2] at hcount
  refine (mul_le_mul_of_nonneg_left hcount (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add (by norm_num), hL]; congr 1; ring

theorem finite (T : Finset ℝ) : ∃ C : ℝ, ∀ (d : ℕ) (K : ℝ) (Z : Set (Fin d → ℝ)), 1 ≤ K → Z.Finite →
    affineSpan ℝ Z = ⊤ → Spread K Z →
      ((forms Z T).ncard : ℝ) ≤ 2^(C * (K * Real.sqrt (d+1) * Real.logb 2 (d+2))) := by
  classical
  obtain ⟨C, hC0, hC⟩ := finite_rect T.card T rfl
  refine ⟨C * (1 + Real.logb 2 T.card), fun d K Z hK hfin hZ hsp => ?_⟩
  have hSf := forms_finite hfin hZ T
  rcases (forms Z T).eq_empty_or_nonempty with h0 | hne
  · rw [h0, Set.ncard_empty]; push_cast; positivity
  have hZn : Z.Nonempty := by rw [← affineSpan_nonempty ℝ, hZ]; exact ⟨0, AffineSubspace.mem_top _ _ _⟩
  have hTn : T.Nonempty := by
    obtain ⟨g, hg⟩ := hne; obtain ⟨x, hx⟩ := hZn; exact ⟨_, hg x hx⟩
  have := hSf.fintype
  have := hfin.fintype
  have := hne.to_subtype
  have := hZn.to_subtype
  let M : Matrix Z (forms Z T) ℝ := Matrix.of fun i j => j.1 i
  have hMr : M.rank ≤ d + 1 := rank_of_fac (eval_fac (fun i : Z => (i : Fin d → ℝ)) fun j : forms Z T => j.1)
  obtain ⟨A, B, v, hA, hB, hv⟩ := hC Z (forms Z T) M (d+1) (by omega) hMr fun i j => j.2 i i.2
  have e1 : (((d+1 : ℕ) : ℝ) + 1) = d + 2 := by push_cast; ring
  have e2 : ((d+1 : ℕ) : ℝ) = d + 1 := by push_cast; ring
  rw [e1, e2] at hA hB
  set L := C * Real.sqrt (d+1) * Real.logb 2 (d+2) with hL
  have hlog : 0 ≤ Real.logb 2 ((d:ℝ)+2) := Real.logb_nonneg (by norm_num) (by
    have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hL0 : 0 ≤ L := by positivity
  have hcount := forms_card K (by linarith) Z hfin hZ hsp T hTn L hL0
    (A.map (Function.Embedding.subtype _) : Finset (Fin d → ℝ))
    (by intro x hx; obtain ⟨i, -, rfl⟩ := mem_map.1 (mem_coe.1 hx); exact i.2)
    (by rw [Set.ncard_coe_finset, card_map, ncard_fintype]; exact hA)
    (B.map (Function.Embedding.subtype _)) (by intro g hg; obtain ⟨j, -, rfl⟩ := mem_map.1 hg; exact j.2) v
    (by
      intro x hx g hg
      obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hg
      exact hv i hi j hj)
  rw [card_map] at hcount
  rw [ncard_fintype]
  refine hB.trans ((mul_le_mul_of_nonneg_left hcount (by positivity)).trans ?_)
  have hT0 : (0:ℝ) < T.card := by exact_mod_cast card_pos.2 hTn
  have hTl : 0 ≤ Real.logb 2 T.card := Real.logb_nonneg (by norm_num) (by exact_mod_cast card_pos.2 hTn)
  have h3 : (T.card:ℝ)^(K*L) = 2^(Real.logb 2 T.card * (K*L)) := by
    rw [Real.rpow_mul (x := 2) (by norm_num) (Real.logb 2 T.card) (K*L), Real.rpow_logb (by norm_num) (by norm_num) hT0]
  rw [h3, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h4 : L ≤ K * L := le_mul_of_one_le_left hL0 hK
  calc L + Real.logb 2 T.card * (K*L) ≤ K*L + Real.logb 2 T.card * (K*L) := by linarith
    _ = _ := by rw [hL]; ring

end FiniteMath.SymmForms
