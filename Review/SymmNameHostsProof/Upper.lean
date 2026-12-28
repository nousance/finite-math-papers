module

public import Review.SymmNameHostsProof.Host

@[expose] public section

/-! # The first catalogue: hosts of dimension at most `d(P) + r` -/

noncomputable section
namespace FiniteMath.SymmName
open Finset Module FiniteMath.SymmBlock

variable {t : ℕ}

theorem zero_one_eq {x y : ℚ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (h : x = 1 ↔ y = 1) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem image_span {V : Type*} [AddCommGroup V] [Module ℚ V] (f : (Fin t → ℚ) →ₗ[ℚ] V)
    (P : Set (Fin t → ℚ)) : vectorSpan ℚ (f '' P) = (vectorSpan ℚ P).map f := by
  have h := AffineSubspace.map_span f.toAffineMap P
  have h2 := congrArg AffineSubspace.direction h
  rw [AffineSubspace.map_direction, direction_affineSpan, direction_affineSpan] at h2
  exact h2.symm

set_option maxHeartbeats 1000000 in
theorem host (P : Set (Fin t → ℚ)) (hne : P.Nonempty) (hP : ∀ x ∈ P, ∀ i, x i = 0 ∨ x i = 1)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : (finrank ℚ (vectorSpan ℚ P) : ℝ) - Real.logb 2 P.ncard ≤ r) :
    ∃ (D : Finset (Fin t)) (J : Fin t → Option (Fin t × Bool)) (pts : Fin (⌊1933*r⌋₊+1) → Fin t → Bool),
      P ⊆ hostSpace D J pts ∧
      (finrank ℚ (hostSpace D J pts).direction : ℝ) ≤ finrank ℚ (vectorSpan ℚ P) + r := by
  classical
  set E := vectorSpan ℚ P with hE
  set d := finrank ℚ E with hd
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨a, B, ha, hBE, hBa, hpar⟩ := parametrize E
  let BM : Matrix (Fin d) (Fin t) ℚ := Matrix.of B
  let c : Fin t → ℚ := z₀ - ∑ i, z₀ (a i) • B i
  have hz : ∀ z ∈ P, z = ∑ i, z (a i) • B i + c := by
    intro z hz
    have h1 := hpar _ (vsub_mem_vectorSpan ℚ hz hz₀)
    simp only [vsub_eq_sub, Pi.sub_apply, sub_smul, sum_sub_distrib] at h1
    have h2 : z = ∑ i, z (a i) • B i - ∑ i, z₀ (a i) • B i + z₀ := by rw [← h1, sub_add_cancel]
    exact h2.trans (by simp only [c]; abel)
  have hvm : ∀ x : Fin d → Bool, Matrix.vecMul (SymmBlock.val x) BM = ∑ i, (if x i then B i else 0) := by
    intro x; funext j
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, SymmBlock.val, BM, Matrix.of_apply]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  -- the good inputs
  have hgood : P.ncard ≤ (good BM c).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun z i => decide (z (a i) = 1)) ?_ ?_ (Finset.finite_toSet _)
    · intro z hzP
      have h1 : ∑ i, (if decide (z (a i) = 1) then B i else 0) + c = z := by
        conv_rhs => rw [hz z hzP]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rcases hP z hzP (a i) with h | h <;> simp [h]
      rw [mem_coe, good, mem_filter]
      refine ⟨mem_univ _, fun k => ?_⟩
      rw [hvm, h1]; exact hP z hzP k
    · intro z hzP z' hzP' h
      rw [hz z hzP, hz z' hzP']
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have := congrFun h i
      simp only [decide_eq_decide] at this
      rw [zero_one_eq (hP z hzP (a i)) (hP z' hzP' (a i)) this]
  have hpos : (0:ℝ) < P.ncard := by
    exact_mod_cast (Set.ncard_pos (isCube_finite.subset hP)).2 ⟨z₀, hz₀⟩
  have hPcard : (2:ℝ)^((d:ℝ) - r) ≤ P.ncard := by
    rw [← Real.le_logb_iff_rpow_le (by norm_num) hpos]; linarith
  have hgood' : (2:ℝ)^((d:ℝ) - r) ≤ (good BM c).card := hPcard.trans (by exact_mod_cast hgood)
  obtain ⟨Js, ⟨hJ1, hJ2⟩, hrank⟩ := affine_map hr0 BM c hgood'
  let R : Fin d → Fin t → ℚ := fun i j => B i j - Js i j
  have hRrank : vrank R univ = (BM - Js).rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    unfold vrank
    rw [coe_univ, Set.image_univ]; rfl
  -- choice of the positions
  obtain ⟨A, -, hmin⟩ := exists_min_image (univ : Finset (Finset (Fin d)))
    (fun A => Aᶜ.card + 42 * vrank R A) ⟨∅, mem_univ _⟩
  set e := vrank R A with he
  have hAc : (Aᶜ.card : ℝ) ≤ 1932 * r := by
    have h1 := hmin univ (mem_univ _)
    simp only [compl_univ, card_empty, zero_add] at h1
    rw [hRrank] at h1
    have h2 : (Aᶜ.card : ℝ) + 42 * vrank R A ≤ 42 * (BM - Js).rank := by exact_mod_cast h1
    have h3 : (0:ℝ) ≤ vrank R A := Nat.cast_nonneg _
    linarith
  have hdel : ∀ J ⊆ A, 42 * vrank R A ≤ 42 * vrank R (A \ J) + J.card := by
    intro J hJ
    have h1 := hmin (A \ J) (mem_univ _)
    have h2 : (A \ J)ᶜ.card = Aᶜ.card + J.card := by
      rw [card_compl, card_compl, card_sdiff_of_subset hJ]
      have := card_le_card hJ
      have := card_le_univ A
      omega
    omega
  have hcount := rows_count R c A hdel
  have hsub : (good BM c).card ≤ (univ.filter fun x : Fin d → Bool =>
      ∀ j, (∑ i, (if x i then R i else 0) + c) j ∈ letters).card := by
    refine card_le_card fun x hx => ?_
    rw [good, mem_filter] at hx
    rw [mem_filter]
    refine ⟨mem_univ _, fun j => ?_⟩
    have h1 := hx.2 j
    rw [hvm] at h1
    have h2 : (∑ i, (if x i then R i else 0) + c) j =
        (∑ i, (if x i then B i else 0) + c) j - ∑ i, (if x i then Js i j else 0) := by
      simp only [Pi.add_apply, Finset.sum_apply]
      rw [add_sub_right_comm, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [R]
    have h3 : ∑ i, (if x i then Js i j else 0) = 0 ∨ ∑ i, (if x i then Js i j else 0) = 1 ∨
        ∑ i, (if x i then Js i j else 0) = -1 := by
      by_cases hex : ∃ i, Js i j ≠ 0
      · obtain ⟨i, hi⟩ := hex
        rw [sum_eq_single i (fun i' _ hne => by
          have : Js i' j = 0 := by by_contra h; exact hne (hJ2 i' i j h hi)
          simp [this]) (fun h => absurd (mem_univ _) h)]
        split_ifs
        · exact hJ1 i j
        · exact Or.inl rfl
      · push Not at hex
        left; exact sum_eq_zero fun i _ => by simp [hex i]
    rw [h2]
    simp only [letters, mem_insert, mem_singleton]
    rcases h1 with h | h <;> rcases h3 with h' | h' | h' <;> rw [h, h'] <;> norm_num
  have her : (e:ℝ) ≤ r := by
    have h1 : ((good BM c).card : ℝ) * 2^e ≤ 2^d := by
      exact_mod_cast (Nat.mul_le_mul_right _ hsub).trans hcount
    have h2 : (2:ℝ)^((d:ℝ) - r) * 2^(e:ℝ) ≤ 2^(d:ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_right hgood' (by positivity)).trans h1
    rw [← Real.rpow_add (by norm_num), Real.rpow_le_rpow_left_iff (by norm_num)] at h2
    linarith
  -- the code
  let D : Finset (Fin t) := Aᶜ.image a
  let J : Fin t → Option (Fin t × Bool) := fun j =>
    if h : ∃ i, Js i j ≠ 0 then some (a h.choose, decide (Js h.choose j = 1)) else none
  have hjt : ∀ j (z : Fin t → ℚ), jt (J j) z = ∑ i, z (a i) * Js i j := by
    intro j z
    by_cases h : ∃ i, Js i j ≠ 0
    · have hs := h.choose_spec
      rw [sum_eq_single h.choose (fun i' _ hne => by
          have : Js i' j = 0 := by by_contra h'; exact hne (hJ2 i' _ j h' hs)
          rw [this, mul_zero]) (fun h => absurd (mem_univ _) h)]
      have hJj : J j = some (a h.choose, decide (Js h.choose j = 1)) := dite_eq_left h
      rw [hJj]
      simp only [jt, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, decide_eq_true_eq]
      rcases hJ1 h.choose j with h1 | h1 | h1
      · exact absurd h1 hs
      · rw [h1]; simp
      · rw [h1]; norm_num
    · have hJj : J j = none := dite_eq_right h
      push Not at h
      rw [hJj]; simp [jt, h]
  have hBa' : ∀ i k, B i (a k) = if k = i then 1 else 0 := by
    intro i k
    have := congrFun (hBa i) k
    rw [Pi.single_apply] at this; exact this
  have hpsiB : ∀ i, psi D J (B i) = ((if i ∈ Aᶜ then Pi.single (a i) 1 else 0), R i) := by
    intro i
    refine Prod.ext ?_ ?_
    · funext k
      rw [psi_fst]
      by_cases hk : k ∈ D
      · obtain ⟨i', hi', rfl⟩ := mem_image.1 hk
        rw [ite_eq_left hk, hBa']
        by_cases hii : i' = i
        · subst hii; simp [hi']
        · rw [ite_eq_right hii]
          split_ifs
          · change (0:ℚ) = (Pi.single (a i) (1:ℚ) : Fin t → ℚ) (a i')
            rw [Pi.single_apply, ite_eq_right fun h => hii (ha h)]
          · rfl
      · rw [ite_eq_right hk]
        split_ifs with hi
        · change (0:ℚ) = (Pi.single (a i) (1:ℚ) : Fin t → ℚ) k
          rw [Pi.single_apply, ite_eq_right]
          rintro rfl; exact hk (mem_image_of_mem a hi)
        · rfl
    · funext j
      rw [psi_snd, hjt]
      simp only [hBa', ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, R]
  have hdim : finrank ℚ (E.map (psi D J)) ≤ Aᶜ.card + e := by
    let U₁ := Submodule.span ℚ ((fun i => psi D J (B i)) '' ((Aᶜ : Finset (Fin d)) : Set (Fin d)))
    let U₂ := (Submodule.span ℚ (R '' (A : Set (Fin d)))).map (LinearMap.inr ℚ (Fin t → ℚ) (Fin t → ℚ))
    have h1 : E.map (psi D J) ≤ U₁ ⊔ U₂ := by
      rintro _ ⟨z, hzE, rfl⟩
      rw [hpar z hzE, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hi : i ∈ A
      · refine Submodule.mem_sup_right ⟨R i, Submodule.subset_span ⟨i, hi, rfl⟩, ?_⟩
        rw [hpsiB, ite_eq_right (by simpa using hi)]; rfl
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩)
    have h2 : finrank ℚ U₁ ≤ Aᶜ.card := by
      have := finrank_span_finset_le_card (R := ℚ) ((Aᶜ : Finset (Fin d)).image fun i => psi D J (B i))
      rw [coe_image] at this
      exact this.trans card_image_le
    have h3 : finrank ℚ U₂ ≤ e := by
      exact Submodule.finrank_map_le _ _
    exact (Submodule.finrank_mono h1).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add h2 h3))
  have hvs : vectorSpan ℚ (psi D J '' P) = E.map (psi D J) := by
    exact image_span (psi D J) P
  have hker : finrank ℚ (LinearMap.ker (psi D J)) ≤ A.card := by
    let f : LinearMap.ker (psi D J) →ₗ[ℚ] (A → ℚ) :=
      (LinearMap.funLeft ℚ ℚ fun i : A => a i).domRestrict _
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz0
      have h1 : ∀ i, (z:Fin t → ℚ) (a i) = 0 := by
        intro i
        by_cases hi : i ∈ A
        · exact congrFun hz0 ⟨i, hi⟩
        · have h2 := congrFun (congrArg Prod.fst (LinearMap.mem_ker.1 z.2)) (a i)
          rw [psi_fst, ite_eq_left (mem_image_of_mem a (by simpa using hi))] at h2
          exact h2
      apply Subtype.ext
      funext j
      have h2 := congrFun (congrArg Prod.snd (LinearMap.mem_ker.1 z.2)) j
      rw [psi_snd, hjt] at h2
      simp only [h1, zero_mul, sum_const_zero, sub_zero] at h2
      exact h2
    have := LinearMap.finrank_le_finrank_of_injective hf
    simpa using this
  obtain ⟨pts, hpts⟩ := span_points (psi D J) P ⟨z₀, hz₀⟩ hP (⌊1933*r⌋₊+1) (by
    rw [hvs]
    refine Nat.add_le_add_right (hdim.trans ?_) 1
    refine Nat.le_floor ?_
    push_cast; linarith)
  refine ⟨D, J, pts, ?_, ?_⟩
  · intro z hzP
    unfold hostSpace
    rw [hpts]
    exact subset_affineSpan ℚ _ ⟨z, hzP, rfl⟩
  · have h1 := finrank_comap (psi D J) (affineSpan ℚ (Set.range fun k => psi D J (bit (pts k))))
    change finrank ℚ (hostSpace D J pts).direction ≤ _ at h1
    rw [hpts, direction_affineSpan, hvs] at h1
    have h2 := card_add_card_compl A
    rw [Fintype.card_fin] at h2
    have h3 : finrank ℚ (hostSpace D J pts).direction ≤ d + e := by omega
    have h4 : (finrank ℚ (hostSpace D J pts).direction : ℝ) ≤ d + e := by exact_mod_cast h3
    linarith

end FiniteMath.SymmName
