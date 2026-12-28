module

public import Review.SymmNameHostsProof.Host
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # Lower bounds for the size of a catalogue of hosts -/

noncomputable section
namespace FiniteMath.SymmName
open Finset Module

variable {t : ℕ}

/-- `F` has a host of dimension at most `d(P) + r` for every cube set `P` of deficiency at most `r`. -/
def Hosts (t : ℕ) (r : ℝ) (F : Finset (AffineSubspace ℚ (Fin t → ℚ))) : Prop :=
  ∀ P : Set (Fin t → ℚ), P.Nonempty → (∀ x ∈ P, ∀ i, x i = 0 ∨ x i = 1) →
    (finrank ℚ (vectorSpan ℚ P) : ℝ) - Real.logb 2 P.ncard ≤ r →
      ∃ A ∈ F, P ⊆ A ∧ (finrank ℚ A.direction : ℝ) ≤ finrank ℚ (vectorSpan ℚ P) + r

theorem bit_cube (x : Fin t → Bool) (i : Fin t) : bit x i = 0 ∨ bit x i = 1 := by
  unfold bit; split_ifs <;> simp

theorem bit_inj : Function.Injective (bit : (Fin t → Bool) → Fin t → ℚ) := by
  intro x y h; funext i
  have := congrFun h i
  unfold bit at this
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- Ordered lists of `k` cube points, with the origin. -/
theorem lower_lists {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (hk : k ≤ ⌊r⌋₊) (F : Finset (AffineSubspace ℚ (Fin t → ℚ)))
    (hF : Hosts t r F) : 2^(t*k) ≤ F.card * 2^((k + ⌊r⌋₊)*k) := by
  classical
  let P : (Fin k → Fin t → Bool) → Set (Fin t → ℚ) := fun ω => insert 0 (Set.range fun j => bit (ω j))
  have hdim : ∀ ω, finrank ℚ (vectorSpan ℚ (P ω)) ≤ k := by
    intro ω
    have h1 : vectorSpan ℚ (P ω) ≤ Submodule.span ℚ (Set.range fun j => bit (ω j)) := by
      rw [vectorSpan_def, Submodule.span_le]
      have h : ∀ x ∈ P ω, x ∈ Submodule.span ℚ (Set.range fun j => bit (ω j)) := by
        rintro x (rfl | hx)
        · exact zero_mem _
        · exact Submodule.subset_span hx
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.sub_mem _ (h x hx) (h y hy)
    have h2 := finrank_range_le_card (R := ℚ) fun j => bit (ω j)
    rw [Fintype.card_fin] at h2
    exact (Submodule.finrank_mono h1).trans h2
  have hhost : ∀ ω, ∃ A ∈ F, P ω ⊆ A ∧ finrank ℚ A.direction ≤ k + ⌊r⌋₊ := by
    intro ω
    have hd : (finrank ℚ (vectorSpan ℚ (P ω)) : ℝ) ≤ k := by exact_mod_cast hdim ω
    have hkr : (k:ℝ) ≤ r := (Nat.le_floor_iff hr).1 hk
    have hfin : (P ω).Finite := (Set.finite_range _).insert 0
    obtain ⟨A, hA, h1, h2⟩ := hF (P ω) ⟨0, Set.mem_insert _ _⟩ (by
      rintro x (rfl | ⟨j, rfl⟩) i
      · exact Or.inl rfl
      · exact bit_cube _ i) (by
      have : 0 ≤ Real.logb 2 (P ω).ncard := Real.logb_nonneg (by norm_num) (by
        exact_mod_cast (Set.ncard_pos hfin).2 ⟨0, Set.mem_insert _ _⟩)
      linarith)
    refine ⟨A, hA, h1, ?_⟩
    have h3 : ((finrank ℚ A.direction - k : ℤ) : ℝ) ≤ r := by push_cast; linarith
    have h4 := Int.le_floor.2 h3
    have h5 : (⌊r⌋₊ : ℤ) = ⌊r⌋ := Int.natCast_floor_eq_floor hr
    omega
  choose A hA hPA hAd using hhost
  have hmap : ∀ ω ∈ (univ : Finset (Fin k → Fin t → Bool)), A ω ∈ F := fun ω _ => hA ω
  have hfib : ∀ B ∈ F, (univ.filter fun ω : Fin k → Fin t → Bool => A ω = B).card ≤ 2^((k + ⌊r⌋₊)*k) := by
    intro B _
    rcases (univ.filter fun ω : Fin k → Fin t → Bool => A ω = B).eq_empty_or_nonempty with h0 | ⟨ω₀, hω₀⟩
    · rw [h0]; simp
    have e0 : A ω₀ = B := (mem_filter.1 hω₀).2
    let S : Finset (Fin t → Bool) := univ.filter fun x => bit x ∈ B
    have hS : S.card ≤ 2^(k + ⌊r⌋₊) := by
      have h1 := card_le_pow B.direction (bit '' (S : Set (Fin t → Bool))) (by
        rintro _ ⟨x, _, rfl⟩ i; exact bit_cube x i) (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact B.vsub_mem_direction (mem_filter.1 hx).2 (mem_filter.1 hy).2)
      rw [Set.ncard_image_of_injective _ bit_inj, Set.ncard_coe_finset] at h1
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (e0 ▸ hAd ω₀))
    have h2 : (univ.filter fun ω : Fin k → Fin t → Bool => A ω = B) ⊆ Fintype.piFinset fun _ => S := by
      intro ω hω
      rw [Fintype.mem_piFinset]
      intro j
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← (mem_filter.1 hω).2]
      exact hPA ω (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine (card_le_card h2).trans ?_
    rw [Fintype.card_piFinset_const, pow_mul]
    exact Nat.pow_le_pow_left hS _
  have := card_le_mul_card_image_of_maps_to hmap _ hfib
  rw [card_univ] at this
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  rw [← pow_mul] at this
  calc 2^(t*k) ≤ 2^((k + ⌊r⌋₊)*k) * F.card := by convert this using 1
    _ = _ := mul_comm _ _

/-- Singletons need two hosts below full deficiency. -/
theorem lower_two {r : ℝ} (hr : 0 ≤ r) (hrt : ⌊r⌋₊ < t) (F : Finset (AffineSubspace ℚ (Fin t → ℚ)))
    (hF : Hosts t r F) : 2 ≤ F.card := by
  have hone : ∀ x : Fin t → Bool, ∃ A ∈ F, bit x ∈ A ∧ (finrank ℚ A.direction : ℝ) ≤ r := by
    intro x
    obtain ⟨A, hA, h1, h2⟩ := hF {bit x} (Set.singleton_nonempty _) (by
      rintro _ rfl i; exact bit_cube x i) (by
      rw [vectorSpan_singleton, finrank_bot, Set.ncard_singleton]; simpa using hr)
    rw [vectorSpan_singleton, finrank_bot, Nat.cast_zero, zero_add] at h2
    exact ⟨A, hA, h1 rfl, h2⟩
  by_contra hlt
  obtain ⟨A, hA, -, hd⟩ := hone fun _ => false
  have huniq : ∀ B ∈ F, B = A := by
    intro B hB
    exact card_le_one.1 (by omega) B hB A hA
  have hall : ∀ x : Fin t → Bool, bit x ∈ A := by
    intro x
    obtain ⟨B, hB, h, -⟩ := hone x
    rwa [huniq B hB] at h
  have h0 : A.direction = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h1 : z = ∑ i, z i • (Pi.single i (1:ℚ) : Fin t → ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have h2 := A.vsub_mem_direction (hall fun j => decide (j = i)) (hall fun _ => false)
    convert h2 using 1
    funext j
    simp [bit, Pi.single_apply]
  rw [h0, finrank_top] at hd
  simp only [finrank_fin_fun] at hd
  have := (Nat.le_floor_iff hr).2 hd
  omega

/-- Coordinate permutations: hosts for the graphs `{(x, π x)}`. -/
theorem lower_perm {r : ℝ} (hr : 0 ≤ r) (m : ℕ) (hm : 2*m ≤ t) (F : Finset (AffineSubspace ℚ (Fin t → ℚ)))
    (hF : Hosts t r F) : m.factorial ≤ F.card * (⌊r⌋₊+1)^m := by
  classical
  -- the point `(e_i, e_j, 0)`; the graph is the span of `(e_i, e_{π i})`
  let u : Fin m → Fin t := fun i => ⟨i, by omega⟩
  let w : Fin m → Fin t := fun i => ⟨m + i, by omega⟩
  have hu : Function.Injective u := fun a b h => by simpa [u, Fin.ext_iff] using h
  have hw : Function.Injective w := fun a b h => by simpa [w, Fin.ext_iff] using h
  have huw : ∀ a b, u a ≠ w b := fun a b h => by simp [u, w, Fin.ext_iff] at h; omega
  let E : Fin m → Fin m → Fin t → ℚ := fun i j => Pi.single (u i) 1 + Pi.single (w j) 1
  have E1 : ∀ i j k, E i j (u k) = if k = i then 1 else 0 := by
    intro i j k
    simp only [E, Pi.add_apply, Pi.single_apply, hu.eq_iff, huw, ite_false, add_zero]
  have E2 : ∀ i j k, E i j (w k) = if k = j then 1 else 0 := by
    intro i j k
    simp only [E, Pi.add_apply, Pi.single_apply, hw.eq_iff, fun a b => (huw a b).symm, ite_false, zero_add]
  let pt : Equiv.Perm (Fin m) → (Fin m → Bool) → Fin t → ℚ := fun π x => ∑ i, (if x i then E i (π i) else 0)
  have pt1 : ∀ π x k, pt π x (u k) = if x k then 1 else 0 := by
    intro π x k
    simp only [pt, Finset.sum_apply]
    rw [sum_eq_single k (fun b _ hb => by
      split_ifs
      · rw [E1, ite_eq_right hb.symm]
      · rfl) (fun h => absurd (mem_univ _) h)]
    split_ifs <;> simp [E1]
  have pt2 : ∀ π x k, pt π x (w (π k)) = if x k then 1 else 0 := by
    intro π x k
    simp only [pt, Finset.sum_apply]
    rw [sum_eq_single k (fun b _ hb => by
      split_ifs
      · rw [E2, ite_eq_right fun h => hb (π.injective h).symm]
      · rfl) (fun h => absurd (mem_univ _) h)]
    split_ifs <;> simp [E2]
  have pt3 : ∀ π x i, pt π x i = 0 ∨ pt π x i = 1 := by
    intro π x i
    by_cases h1 : ∃ k, u k = i
    · obtain ⟨k, rfl⟩ := h1; rw [pt1]; split_ifs <;> simp
    by_cases h2 : ∃ k, w k = i
    · obtain ⟨k, rfl⟩ := h2
      obtain ⟨k', rfl⟩ := π.surjective k
      rw [pt2]; split_ifs <;> simp
    · left
      simp only [pt, Finset.sum_apply]
      refine sum_eq_zero fun b _ => ?_
      split_ifs
      · simp only [E, Pi.add_apply]
        rw [Pi.single_eq_of_ne fun h => h1 ⟨b, h.symm⟩, Pi.single_eq_of_ne fun h => h2 ⟨π b, h.symm⟩, add_zero]
      · rfl
  have ptinj : ∀ π, Function.Injective (pt π) := by
    intro π x y h; funext k
    have := congrFun h (u k)
    rw [pt1, pt1] at this
    cases hx : x k <;> cases hy : y k <;> simp_all
  have pt0 : ∀ π, pt π (fun _ => false) = 0 := fun π => by simp [pt]
  have ptE : ∀ π i, pt π (fun k => decide (k = i)) = E i (π i) := fun π i => by simp [pt]
  let P : Equiv.Perm (Fin m) → Set (Fin t → ℚ) := fun π => Set.range (pt π)
  have hdim : ∀ π, finrank ℚ (vectorSpan ℚ (P π)) ≤ m := by
    intro π
    have h1 : vectorSpan ℚ (P π) ≤ Submodule.span ℚ (Set.range fun i => E i (π i)) := by
      have h : ∀ x, pt π x ∈ Submodule.span ℚ (Set.range fun i => E i (π i)) := by
        intro x
        refine Submodule.sum_mem _ fun i _ => ?_
        split_ifs
        · exact Submodule.subset_span ⟨i, rfl⟩
        · exact zero_mem _
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      exact Submodule.sub_mem _ (h x) (h y)
    have h2 := finrank_range_le_card (R := ℚ) fun i => E i (π i)
    rw [Fintype.card_fin] at h2
    exact (Submodule.finrank_mono h1).trans h2
  have hhost : ∀ π, ∃ A ∈ F, P π ⊆ A ∧ finrank ℚ A.direction ≤ m + ⌊r⌋₊ := by
    intro π
    have hd : (finrank ℚ (vectorSpan ℚ (P π)) : ℝ) ≤ m := by exact_mod_cast hdim π
    obtain ⟨A, hA, h1, h2⟩ := hF (P π) (Set.range_nonempty _) (by
      rintro _ ⟨x, rfl⟩ i; exact pt3 π x i) (by
      have h1 : (P π).ncard = 2^m := by
        rw [show P π = pt π '' Set.univ from Set.image_univ.symm, Set.ncard_image_of_injective _ (ptinj π),
          Set.ncard_univ]; simp
      rw [h1]; push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; linarith)
    refine ⟨A, hA, h1, ?_⟩
    have h3 : ((finrank ℚ A.direction - m : ℤ) : ℝ) ≤ r := by push_cast; linarith
    have h4 := Int.le_floor.2 h3
    have h5 : (⌊r⌋₊ : ℤ) = ⌊r⌋ := Int.natCast_floor_eq_floor hr
    omega
  choose A hA hPA hAd using hhost
  have hfib : ∀ B ∈ F, (univ.filter fun π => A π = B).card ≤ (⌊r⌋₊+1)^m := by
    intro B _
    rcases (univ.filter fun π => A π = B).eq_empty_or_nonempty with h0 | ⟨π₀, hπ₀⟩
    · rw [h0]; simp
    have e0 : A π₀ = B := (mem_filter.1 hπ₀).2
    have hz : (0 : Fin t → ℚ) ∈ B := by rw [← e0, ← pt0 π₀]; exact hPA π₀ ⟨_, rfl⟩
    have hBd : ∀ v ∈ B, v ∈ B.direction := fun v hv => by simpa using B.vsub_mem_direction hv hz
    let T : Fin m → Finset (Fin m) := fun i => univ.filter fun j => E i j ∈ B
    have hπT : ∀ π, A π = B → ∀ i, π i ∈ T i := by
      intro π h i
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← h, ← ptE]; exact hPA π ⟨_, rfl⟩
    have hT : ∀ i, (T i).card ≤ ⌊r⌋₊+1 := by
      intro i
      -- `(e_i, e_j)` for `j ∈ T i`, and `(e_k, e_{π₀ k})` for `k ≠ i`
      let q : T i ⊕ {k // k ≠ i} → B.direction := Sum.elim
        (fun j => ⟨E i j, hBd _ (mem_filter.1 j.2).2⟩)
        (fun k => ⟨E k (π₀ k), hBd _ (mem_filter.1 (hπT π₀ e0 k)).2⟩)
      have hq : LinearIndependent ℚ q := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h1 : ∑ j : T i, c (Sum.inl j) • E i j + ∑ k : {k // k ≠ i}, c (Sum.inr k) • E k (π₀ k) = 0 := by
          have := congrArg B.direction.subtype hc
          rw [map_sum, Fintype.sum_sum_type] at this
          exact this
        have h2 : ∀ k : {k // k ≠ i}, c (Sum.inr k) = 0 := by
          intro k
          have h3 := congrFun h1 (u k)
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, E1, smul_eq_mul, Pi.zero_apply,
            ite_eq_right k.2, mul_zero, sum_const_zero, zero_add] at h3
          rw [sum_eq_single k (fun b _ hb => by
            rw [ite_eq_right fun h => hb (Subtype.ext h.symm), mul_zero]) (fun h => absurd (mem_univ _) h)] at h3
          simpa using h3
        have h4 : ∀ j : T i, c (Sum.inl j) = 0 := by
          intro j
          have h3 := congrFun h1 (w j)
          simp only [h2, zero_smul, sum_const_zero, add_zero] at h3
          simp only [Finset.sum_apply, Pi.smul_apply, E2, smul_eq_mul, Pi.zero_apply] at h3
          rw [sum_eq_single j (fun b _ hb => by
            rw [ite_eq_right fun h => hb (Subtype.ext h.symm), mul_zero]) (fun h => absurd (mem_univ _) h)] at h3
          simpa using h3
        rintro (j | k)
        · exact h4 j
        · exact h2 k
      have h1 := hq.fintype_card_le_finrank
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_subtype_eq] at h1
      have h2 := e0 ▸ hAd π₀
      have h3 : 0 < m := i.pos
      omega
    have h2 : (univ.filter fun π => A π = B).card ≤ (Fintype.piFinset T).card := by
      refine card_le_card_of_injOn (fun π i => π i) ?_ ?_
      · intro π hπ
        rw [mem_coe, Fintype.mem_piFinset]
        exact hπT π (mem_filter.1 (mem_coe.1 hπ)).2
      · intro π _ π' _ h
        exact Equiv.ext fun i => congrFun h i
    refine h2.trans ?_
    rw [Fintype.card_piFinset]
    refine (prod_le_prod' fun i _ => hT i).trans ?_
    simp
  have := card_le_mul_card_image_of_maps_to (s := (univ : Finset (Equiv.Perm (Fin m)))) (fun π _ => hA π) _ hfib
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm] at this
  exact this

end FiniteMath.SymmName
