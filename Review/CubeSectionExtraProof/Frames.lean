module

public import Review.CubeSectionExtraProof.Slices

@[expose] public section
/-!
# Dense subspaces are free or balanced, and the count of one more dimension
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module
open scoped Classical

variable {n : ℕ}

lemma cut_rank {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ (Fin n → ℝ)) (L : (Fin n → ℝ) →ₗ[ℝ] E) (h : ∀ d, ∃ u ∈ U, L u = d) :
    finrank ℝ (U ⊓ LinearMap.ker L : Submodule ℝ (Fin n → ℝ)) + finrank ℝ E = finrank ℝ U := by
  have r : LinearMap.range (L.domRestrict U) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro d
    obtain ⟨u,hu,rfl⟩ := h d
    exact ⟨⟨u,hu⟩,rfl⟩
  have e := LinearMap.finrank_range_add_finrank_ker (L.domRestrict U)
  rw [r,finrank_top] at e
  have k : LinearMap.ker (L.domRestrict U) = (LinearMap.ker L).comap U.subtype := by
    ext; simp
  rw [k,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at e
  omega

lemma tie_rank (U : Submodule ℝ (Fin n → ℝ)) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) {u : Fin n → ℝ}
    (hu : u ∈ U) (h : L u ≠ 0) :
    finrank ℝ (U ⊓ LinearMap.ker L : Submodule ℝ (Fin n → ℝ)) + 1 = finrank ℝ U := by
  have := cut_rank U L (fun d => ⟨(d/L u) • u,U.smul_mem _ hu,by simp [h]⟩)
  rwa [finrank_self] at this

/-- The two shapes of a dense subspace. -/
theorem frame {W : Submodule ℝ (Fin n → ℝ)} (c : Chart W)
    (h : 5*2^finrank ℝ W < 8*(points W 0).ncard) :
    (c.Framed ∅ ∧ (points W 0).ncard = 2^finrank ℝ W) ∨
    ∃ S, c.Framed S ∧ #S = 3 ∧ 3 ≤ finrank ℝ W ∧ 4*(points W 0).ncard = 3*2^finrank ℝ W := by
  rw [c.zero_size,← c.card] at *
  rcases core h with h|⟨t,ht,h3,hj,row⟩
  · exact .inl ⟨.inl ⟨rfl,h⟩,free_card h⟩
  refine .inr ⟨supp t,.inr ⟨t,ht,rfl,h3,hj,row⟩,h3,h3 ▸ card_le_univ _,?_⟩
  have le : 3 ≤ Fintype.card c.I := h3 ▸ card_le_univ (supp t)
  rw [single_card hj row,odd_passes ht (t := 1) h3]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  rw [hm]
  norm_num [Nat.centralBinom,Nat.choose,pow_add]
  omega

/-- A nonempty coset, in either shape. -/
theorem coset {W : Submodule ℝ (Fin n → ℝ)} (c : Chart W) {S : Finset c.I} (h : c.Framed S)
    {v : Fin n → ℝ} (hv : ∀ i, Sign (v i)) :
    ∃ R, (R = 1 ∨ R = 2 ∨ R = 3 ∨ R = 4 ∨ R = 6) ∧ (S = ∅ → R = 1) ∧
      (points W v).ncard = R*2^(finrank ℝ W - #S - #(c.Fo S v)) := by
  by_cases hs : S = ∅
  · subst hs
    exact ⟨1,.inl rfl,fun _ => rfl,by rw [h.free_size hv]; simp⟩
  have h3 : #S = 3 := by
    rcases h with h|⟨_,_,_,h,_⟩
    · exact (hs h.1).elim
    · exact h
  obtain ⟨R,hR,e⟩ := h.balanced_size h3 hv
  exact ⟨R,hR,fun h => (hs h).elim,by rw [e,h3]⟩

/-- A dense hyperplane cut out by two coordinates determines the size. -/
theorem linear_shape {U : Submodule ℝ (Fin n → ℝ)} {k q : ℕ} (hU : finrank ℝ U = k+1)
    (hq : (points U 0).ncard = 2*q) {a b : Fin n} {e : ℝ} (he : Sign e)
    (hr : finrank ℝ (U ⊓ LinearMap.ker (tie a b e) : Submodule ℝ (Fin n → ℝ)) + 1 = finrank ℝ U)
    (h : 5*2^k < 8*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard) :
    (2*q = 2^k ∨ ∃ f ≤ k, 2*q = 2^k + 2*2^f) ∨
    (3 ≤ k ∧ 4*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard = 3*2^k ∧
      (8*q = 3*2^k ∨ ∃ f R, f ≤ k-3 ∧ (R = 1 ∨ R = 2 ∨ R = 3 ∨ R = 4 ∨ R = 6) ∧
      8*q = 3*2^k + 8*(R*2^f))) := by
  set W := U ⊓ LinearMap.ker (tie a b e)
  have hk : finrank ℝ W = k := by omega
  obtain ⟨c⟩ := exists_chart W
  have cut := one_cut U a b he
  change (points U 0).ncard = (points W 0).ncard + _ at cut
  have side : (slice U (tie a b e) 2).ncard = 0 ∨ ∃ v, (∀ i, Sign (v i)) ∧
      (slice U (tie a b e) 2).ncard = (points W v).ncard := by
    rcases (slice U (tie a b e) 2).eq_empty_or_nonempty with z|⟨v,hv⟩
    · left; rw [z]; simp
    · exact .inr ⟨v,hv.1.2,by rw [slice_eq hv]⟩
  rcases frame c (by rwa [hk]) with ⟨hc,hw⟩|⟨S,hc,h3,hm,hw⟩
  · left
    rw [hk] at hw
    rcases side with s|⟨v,hv,s⟩
    · left; omega
    · right
      obtain ⟨R,_,hR,eq⟩ := coset c hc hv
      rw [hR rfl,one_mul,hk] at eq
      exact ⟨k - #(∅ : Finset c.I) - #(c.Fo ∅ v),(Nat.sub_le _ _).trans (Nat.sub_le _ _),by omega⟩
  · right
    rw [hk] at hw hm
    refine ⟨hm,hw,?_⟩
    rcases side with s|⟨v,hv,s⟩
    · left; omega
    · right
      obtain ⟨R,hR,_,eq⟩ := coset c hc hv
      rw [h3,hk] at eq
      exact ⟨k - 3 - #(c.Fo S v),R,Nat.sub_le _ _,hR,by omega⟩

end CubeSections.Signs
