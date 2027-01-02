module

public import Review.LawOneProof.TinyRate

/-! A single well-conditioned deletion in all embeddings at the
polynomial scale needed by the lattice argument. Only the estimate for
the column module remains as a hypothesis. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset Filter JSS.Sparse JSS.Moving NumberField
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {K : Type*} [Field K] [NumberField K]
  {a : ι → K} {m n : ℕ}

theorem common_pivot {Y : Matrix (Fin m) (Fin (m+1)) ι}
    (h : ¬Balanced a (((m+1 : ℕ) : ℝ)^6) Y) :
    ∃ σ : K →+* ℂ, Tiny (σ ∘ a) (Fintype.card (K →+* ℂ)) Y := by
  let L := ((m+1 : ℕ) : ℝ)^6
  have hL : 0 < L := by unfold L; positivity
  unfold Balanced at h
  push Not at h
  obtain ⟨x,hx,hker,hbad⟩ := h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  let S (σ : K →+* ℂ) := univ.filter (fun i => ∃ j, L * ‖σ (x i)‖ < ‖σ (x j)‖)
  have hcover : univ ⊆ univ.biUnion S := by
    intro i _
    by_cases hi : x i = 0
    · let σ := Classical.arbitrary (K →+* ℂ)
      have h0 : σ (x k) ≠ 0 := (map_ne_zero σ).mpr hk
      exact mem_biUnion.mpr ⟨σ,mem_univ _,mem_filter.mpr ⟨mem_univ _,k,by
        simpa [hi] using norm_pos_iff.mpr h0⟩⟩
    obtain ⟨j,σ,hσ⟩ := hbad i hi
    rw [map_div₀,norm_div] at hσ
    exact mem_biUnion.mpr ⟨σ,mem_univ _,mem_filter.mpr ⟨mem_univ _,j,
      (lt_div_iff₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hi))).mp hσ⟩⟩
  obtain ⟨σ,_,hm⟩ := exists_max_image univ (fun σ => #(S σ)) univ_nonempty
  have hs : m+1 ≤ Fintype.card (K →+* ℂ) * #(S σ) := by
    have hc := (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hm))
    simpa using hc
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => ‖σ (x j)‖) univ_nonempty
  have hp : 0 < ‖σ (x j)‖ :=
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr (show x k ≠ 0 from hk))).trans_le (hj k (mem_univ _))
  let c : ℂ := L / ‖σ (x j)‖
  have hc : ‖c‖ = L / ‖σ (x j)‖ := by simp [c,Real.norm_eq_abs,abs_of_pos hL]
  let v := c • (σ ∘ x)
  have hv (i) : ‖v i‖ = L / ‖σ (x j)‖ * ‖σ (x i)‖ := by
    simp only [v,Pi.smul_apply,smul_eq_mul,norm_mul,Function.comp_apply,hc]
  refine ⟨σ,v,?_,?_,⟨j,?_⟩,hs.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  · rw [show v = _ from rfl,Matrix.mulVec_smul]
    have he : Y.map (σ ∘ a) *ᵥ (σ ∘ x) = 0 := by
      funext i
      simpa [mulVec,dotProduct,map_sum] using congrArg σ (congrFun hker i)
    rw [he,smul_zero]
  · intro i
    rw [hv]
    exact (mul_le_mul_of_nonneg_left (hj i (mem_univ _)) (div_nonneg hL.le hp.le)).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  · rw [hv]
    exact div_mul_cancel₀ _ hp.ne'
  · intro i hi
    obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hv,div_mul_eq_mul_div,div_le_one hp]
    exact hl.le.trans (hj _ (mem_univ _))

theorem balance_rate (ha : Function.Injective a) (two : Two w) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ p in moving w, ∀ m : ℕ, m+1 = p.2 →
      mass p.1 (fun Y : Matrix (Fin m) (Fin (m+1)) ι => ¬Balanced a (((m+1 : ℕ):ℝ)^6) Y) ≤ θ^p.2 := by
  let D := Fintype.card (K →+* ℂ)
  let e := (Fintype.equivFin (K →+* ℂ)).symm
  have h (i : Fin D) := tiny_rate ((e i).injective.comp ha) two D
  choose f hf hg hu using h
  have hD : 0 < D := Fintype.card_pos
  let : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  obtain ⟨j,_,hm⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (hg j)
  have habs := polynomial_absorption (hf j).le hθ (Nat.cast_nonneg (α := ℝ) D) 0
  refine ⟨θ,(hf j).trans hθ,hθ',?_⟩
  filter_upwards [eventually_all.mpr hu,tendsto_fst.eventually (eventually_positive w),
    tendsto_snd.eventually habs] with p he hv hn
  intro m hmn
  rcases p with ⟨v,n⟩
  dsimp only at he hv hn hmn ⊢
  subst n
  refine (mass_union_le hv.1 _ (fun i : Fin D => Tiny (m := m) (n := m+1) (e i ∘ a) D)
    ?_ (b := (f j)^(m+1)) ?_).trans ?_
  · intro Y hY
    obtain ⟨σ,hσ⟩ := common_pivot hY
    obtain ⟨i,rfl⟩ := e.surjective σ
    exact ⟨i,hσ⟩
  · intro i
    exact (he i m rfl).trans (pow_le_pow_left₀ (hf i).le (hm i (mem_univ _)) _)
  · simpa using hn

/-- An estimate solely on the integral column module. -/
def Denominators (a : ι → K) (w : ι → ℝ) : Prop :=
  ∀ ρ : ℝ, 1 < ρ → ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ᶠ p in moving w, ∀ m : ℕ, m+1 = p.2 →
    mass p.1 (fun Y : Matrix (Fin m) (Fin (m+1)) ι => full a Y ∧ ¬Clears a (ρ^p.2) Y) ≤ α^p.2

theorem rect_of_denom (ha : Function.Injective a) (two : Two w)
    (den : Denominators a w) : RectEstimate a w := by
  intro ρ hρ
  obtain ⟨α,hα,hα1,hden⟩ := den ρ hρ
  obtain ⟨β,hβ,hβ1,hbal⟩ := balance_rate ha two
  let s := max α β
  have hs : 0 < s := hα.trans_le (le_max_left _ _)
  obtain ⟨θ,hθ,hθ1⟩ := exists_between (max_lt hα1 hβ1)
  have hθ0 := hs.trans hθ
  have ht : Real.sqrt θ < 1 := by nlinarith [Real.sq_sqrt hθ0.le]
  have hsize := polynomial_absorption zero_le_one hρ (C := 1) zero_le_one 6
  have habs := polynomial_absorption hs.le hθ (C := 2) (by norm_num) 0
  refine ⟨Real.sqrt θ,Real.sqrt_pos.mpr hθ0,ht,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),hden,hbal,tendsto_snd.eventually hsize,
    tendsto_snd.eventually habs,tendsto_snd.eventually (eventually_ge_atTop 1)]
    with p hv hd hb hL hn hpos
  rcases p with ⟨v,_|m⟩
  · dsimp only at hpos
    omega
  dsimp only at hv hd hb hL hn ⊢
  rw [Real.sq_sqrt hθ0.le]
  have hnum : ((m+1 : ℕ):ℝ)^6 ≤ ρ^(m+1) := by
    simp only [one_mul,one_pow,mul_one] at hL
    refine le_trans ?_ hL
    gcongr
    linarith
  refine (mass_mono hv.1 ?_).trans ((mass_or_le hv.1 _ _).trans
    ((add_le_add (hd m rfl) (hb m rfl)).trans ?_))
  · intro Y hY
    by_cases h : Clears a (ρ^(m+1)) Y
    · right
      intro hgood
      refine hY.2 ⟨?_,h⟩
      intro x hx hk
      obtain ⟨i,hi,hx⟩ := hgood x hx hk
      exact ⟨i,hi,fun j σ => (hx j σ).trans hnum⟩
    · exact Or.inl ⟨hY.1,h⟩
  · have h₁ : α^(m+1) ≤ s^(m+1) := pow_le_pow_left₀ hα.le (le_max_left _ _) _
    have h₂ : β^(m+1) ≤ s^(m+1) := pow_le_pow_left₀ hβ.le (le_max_right _ _) _
    refine (add_le_add h₁ h₂).trans ?_
    simpa only [pow_zero,mul_one,two_mul] using hn

end JSS.Proper.SquareProof
