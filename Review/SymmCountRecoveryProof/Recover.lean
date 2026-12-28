module

public import Review.SymmCountRecoveryProof.Param

@[expose] public section

/-! # Recovering the true equations from a short sample (Paper 11, Lemma 7.6) -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

/-- The union bound: some ordered sample is passed by exactly the true equations. -/
theorem sample_exists {Y H R : Type} [Fintype Y] [Nonempty Y] (D : Finset H) (z : H → Y → Prop)
    (good : H → Prop) (restr : H → R) (δ ρ : ℝ) (M m : ℕ) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (htrue : ∀ h ∈ D, good h → ∀ y, z h y)
    (hlight : ∀ h ∈ D, ¬ good h → ((univ.filter (z h)).card : ℝ) ≤ ρ * Fintype.card Y)
    (hres : ∀ h h', restr h = restr h' → ∀ y, z h y ↔ z h' y)
    (hM : ((D.filter fun h => ¬ good h ∧ δ * Fintype.card Y ≤ (univ.filter (z h)).card).image
      restr).card ≤ M)
    (hsmall : D.card * δ ^ m + M * ρ ^ m < 1) :
    ∃ ys : Fin m → Y, ∀ h ∈ D, (∀ i, z h (ys i)) ↔ good h := by
  set n : ℝ := (Fintype.card Y : ℝ) with hn_def
  set Z : H → Finset Y := fun h => univ.filter (z h)
  let pass : H → Finset (Fin m → Y) := fun h => Fintype.piFinset fun _ => Z h
  have hpass : ∀ h, ((pass h).card : ℝ) = ((Z h).card : ℝ) ^ m := by
    intro h; simp [pass, Fintype.card_piFinset]
  set light := D.filter fun h => ¬ good h ∧ ¬ δ * n ≤ (Z h).card
  set heavy := D.filter fun h => ¬ good h ∧ δ * n ≤ (Z h).card
  -- representatives of heavy restrictions
  have hrep : ∀ r ∈ heavy.image restr, ∃ h ∈ heavy, restr h = r := by
    intro r hr; simpa using (Finset.mem_image.mp hr)
  choose rep hrepmem hrepeq using hrep
  set bad := light.biUnion pass ∪ (heavy.image restr).attach.biUnion (fun r => pass (rep r.1 r.2))
  have hn : 0 ≤ n := by positivity
  have hbad : (bad.card : ℝ) < n ^ m := by
    have h1 : ((light.biUnion pass).card : ℝ) ≤ D.card * (δ * n) ^ m := by
      calc ((light.biUnion pass).card : ℝ) ≤ ∑ h ∈ light, ((pass h).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _h ∈ light, (δ * n) ^ m := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [hpass]
            have := (Finset.mem_filter.mp hh).2.2
            exact pow_le_pow_left₀ (by positivity) (le_of_lt (not_le.mp this)) m
        _ = light.card * (δ * n) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ D.card * (δ * n) ^ m := by
            gcongr; exact Finset.filter_subset _ _
    have h2 : (((heavy.image restr).attach.biUnion (fun r => pass (rep r.1 r.2))).card : ℝ) ≤
        M * (ρ * n) ^ m := by
      calc (((heavy.image restr).attach.biUnion (fun r => pass (rep r.1 r.2))).card : ℝ)
          ≤ ∑ r ∈ (heavy.image restr).attach, ((pass (rep r.1 r.2)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ (heavy.image restr).attach, (ρ * n) ^ m := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [hpass]
            have hm := Finset.mem_filter.mp (hrepmem r.1 r.2)
            exact pow_le_pow_left₀ (by positivity) (hlight _ hm.1 hm.2.1) m
        _ = (heavy.image restr).card * (ρ * n) ^ m := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
        _ ≤ M * (ρ * n) ^ m := by gcongr
    have h3 : (bad.card : ℝ) ≤ D.card * (δ * n) ^ m + M * (ρ * n) ^ m := by
      calc (bad.card : ℝ) ≤ ((light.biUnion pass).card : ℝ) +
            (((heavy.image restr).attach.biUnion (fun r => pass (rep r.1 r.2))).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
        _ ≤ _ := add_le_add h1 h2
    have hnpos : 0 < n := by rw [hn_def]; exact_mod_cast Fintype.card_pos
    calc (bad.card : ℝ) ≤ D.card * (δ * n) ^ m + M * (ρ * n) ^ m := h3
      _ = (D.card * δ ^ m + M * ρ ^ m) * n ^ m := by ring
      _ < 1 * n ^ m := by gcongr
      _ = n ^ m := one_mul _
  have hlt : bad.card < (univ : Finset (Fin m → Y)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have := hbad
    rw [hn_def] at this
    exact_mod_cast this
  obtain ⟨ys, -, hys⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ys, fun h hD => ⟨fun hall => ?_, fun hg i => htrue h hD hg _⟩⟩
  by_contra hg
  have hp : ys ∈ pass h := by
    simp only [pass, Z, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hall
  apply hys
  by_cases hhv : δ * n ≤ (Z h).card
  · have hh : h ∈ heavy := Finset.mem_filter.mpr ⟨hD, hg, hhv⟩
    have hr : restr h ∈ heavy.image restr := Finset.mem_image_of_mem _ hh
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨restr h, hr⟩, Finset.mem_attach _ _, ?_⟩)
    simp only [pass, Z, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact (hres _ _ (hrepeq _ hr) _).mpr (hall i)
  · exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨hD, hg, hhv⟩, hp⟩)

set_option maxHeartbeats 2000000 in
/-- Recovery up to the cubic spread threshold. In the second union
bound, m/K₀ ≥ s/(2 T^9) still dominates the heavy count in bits. -/
theorem recover_param_cubic {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (A : ℝ) (hA : 0 ≤ A) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ (s r : ℕ), s₀ ≤ s → r ≤ s → ∀ (K₀ : ℝ), 0 < K₀ → K₀ ≤ 2*logT s^3 →
      ∀ (J : Type) [Fintype J] [Nonempty J] (L : Type) [AddCommGroup L] (_ : L ≃+ (Fin r → ℤ))
      (X : J → L), UnifSpread p K₀ X → AddSubgroup.closure (Set.range X) = ⊤ →
      ∀ (W : Type) (D : Finset W) (φ : W → L →+ ℤ), D.Nonempty →
        (∀ h ∈ D, ∀ j, |((φ h (X j) : ℤ) : ℝ)| ≤ (s:ℝ)^A) →
      ∀ m : ℕ, (Real.logb 2 D.card + 2)/(heavyExp c * Real.logb 2 s) ≤ m → s/logT s^6 ≤ m →
        ∃ ys : Fin m → J, ∀ h ∈ D, (∀ i, φ h (X (ys i)) = 0) ↔ φ h = 0 := by
  obtain ⟨C, hC, hheavy⟩ := heavy_param_cubic hc A hA
  obtain ⟨C₁, hC₁, hT⟩ := logT_pow_le 10 (1/2) (by norm_num)
  have ev : ∀ᶠ s : ℕ in Filter.atTop, 2*(C+2) ≤ logT s ∧ C₁ ≤ (s:ℝ)^(1/2:ℝ) ∧ 2 ≤ s := by
    have h0 : Filter.Tendsto (fun s : ℕ => (s:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun s : ℕ => logT s) Filter.atTop Filter.atTop :=
      (Real.tendsto_logb_atTop one_lt_two).comp (Filter.tendsto_atTop_add_const_right _ _ h0)
    have h2 : Filter.Tendsto (fun s : ℕ => (s:ℝ)^(1/2:ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp h0
    exact (h1.eventually_ge_atTop _).and ((h2.eventually_ge_atTop _).and (Filter.eventually_ge_atTop 2))
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨max 1 s₀, le_max_left _ _, ?_⟩
  intro s r hs hr K₀ K₀0 hK₀ J _ _ L _ e X hX hgen W D φ hD hval m hm₁ hm₂
  obtain ⟨g1, g2, g3⟩ := hs₀ s ((le_max_right _ _).trans hs)
  have hs1 : 1 ≤ s := by omega
  have s2 : (2:ℝ) ≤ s := by exact_mod_cast g3
  have s0 : (0:ℝ) < s := by linarith
  set T := logT s with hTdef
  have T1 : 1 ≤ T := one_le_logT s
  have T0 : 0 < T := by linarith
  have β0 := heavyExp_pos c
  set β := heavyExp c with hβ
  have l1 : 1 ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le one_lt_two s0, Real.rpow_one]; exact s2
  have hD0 : (0:ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hsT : 1 ≤ s/T^10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc T^10 ≤ C₁*(s:ℝ)^(1/2:ℝ) := hT s hs1
      _ ≤ (s:ℝ)^(1/2:ℝ)*(s:ℝ)^(1/2:ℝ) := by gcongr
      _ = s := by rw [← Real.rpow_add s0]; norm_num
  have zero_iff : ∀ h, φ h = 0 ↔ ∀ j, φ h (X j) = 0 := fun h => by
    constructor
    · intro h0 j; rw [h0]; rfl
    · intro h0
      refine AddMonoidHom.eq_of_eqOn_dense hgen ?_
      rintro _ ⟨j, rfl⟩
      exact h0 j
  have small1 : (D.card:ℝ) * ((s:ℝ)^(-β))^m ≤ 1/4 := by
    have h1 : Real.logb 2 D.card + 2 ≤ m*(β*Real.logb 2 s) := by
      rwa [div_le_iff₀ (by positivity)] at hm₁
    have h2 : ((s:ℝ)^(-β))^m = (2:ℝ)^(-(m*(β*Real.logb 2 s))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le]
      conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) s0]
      rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [h2]
    calc _ ≤ (D.card:ℝ) * (2:ℝ)^(-(Real.logb 2 D.card + 2)) := by
          gcongr
          · norm_num
      _ = 1/4 := by
          rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg two_pos.le,
            Real.rpow_logb two_pos (by norm_num) hD0, Real.rpow_neg two_pos.le,
            show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          field_simp; norm_num
  let G := (D.filter fun h => ¬ φ h = 0 ∧ (s:ℝ)^(-β) * Fintype.card J ≤
    (univ.filter fun j => φ h (X j) = 0).card).image φ
  have hG : (G.card : ℝ) ≤ (2:ℝ)^(C*(s/T^10)) := by
    refine hheavy s r hs1 hr K₀ K₀0 hK₀ J L e X hX hgen G ?_ ?_
    · intro f hf j
      obtain ⟨h, hh, rfl⟩ := mem_image.1 hf
      exact hval h (mem_filter.1 hh).1 j
    · intro f hf
      obtain ⟨h, hh, rfl⟩ := mem_image.1 hf
      exact (mem_filter.1 hh).2.2
  have small2 : (G.card:ℝ) * ((2:ℝ)^(-1/K₀))^m ≤ 1/4 := by
    have h1 : (C+2)*(s/T^10) ≤ m/K₀ := by
      calc (C+2)*(s/T^10) ≤ T/2*(s/T^10) := by gcongr; nlinarith
        _ = s/T^6/(2*T^3) := by field_simp
        _ ≤ m/(2*T^3) := by gcongr
        _ ≤ m/K₀ := by gcongr
    have h2 : ((2:ℝ)^(-1/K₀))^m = (2:ℝ)^(-(m/K₀)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [h2]
    calc _ ≤ (2:ℝ)^(C*(s/T^10)) * (2:ℝ)^(-(m/K₀)) := by gcongr
      _ = (2:ℝ)^(C*(s/T^10) - m/K₀) := by rw [← Real.rpow_add two_pos]; rfl
      _ ≤ (2:ℝ)^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      _ = 1/4 := by
        rw [Real.rpow_neg two_pos.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
  obtain ⟨ys, hys⟩ := sample_exists D (fun h j => φ h (X j) = 0) (fun h => φ h = 0) φ
    ((s:ℝ)^(-β)) ((2:ℝ)^(-1/K₀)) G.card m (by positivity) (by positivity)
    (fun h _ h0 j => by rw [h0]; rfl) (fun h _ h0 => by have := light_zero K₀ X hX (φ h) h0; convert this)
    (fun h h' hh j => by rw [hh]) (by convert le_refl G.card) (by linarith)
  exact ⟨ys, hys⟩

/-- Lemma 7.6 for labels in a free group of rank `r ≤ s`. -/
theorem recover_param {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (A : ℝ) (hA : 0 ≤ A) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ (s r : ℕ), s₀ ≤ s → r ≤ s → ∀ (K₀ : ℝ), 0 < K₀ → K₀ ≤ 2*logT s^2 →
      ∀ (J : Type) [Fintype J] [Nonempty J] (L : Type) [AddCommGroup L] (_ : L ≃+ (Fin r → ℤ))
      (X : J → L), UnifSpread p K₀ X → AddSubgroup.closure (Set.range X) = ⊤ →
      ∀ (W : Type) (D : Finset W) (φ : W → L →+ ℤ), D.Nonempty →
        (∀ h ∈ D, ∀ j, |((φ h (X j) : ℤ) : ℝ)| ≤ (s:ℝ)^A) →
      ∀ m : ℕ, (Real.logb 2 D.card + 2)/(heavyExp c * Real.logb 2 s) ≤ m → s/logT s^6 ≤ m →
        ∃ ys : Fin m → J, ∀ h ∈ D, (∀ i, φ h (X (ys i)) = 0) ↔ φ h = 0 := by
  obtain ⟨s₀,h₀,recov⟩ := recover_param_cubic hc A hA
  refine ⟨s₀,h₀,fun s r hs hr K k0 k2 => recov s r hs hr K k0 (k2.trans ?_)⟩
  have t := one_le_logT s
  gcongr
  norm_num

end FiniteMath.SymmCount
