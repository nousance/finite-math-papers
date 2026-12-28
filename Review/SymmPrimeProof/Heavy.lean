module

public import Review.SymmPrimeProof.Fejer
public import Review.SymmCountRecoveryProof.Recover

@[expose] public section

/-! # Heavy restrictions are few, and recovery of a dictionary from a short sample -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmPrime
open FiniteMath.SymmCount FiniteMath.SymmNaming Finset Module Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime]

theorem SpreadMod_mono {G : Type} [AddCommGroup G] [Fintype G] {K K' : ℝ} (K0 : 0 < K) (h : K ≤ K')
    {μ : G → ℝ} (hs : SpreadMod q K μ) : SpreadMod q K' μ := by
  intro H hH x
  refine (hs H hH x).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have q1 : (1:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have h0 : 0 ≤ Real.logb q H.index := Real.logb_nonneg q1 (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 H.index_ne_zero_of_finite)
  rw [neg_div, neg_div, neg_le_neg_iff]
  gcongr

/-- The point `y - y₀` in the direction of `Y`. -/
def anchored {t : ℕ} {Y : Finset (Fin t → ℤ)} {y₀ : Fin t → ℤ} (hy₀ : y₀ ∈ Y) (y : Y) :
    direction q (red q t) Y :=
  ⟨red q t y.1 - red q t y₀, Submodule.subset_span ⟨y.1, y.2, y₀, hy₀, rfl⟩⟩

theorem anchored_spread {t : ℕ} {K : ℝ} {Y : Finset (Fin t → ℤ)} {y₀ : Fin t → ℤ} (hy₀ : y₀ ∈ Y)
    (hs : SpreadOn q K (red q t) Y) (H : Submodule (ZMod q) (direction q (red q t) Y))
    (a : direction q (red q t) Y) :
    ((univ.filter fun y : Y => anchored (q := q) hy₀ y - a ∈ H).card : ℝ) ≤
      (2:ℝ)^(-((finrank (ZMod q) (direction q (red q t) Y) : ℝ) - finrank (ZMod q) H) / K) * Y.card := by
  have h := hs (H.map (direction q (red q t) Y).subtype) (a.1 + red q t y₀)
  have e1 : (H.map (direction q (red q t) Y).subtype ⊓ direction q (red q t) Y : Submodule _ _) = H.map (direction q (red q t) Y).subtype :=
    inf_eq_left.2 (Submodule.map_subtype_le _ _)
  have e2 : finrank (ZMod q) (H.map (direction q (red q t) Y).subtype) = finrank (ZMod q) H :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ Subtype.val_injective H).symm
  rw [e1, e2] at h
  refine le_trans (Nat.cast_le.2 ?_) h
  refine card_le_card_of_injOn (fun y => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro y hy
  have h1 := (mem_filter.1 (mem_coe.1 hy)).2
  refine mem_coe.2 (mem_filter.2 ⟨y.2, ⟨_, h1, ?_⟩⟩)
  change red q t y.1 - red q t y₀ - a.1 = _
  abel

/-- The heavy functionals of Lemma D.7. -/
def HeavyAt {t : ℕ} {Y : Finset (Fin t → ℤ)} {y₀ : Fin t → ℤ} (hy₀ : y₀ ∈ Y)
    (f : Module.Dual (ZMod q) (direction q (red q t) Y)) : Prop :=
  f ≠ 0 ∧ 2/(q:ℝ) * Y.card ≤ ((univ.filter fun y : Y => f (anchored hy₀ y) = 0).card : ℝ)

theorem heavy_few {C : ℕ} (hFR : FreimanRuzsa q C) (K : ℝ) (hK : 1 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℕ) (Y : Finset (Fin t → ℤ)) (y₀ : Fin t → ℤ) (hy₀ : y₀ ∈ Y),
      SpreadOn q K (red q t) Y →
      (Nat.card {f : Module.Dual (ZMod q) (direction q (red q t) Y) // HeavyAt hy₀ f} : ℝ) ≤
        (2:ℝ)^(A * (t / Real.logb 2 (t+2))) := by
  have q1 : (1:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have q0 : (0:ℝ) < q := by linarith
  have lq : 0 < Real.logb 2 q := logp_pos
  obtain ⟨c, hc⟩ := collision_growth q C hFR
  obtain ⟨C₁, C₁0, hT⟩ := logT_pow_le (2*c+1) 1 one_pos
  set Cc : ℝ := 4*(8 + Real.logb 2 q)*(8*K)^(2*c) with hCc
  have Cc0 : 0 ≤ Cc := by positivity
  refine ⟨1 + Cc*C₁, by positivity, fun t Y y₀ hy₀ hs => ?_⟩
  set D := direction q (red q t) Y with hD
  set d := finrank (ZMod q) D with hd
  have hdt : (d:ℝ) ≤ t := by
    have := Submodule.finrank_le D
    rw [Module.finrank_fin_fun] at this; exact_mod_cast this
  letI : Fintype (Module.Dual (ZMod q) D) := by
    have : Finite (Module.Dual (ZMod q) D) := Module.finite_of_finite (ZMod q)
    exact Fintype.ofFinite _
  set F : Finset (Module.Dual (ZMod q) D) := univ.filter fun f => HeavyAt hy₀ f with hF
  have cF : Nat.card {f : Module.Dual (ZMod q) D // HeavyAt hy₀ f} = F.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [cF]
  rcases F.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp; positivity
  have t1 : 1 ≤ t := by
    by_contra h
    have h : t = 0 := by omega
    obtain ⟨f, hf⟩ := hne
    refine (mem_filter.1 hf).2.1 (LinearMap.ext fun x => ?_)
    have : x = 0 := by subst h; exact Subtype.ext (Subsingleton.elim _ _)
    rw [this]; simp
  have tR : (1:ℝ) ≤ t := by exact_mod_cast t1
  set T := Real.logb 2 ((t:ℝ)+2) with hTd
  have T1 : 1 ≤ T := one_le_logT t
  have T0 : 0 < T := by linarith
  set K' := K*T with hK'
  have KK : K ≤ K' := by rw [hK']; nlinarith
  have K'1 : 1 ≤ K' := hK.trans KK
  have K'T : T ≤ K' := by rw [hK']; nlinarith
  obtain ⟨j, hj, hg⟩ := hc K' (1/4) K'1 (by norm_num) (by norm_num)
  have hm : GrowthAt q K' (2^j) := by
    intro W _ _ _ μ h1 h2
    refine (hg W μ h1 h2).trans (le_of_eq ?_)
    push_cast; rfl
  obtain ⟨P, hPF, hP, cP, H, a, ha, sH⟩ := spread_piece q K' (by linarith)
    (id : Module.Dual (ZMod q) D → _) F hne
  have cV : Real.logb q (Fintype.card (Module.Dual (ZMod q) D)) = d := by
    have h1 : Nat.card (Module.Dual (ZMod q) D) = q ^ d := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod, Subspace.dual_finrank_eq]
    rw [← Nat.card_eq_fintype_card, h1, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one q1, mul_one]
  rw [cV] at cP
  have Y0 : (0:ℝ) < Y.card := by exact_mod_cast card_pos.2 ⟨y₀, hy₀⟩
  have cY : (univ : Finset Y).card = Y.card := by rw [card_univ, Fintype.card_coe]
  let B : Module.Dual (ZMod q) D →+ D →+ ZMod q :=
    AddMonoidHom.mk' (fun f => f.toAddMonoidHom) (fun f g => by ext x; rfl)
  -- the points are spread in the whole space
  have hmem : ∀ y : Y, anchored (q := q) hy₀ y - 0 ∈ (⊤ : Submodule (ZMod q) D).toAddSubgroup :=
    fun _ => trivial
  have sY : SpreadMod q K' (labelLaw (fun y : (univ : Finset Y) =>
      (⟨anchored (q := q) hy₀ y.1 - 0, hmem y.1⟩ : (⊤ : Submodule (ZMod q) D).toAddSubgroup))
      (fun _ => (1:ℝ) / (univ : Finset Y).card)) := by
    refine SpreadMod_mono (by linarith) KK ?_
    refine spreadMod_of (fun _ : (univ : Finset Y) => (1:ℝ) / (univ : Finset Y).card)
      (fun y => anchored (q := q) hy₀ y.1) K ⊤ (fun H a => ?_) 0 (fun y => hmem y.1)
    rw [sum_const, nsmul_eq_mul, mul_one_div, cY, div_le_iff₀ Y0, inf_top_eq, finrank_top]
    refine le_trans (Nat.cast_le.2 ?_) (anchored_spread hy₀ hs H a)
    exact card_le_card_of_injOn (fun y => y.1) (fun y hy => mem_coe.2 (mem_filter.2 ⟨mem_univ _,
      (mem_filter.1 (mem_coe.1 hy)).2⟩)) (fun _ _ _ _ h => Subtype.ext h)
  have key := pieces_image hm B id (fun y : Y => anchored (q := q) hy₀ y) P univ hP
    ⟨⟨y₀, hy₀⟩, mem_univ _⟩ H a ha sH _ 0 (fun y _ => hmem y) sY 0 (2/q) (by
      rw [mul_div_cancel₀ _ q0.ne']; norm_num) (by
      rw [cY]
      have e : ((P ×ˢ (univ : Finset Y)).filter fun x => B (id x.1) (anchored hy₀ x.2) = 0).card =
          ∑ f ∈ P, (univ.filter fun y : Y => f (anchored hy₀ y) = 0).card := by
        rw [← card_sigma]
        refine card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
        · intro x hx
          obtain ⟨h1, h2⟩ := mem_filter.1 hx
          exact mem_sigma.2 ⟨(mem_product.1 h1).1, mem_filter.2 ⟨mem_univ _, h2⟩⟩
        · intro x _ y _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · rintro ⟨f, y⟩ hx
          obtain ⟨h1, h2⟩ := mem_sigma.1 hx
          exact ⟨(f, y), mem_filter.2 ⟨mem_product.2 ⟨h1, mem_univ _⟩, (mem_filter.1 h2).2⟩, rfl⟩
      rw [e]; push_cast
      calc 2/(q:ℝ) * (P.card * Y.card) = ∑ _f ∈ P, 2/(q:ℝ) * Y.card := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun f hf => (mem_filter.1 (hPF hf)).2.2)
  have e1 : (q*(2/(q:ℝ))-1)/q = 1/q := by rw [mul_div_cancel₀ _ q0.ne']; norm_num
  rw [e1] at key
  -- the first factor embeds
  have cPH : P.card ≤ Nat.card (restrict B H (⊤ : Submodule (ZMod q) D).toAddSubgroup).range := by
    have h1 : Nat.card H ≤ Nat.card (restrict B H (⊤ : Submodule (ZMod q) D).toAddSubgroup).range := by
      refine Nat.card_le_card_of_injective
        (restrict B H (⊤ : Submodule (ZMod q) D).toAddSubgroup).rangeRestrict ?_
      intro f g h
      refine Subtype.ext (LinearMap.ext fun x => ?_)
      exact DFunLike.congr_fun (congrArg Subtype.val h) ⟨x, trivial⟩
    refine le_trans ?_ h1
    rw [Nat.card_eq_fintype_card, ← card_univ, ← card_attach]
    refine card_le_card_of_injOn (fun f => ⟨f.1 - a, ha f.1 f.2⟩) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro f _ g _ h
    exact Subtype.ext (sub_left_injective (congrArg Subtype.val h))
  have R0 : (0:ℝ) < Nat.card (restrict B H (⊤ : Submodule (ZMod q) D).toAddSubgroup).range := by
    exact_mod_cast Nat.card_pos
  rw [Real.logb_le_iff_le_rpow one_lt_two R0] at key
  have hcost : cost (2^j) (1/q) ≤ Cc * (C₁ * (t/T)) := by
    unfold cost
    rw [one_div_one_div]
    push_cast
    have j1 : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ one_le_two
    have h1 : 8*(2:ℝ)^j + ((2:ℝ)^j)^2*Real.logb 2 q ≤ (8+Real.logb 2 q)*((2:ℝ)^j)^2 := by nlinarith
    have h2 : ((2:ℝ)^j)^2 ≤ (8*K)^(2*c) * T^(2*c) := by
      have h3 : 2*K'/(1/4) = 8*K*T := by rw [hK']; ring
      rw [h3] at hj
      calc ((2:ℝ)^j)^2 ≤ ((8*K*T)^c)^2 := by gcongr
        _ = _ := by rw [← pow_mul, mul_comm c 2, mul_pow]
    have h4 : T^(2*c) ≤ C₁*(t/T) := by
      have := hT t t1
      rw [Real.rpow_one] at this
      rw [← mul_div_assoc, le_div_iff₀ T0, ← pow_succ]; exact this
    calc 4*(8*(2:ℝ)^j + ((2:ℝ)^j)^2*Real.logb 2 q) ≤ 4*((8+Real.logb 2 q)*((8*K)^(2*c) * T^(2*c))) := by
          have := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 8+Real.logb 2 q)
          linarith
      _ = Cc*T^(2*c) := by rw [hCc]; ring
      _ ≤ _ := by gcongr
  have h5 : (F.card : ℝ) ≤ (2:ℝ)^((d:ℝ)/K') * P.card := by
    have h6 : (0:ℝ) < (2:ℝ)^((d:ℝ)/K') := by positivity
    rw [neg_div, Real.rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_iff₀ h6] at cP
    linarith
  calc (F.card : ℝ) ≤ (2:ℝ)^((d:ℝ)/K') * (2:ℝ)^cost (2^j) (1/q) :=
        h5.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.2 cPH).trans key) (by positivity))
    _ = (2:ℝ)^((d:ℝ)/K' + cost (2^j) (1/q)) := (Real.rpow_add two_pos _ _).symm
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : (d:ℝ)/K' ≤ t/T := by gcongr
        calc _ ≤ t/T + Cc*(C₁*(t/T)) := add_le_add this hcost
          _ = _ := by ring

theorem anchored_light {t : ℕ} {K : ℝ} {Y : Finset (Fin t → ℤ)} {y₀ : Fin t → ℤ} (K0 : 0 < K)
    (hy₀ : y₀ ∈ Y) (hs : SpreadOn q K (red q t) Y)
    (f : Module.Dual (ZMod q) (direction q (red q t) Y)) (hf : f ≠ 0) :
    ((univ.filter fun y : Y => f (anchored hy₀ y) = 0).card : ℝ) ≤ (2:ℝ)^(-1/K) * Y.card := by
  have h := anchored_spread hy₀ hs (LinearMap.ker f) 0
  have h1 : finrank (ZMod q) (LinearMap.ker f) + 1 = finrank (ZMod q) (direction q (red q t) Y) := by
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    have h3 : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]
      obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hf (LinearMap.ext hcon)
      intro c
      exact ⟨(c * (f x)⁻¹) • x, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]⟩
    rw [h3, finrank_top, Module.finrank_self] at h2
    omega
  have h4 : (finrank (ZMod q) (direction q (red q t) Y) : ℝ) = finrank (ZMod q) (LinearMap.ker f) + 1 := by
    exact_mod_cast h1.symm
  rw [h4] at h
  simp only [sub_zero, LinearMap.mem_ker, add_sub_cancel_left] at h
  exact h

/-- Theorem D.8. -/
theorem sampling {C : ℕ} (hFR : FreimanRuzsa q C) (hq : q ≠ 2) (K : ℝ) (hK : 1 ≤ K) :
    ∃ (g : ℕ → ℝ) (m : ℕ → ℕ → ℕ), Filter.Tendsto (fun t : ℕ => g t / t) Filter.atTop (nhds 0) ∧
      (∀ t N : ℕ, 1 ≤ N → (m t N : ℝ) ≤ Real.logb 2 N / Real.logb 2 ((q:ℝ)/2) + g t) ∧
      ∀ (t : ℕ) (𝒟 : Finset (Fin t → ZMod q)), 𝒟.Nonempty →
        ∀ Y : Finset (Fin t → ℤ), SpreadOn q K (red q t) Y → ∀ y₀ ∈ Y,
        ∃ y : Fin (m t 𝒟.card) → Fin t → ℤ, (∀ i, y i ∈ Y) ∧ ∀ h ∈ 𝒟,
          (∀ i, h ⬝ᵥ (red q t (y i) - red q t y₀) = 0) ↔ ∀ x ∈ direction q (red q t) Y, h ⬝ᵥ x = 0 := by
  have K0 : 0 < K := by linarith
  have q3 : (3:ℝ) ≤ q := by
    have h2 := (Fact.out : q.Prime).two_le
    exact_mod_cast (by omega : 3 ≤ q)
  set lam := Real.logb 2 ((q:ℝ)/2) with hlam
  have lam0 : 0 < lam := Real.logb_pos one_lt_two (by linarith)
  obtain ⟨A, A0, hA⟩ := heavy_few hFR K hK
  let e : ℕ → ℝ := fun t => K*(A*(t/Real.logb 2 (t+2)) + 2)
  have T0 : ∀ t : ℕ, 0 < Real.logb 2 ((t:ℝ)+2) := fun t => by
    have := one_le_logT t; unfold logT at this; linarith
  have e0 : ∀ t, 0 ≤ e t := fun t => by have := T0 t; positivity
  refine ⟨fun t => (2/lam + 2 + 2*K) + K*A*(t/Real.logb 2 (t+2)),
    fun t N => max ⌈(Real.logb 2 N + 2)/lam⌉₊ ⌈e t⌉₊, ?_, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun t : ℕ => (2/lam + 2 + 2*K)/(t:ℝ) + K*A*(1/Real.logb 2 ((t:ℝ)+2)))
        Filter.atTop (nhds (0 + K*A*0)) := by
      refine (tendsto_const_div_atTop_nhds_zero_nat _).add (Filter.Tendsto.const_mul _ ?_)
      have h2 : Filter.Tendsto (fun t : ℕ => Real.logb 2 ((t:ℝ)+2)) Filter.atTop Filter.atTop :=
        (Real.tendsto_logb_atTop one_lt_two).comp
          (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact h2.inv_tendsto_atTop.congr fun t => by rw [one_div]; rfl
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have t0 : (0:ℝ) < t := by exact_mod_cast ht
    have := T0 t
    field_simp
  · intro t N hN
    have l0 : 0 ≤ Real.logb 2 N := Real.logb_nonneg one_lt_two (by exact_mod_cast hN)
    have a1 : (⌈(Real.logb 2 N + 2)/lam⌉₊ : ℝ) ≤ (Real.logb 2 N + 2)/lam + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have a2 : (⌈e t⌉₊ : ℝ) ≤ e t + 1 := (Nat.ceil_lt_add_one (e0 t)).le
    have a3 : 0 ≤ Real.logb 2 N/lam := by positivity
    have a4 : 0 ≤ K*A*(t/Real.logb 2 (t+2)) := by have := T0 t; positivity
    have a5 : 0 ≤ 2/lam := by positivity
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · have e1 := add_div (Real.logb 2 (N:ℝ)) 2 lam
      change _ ≤ Real.logb 2 (N:ℝ) / lam + ((2/lam + 2 + 2*K) + K*A*(t/Real.logb 2 (t+2)))
      linarith
    · have : e t = K*A*(t/Real.logb 2 (t+2)) + 2*K := by simp only [e]; ring
      change _ ≤ Real.logb 2 (N:ℝ) / lam + ((2/lam + 2 + 2*K) + K*A*(t/Real.logb 2 (t+2)))
      linarith
  · intro t 𝒟 hD Y hs y₀ hy₀
    set m := max ⌈(Real.logb 2 (𝒟.card : ℝ) + 2)/lam⌉₊ ⌈e t⌉₊ with hm
    haveI : Nonempty Y := ⟨⟨y₀, hy₀⟩⟩
    have N0 : (0:ℝ) < 𝒟.card := by exact_mod_cast hD.card_pos
    let res : (Fin t → ZMod q) → Module.Dual (ZMod q) (direction q (red q t) Y) := fun h =>
      { toFun := fun x => h ⬝ᵥ x.1
        map_add' := fun a b => dotProduct_add _ _ _
        map_smul' := fun a b => dotProduct_smul _ _ _ }
    have hfin : Finite (Module.Dual (ZMod q) (direction q (red q t) Y)) := Module.finite_of_finite (ZMod q)
    set M := Nat.card {f : Module.Dual (ZMod q) (direction q (red q t) Y) // HeavyAt hy₀ f} with hM
    have hmR1 : (Real.logb 2 (𝒟.card : ℝ) + 2) ≤ lam*m := by
      have : (Real.logb 2 (𝒟.card : ℝ) + 2)/lam ≤ m :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ _))
      rw [div_le_iff₀ lam0] at this; linarith
    have hmR2 : A*(t/Real.logb 2 (t+2)) + 2 ≤ m/K := by
      have : e t ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
      rw [le_div_iff₀ K0]; simp only [e] at this; linarith
    have small1 : (𝒟.card : ℝ) * (2/(q:ℝ))^m ≤ 1/4 := by
      have e1 : 2/(q:ℝ) = (2:ℝ)^(-lam) := by
        rw [Real.rpow_neg two_pos.le, hlam, Real.rpow_logb two_pos (by norm_num) (by linarith), inv_div]
      have e2 : (𝒟.card : ℝ) = (2:ℝ)^(Real.logb 2 (𝒟.card : ℝ)) :=
        (Real.rpow_logb two_pos (by norm_num) N0).symm
      rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      calc (𝒟.card : ℝ) * (2:ℝ)^(-lam*m) = (2:ℝ)^(Real.logb 2 (𝒟.card : ℝ) + -lam*m) := by
            rw [Real.rpow_add two_pos, ← e2]
        _ ≤ (2:ℝ)^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 1/4 := by rw [Real.rpow_neg two_pos.le]; norm_num
    have small2 : (M : ℝ) * ((2:ℝ)^(-1/K))^m ≤ 1/4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      calc (M : ℝ) * (2:ℝ)^(-1/K*m) ≤ (2:ℝ)^(A*(t/Real.logb 2 (t+2))) * (2:ℝ)^(-1/K*m) := by
            gcongr; exact hA t Y y₀ hy₀ hs
        _ = (2:ℝ)^(A*(t/Real.logb 2 (t+2)) + -1/K*m) := (Real.rpow_add two_pos _ _).symm
        _ ≤ (2:ℝ)^(-2:ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have : -1/K*(m:ℝ) = -(m/K) := by ring
            rw [this]; linarith
        _ = 1/4 := by rw [Real.rpow_neg two_pos.le]; norm_num
    have good0 : ∀ h, res h = 0 ↔ ∀ x ∈ direction q (red q t) Y, h ⬝ᵥ x = 0 := fun h =>
      ⟨fun h0 x hx => LinearMap.congr_fun h0 ⟨x, hx⟩, fun h0 => LinearMap.ext fun x => h0 x.1 x.2⟩
    obtain ⟨ys, hys⟩ := sample_exists (Y := Y) 𝒟 (fun h y => res h (anchored hy₀ y) = 0)
      (fun h => res h = 0) res (2/(q:ℝ)) ((2:ℝ)^(-1/K)) M m (by positivity) (by positivity)
      (fun h _ h0 y => by rw [h0]; rfl)
      (fun h _ h0 => by
        rw [Fintype.card_coe]; convert anchored_light K0 hy₀ hs (res h) h0)
      (fun h h' hh y => by rw [hh])
      (by
        rw [hM, ← Set.ncard_coe_finset]
        have : Nat.card {f : Module.Dual (ZMod q) (direction q (red q t) Y) // HeavyAt hy₀ f} =
            Set.ncard {f | HeavyAt hy₀ f} := rfl
        rw [this]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        intro f hf
        obtain ⟨h, hh, rfl⟩ := mem_image.1 (mem_coe.1 hf)
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hh
        refine ⟨h1, ?_⟩
        rw [Fintype.card_coe] at h2
        convert h2)
      (by linarith)
    refine ⟨fun i => (ys i).1, fun i => (ys i).2, fun h hh => ?_⟩
    rw [← good0, ← hys h hh]
    rfl

end FiniteMath.SymmPrime
