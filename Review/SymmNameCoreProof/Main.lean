module

public import Review.SymmNameCoreProof.Flat
public import Review.SymmNameImplicationsProof.Main

@[expose] public section

/-! # Reduction of single-flat naming to spread cores -/

noncomputable section
namespace FiniteMath.SymmName
open Finset Module

/-- The relations of the projection are the relations supported on `Y`. -/
theorem relations_pick {t : ℕ} (Y : Finset (Fin t)) (D : Submodule ℚ (Fin t → ℚ)) (φ : Fin Y.card → ℚ) :
    (∀ v ∈ D.map (pick (Y.orderEmbOfFin rfl)), φ ⬝ᵥ v = 0) ↔
      ∃ ψ ∈ perp D, (∀ i ∉ Y, ψ i = 0) ∧ pick (Y.orderEmbOfFin rfl) ψ = φ := by
  classical
  set g := Y.orderEmbOfFin rfl with hg
  have hr : ∀ i, i ∈ Y ↔ i ∈ Set.range g := fun i => by rw [hg, range_orderEmbOfFin]; rfl
  have key : ∀ ψ : Fin t → ℚ, (∀ i ∉ Y, ψ i = 0) → ∀ v, ψ ⬝ᵥ v = pick g ψ ⬝ᵥ pick g v := by
    intro ψ h v
    have h1 : ∑ i ∈ Y, ψ i * v i = ψ ⬝ᵥ v :=
      sum_subset (subset_univ _) fun i _ hi => by rw [h i hi, zero_mul]
    rw [← h1]
    refine (sum_bij (fun j _ => g j) (fun j _ => (hr _).2 ⟨j, rfl⟩) (fun a _ b _ h => g.injective h)
      (fun i hi => ?_) fun _ _ => rfl).symm
    obtain ⟨j, rfl⟩ := (hr i).1 hi
    exact ⟨j, mem_univ _, rfl⟩
  constructor
  · intro h
    obtain ⟨ψ', hψ'⟩ := pick_surj g.injective φ
    let ψ : Fin t → ℚ := fun i => if i ∈ Y then ψ' i else 0
    have h0 : ∀ i ∉ Y, ψ i = 0 := fun i hi => ite_eq_right hi
    have h1 : pick g ψ = φ := by
      rw [← hψ']; funext j
      exact ite_eq_left ((hr _).2 ⟨j, rfl⟩)
    refine ⟨ψ, mem_perp.2 fun v hv => ?_, h0, h1⟩
    rw [key ψ h0, h1]; exact h _ ⟨v, hv, rfl⟩
  · rintro ⟨ψ, h, h0, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [← key ψ h0]; exact mem_perp.1 h v hv

/-- Single-flat naming for the flats with property `C`. -/
def SingleNaming (C : ∀ t : ℕ, AffineSubspace ℚ (Fin t → ℚ) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → Eventually (K := ℚ) ε fun t 𝒮 =>
    ∀ W : AffineSubspace ℚ (Fin t → ℚ), Closed W → C t W → ∃ S ∈ 𝒮, cost S W ≤ deficiency W + ε * t

theorem cost_bot {t : ℕ} (W : AffineSubspace ℚ (Fin t → ℚ)) :
    cost (⊥ : Submodule ℚ (Fin t → ℚ)) W = deficiency W + rate W := by
  unfold cost loss excess deficiency; rw [bot_inf_eq, finrank_bot]; push_cast; ring

theorem reduction (κ : ℕ → ℝ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (h : ∀ γ : ℝ, 0 < γ → SingleNaming fun t W =>
      γ * t ≤ rate W ∧ Core W ∧ Spread (κ t) (cubeSet W)) :
    SingleNaming fun _ _ => True := by
  classical
  intro ε hε
  set γ := ε/4 with hγ
  have γ0 : 0 < γ := by positivity
  obtain ⟨t₀, hC⟩ := h γ γ0 γ γ0
  choose! 𝒞 hsize hname using hC
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.1 (hκ.eventually_ge_atTop (1 + 1/γ))
  obtain ⟨T, hT⟩ := exists_nat_ge (max ((max t₀ s₁ : ℕ) / (2*γ)) (2/(3*γ)))
  refine ⟨max T 1, fun t ht => ?_⟩
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (le_max_right _ _).trans ht
  have hTt : (T:ℝ) ≤ t := by exact_mod_cast (le_max_left _ _).trans ht
  have hbig : ((max t₀ s₁ : ℕ):ℝ) ≤ 2*γ*t := by
    have := ((le_max_left _ _).trans hT).trans hTt
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hbig2 : 2 ≤ 3*γ*t := by
    have := ((le_max_right _ _).trans hT).trans hTt
    rw [div_le_iff₀ (by positivity)] at this; linarith
  -- the catalogue: a set `Y` of coordinates and a name on it
  let enc : (m : ℕ) → Finset (Submodule ℚ (Fin m → ℚ)) := fun m => insert ⊥ (if t₀ ≤ m then 𝒞 m else ∅)
  let 𝒮 : Finset (Submodule ℚ (Fin t → ℚ)) := (univ : Finset (Finset (Fin t))).biUnion fun Y =>
    (enc Y.card).image fun S => S.comap (pick (Y.orderEmbOfFin rfl))
  have henc : ∀ m ≤ t, ((enc m).card : ℝ) ≤ 2 ^ (γ * (t:ℝ)^2 + 1) := by
    intro m hm
    have h1 : ((enc m).card : ℝ) ≤ ((if t₀ ≤ m then 𝒞 m else ∅).card : ℝ) + 1 := by
      exact_mod_cast card_insert_le _ _
    have one : (1:ℝ) ≤ 2 ^ (γ * (t:ℝ)^2) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : ((if t₀ ≤ m then 𝒞 m else ∅).card : ℝ) ≤ 2 ^ (γ * (t:ℝ)^2) := by
      split_ifs with hm0
      · rcases Nat.eq_zero_or_pos (𝒞 m).card with h0 | h0
        · rw [h0]; push_cast; linarith
        · have h0' : (0:ℝ) < (𝒞 m).card := by exact_mod_cast h0
          have := (Real.logb_le_iff_le_rpow (by norm_num) h0').1 (hsize m hm0)
          refine this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          have : (m:ℝ) ≤ t := by exact_mod_cast hm
          gcongr
      · simp; positivity
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith
  refine ⟨𝒮, ?_, fun W hW _ => ?_⟩
  · have h1 : (𝒮.card : ℝ) ≤ 2^(t:ℝ) * 2 ^ (γ * (t:ℝ)^2 + 1) := by
      have : (𝒮.card : ℝ) ≤ ∑ Y : Finset (Fin t), (2:ℝ) ^ (γ * (t:ℝ)^2 + 1) := by
        have h2 : 𝒮.card ≤ ∑ Y : Finset (Fin t), (enc Y.card).card :=
          card_biUnion_le.trans (sum_le_sum fun Y _ => card_image_le)
        refine (show (𝒮.card : ℝ) ≤ ∑ Y : Finset (Fin t), ((enc Y.card).card : ℝ) by exact_mod_cast h2).trans
          (sum_le_sum fun Y _ => henc _ (by simpa using card_le_univ Y))
      simpa using this
    have hne : 0 < 𝒮.card := card_pos.2 ⟨_, mem_biUnion.2 ⟨∅, mem_univ _, mem_image_of_mem _ (mem_insert_self _ _)⟩⟩
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hne)]
    refine h1.trans ?_
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : 2 * (t:ℝ) ≤ 3*γ*t*t := mul_le_mul_of_nonneg_right hbig2 (by linarith)
    have e : ε = 4*γ := by rw [hγ]; ring
    rw [e]; nlinarith
  · obtain ⟨Y, k, hcore, -, hd, -, hcost⟩ := core_exists W hW
    set g := Y.orderEmbOfFin rfl
    set W₀ := W.map (pick g).toAffineMap with hW₀
    have hcl : Closed W₀ := closed_pick _ W hW
    have hYt : (Y.card : ℝ) ≤ t := by exact_mod_cast (show Y.card ≤ t by simpa using card_le_univ Y)
    suffices ∃ S ∈ enc Y.card, cost S W₀ ≤ deficiency W₀ + 2*γ*t by
      obtain ⟨S, hS, hS'⟩ := this
      refine ⟨S.comap (pick g), mem_biUnion.2 ⟨Y, mem_univ _, mem_image_of_mem _ hS⟩, ?_⟩
      rw [hcost]
      have e : ε = 4*γ := by rw [hγ]; ring
      rw [e]; nlinarith [mul_pos γ0 (show (0:ℝ) < t by linarith)]
    by_cases hr : rate W₀ < 2*γ*t
    · exact ⟨⊥, mem_insert_self _ _, by rw [cost_bot]; linarith⟩
    push Not at hr
    have hm : (rate W₀ : ℝ) ≤ Y.card := (rate_le W₀).trans (by exact_mod_cast dim_le W₀)
    have hmax : max t₀ s₁ ≤ Y.card := by exact_mod_cast (hbig.trans hr).trans hm
    have hK := hs₁ Y.card ((le_max_right _ _).trans hmax)
    have hγi : 0 < 1/γ := by positivity
    obtain ⟨W', hle, hcl', hsp, hrate, -⟩ := spread_exists W₀ hcl (κ Y.card) (by linarith)
    have hloss : deficiency W₀ / (κ Y.card - 1) ≤ γ * Y.card := by
      rw [div_le_iff₀ (by linarith)]
      have h5 := deficiency_le W₀
      have h6 : 1 ≤ γ * (κ Y.card - 1) := by
        have := mul_le_mul_of_nonneg_left (show 1/γ ≤ κ Y.card - 1 by linarith) γ0.le
        rwa [mul_one_div_cancel γ0.ne'] at this
      nlinarith [(Nat.cast_nonneg Y.card : (0:ℝ) ≤ Y.card)]
    have hYγ : γ * Y.card ≤ γ * t := mul_le_mul_of_nonneg_left hYt γ0.le
    have hmt := (le_max_left t₀ s₁).trans hmax
    obtain ⟨S, hS, hS'⟩ := hname Y.card hmt W' hcl' ⟨by linarith, core_mono hle hcore, hsp⟩
    refine ⟨S, mem_insert_of_mem (by rw [ite_eq_left hmt]; exact hS), ?_⟩
    have := (transfer W' W₀ hcl' hcl hle S).2.2.1 _ hS'
    linarith

end FiniteMath.SymmName
