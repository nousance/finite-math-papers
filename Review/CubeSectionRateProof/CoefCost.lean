module

public import Review.CubeSectionRateProof.Local
public import Review.CubeSectionRateProof.Normal

@[expose] public section
/-! # The lemmas in the form of the text -/

noncomputable section
namespace CubeRate
open Finset Filter
open scoped Classical Topology

/-- The bound with both factors, for a chosen list of tests and one vector equation. -/
theorem pay_twice_proof {h₀ r n : ℕ} {G : Type} [AddCommGroup G] (β : Fin r → ℚ)
    (l : Fin r → Fin h₀ → ℚ) (hl : LinearIndependent ℚ l) (w : Fin n → G)
    (c : Finset (Fin h₀) → Finset (Fin r) → G) :
    ((∑ x : Finset (Fin h₀), ∑ z : Finset (Fin r), if (∀ j,
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 0 ∨
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 1) then
        #(univ.filter fun y : Finset (Fin n) => ∑ e ∈ y, w e = c x z) else 0 : ℕ) : ℝ) / 2^(h₀+r+n) ≤
      (3/4)^r * ((maxHits w : ℝ) / 2^n) := by
  let g : Fin h₀ ↪ Ext (Fin h₀) (Fin r) := ⟨Sum.inl, Sum.inl_injective⟩
  let g' : Fin r ↪ Ext (Fin h₀) (Fin r) := ⟨Sum.inr, Sum.inr_injective⟩
  let lam : Fin r → Ext (Fin h₀) (Fin r) → ℚ := fun j => Sum.elim (l j) fun _ => 0
  have hf : Full lam univ (univ.map g) := by
    intro d hd t _
    rw [Fintype.linearIndependent_iff] at hl
    refine hl d ?_ t
    funext i
    have := hd (g i) (mem_map_of_mem g (mem_univ i))
    rw [Finset.sum_apply]
    exact this
  have h1 := chosen_count (fun j => g' j) β lam univ (univ.map g) hf
  have himg : (univ : Finset (Fin r)).image (fun j => g' j) = univ.map g' := by
    rw [map_eq_image]
  rw [himg, sum_powerset_map g, card_map, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : ∀ x : Finset (Fin h₀), #((univ.map g').powerset.filter fun y => ∀ p ∈ (univ : Finset (Fin r)),
      (if g' p ∈ y then 1 else 0) + (β p + ∑ i ∈ x.map g, lam p i) = 0 ∨
      (if g' p ∈ y then 1 else 0) + (β p + ∑ i ∈ x.map g, lam p i) = 1) =
      ∑ z : Finset (Fin r), if (∀ j,
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 0 ∨
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 1) then 1 else 0 := by
    intro x
    rw [card_filter, sum_powerset_map g']
    refine sum_congr rfl fun z _ => ?_
    have h3 : ∀ j, (g' j ∈ z.map g' ↔ j ∈ z) := fun j => mem_map' g'
    have h4 : ∀ j, ∑ i ∈ x.map g, lam j i = ∑ i ∈ x, l j i := fun j => by rw [sum_map]; rfl
    simp only [h3, h4, mem_univ, true_implies]
  have h5 : (∑ x : Finset (Fin h₀), ∑ z : Finset (Fin r), if (∀ j,
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 0 ∨
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 1) then
        #(univ.filter fun y : Finset (Fin n) => ∑ e ∈ y, w e = c x z) else 0) ≤
      (∑ x : Finset (Fin h₀), ∑ z : Finset (Fin r), if (∀ j,
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 0 ∨
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 1) then 1 else 0) * maxHits w := by
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun z _ => ?_
    split_ifs
    · rw [one_mul]; exact hits_le_max w _
    · simp
  set S := (∑ x : Finset (Fin h₀), ∑ z : Finset (Fin r), if (∀ j,
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 0 ∨
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 1) then 1 else 0) with hS
  have h1' : S * 2^r ≤ 3^r * 2^h₀ := by
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine sum_congr rfl fun x _ => ?_
    refine (h2 x).symm.trans ?_
    congr!
  have h6 : (S:ℝ) * 2^r ≤ 3^r * 2^h₀ := by exact_mod_cast h1'
  rw [div_le_iff₀ (by positivity)]
  refine (Nat.cast_le.mpr h5).trans ?_
  push_cast
  have h7 : (3/4:ℝ)^r * ((maxHits w : ℝ)/2^n) * 2^(h₀+r+n) = 3^r * 2^h₀ * maxHits w * (2^r/4^r) := by
    rw [div_pow, pow_add, pow_add]; field_simp
  have h8 : (4:ℝ)^r = 2^r*2^r := by rw [← mul_pow]; norm_num
  rw [h7, h8]
  have h9 : (2:ℝ)^r/(2^r*2^r) = 1/2^r := by field_simp
  rw [h9, mul_one_div, le_div_iff₀ (by positivity)]
  calc (S:ℝ) * maxHits w * 2^r = (S * 2^r) * maxHits w := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 2000000 in
/-- Few distinct weights, and few lists of integer coordinates for them. -/
theorem coefficient_cost_proof (HLO : InverseLO) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∀ P : ℝ, 1 ≤ P → P ≤ 2^39 * (k:ℝ)^(3/2:ℝ) → ∀ d : ℕ, d ≤ 2 * k →
      ∃ (g : ℕ) (𝒜 : Finset (Fin d → Fin g → ℤ)), (g:ℝ) ≤ C * (k:ℝ)^(1/4:ℝ) ∧
        Real.logb 2 #𝒜 ≤ C * (P^(2/3:ℝ) + (Real.logb 2 k)^2) ∧
        (∀ A ∈ 𝒜, ∀ j l, |A j l| ≤ k^2) ∧
        ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (w : Fin d → G), Function.Injective w →
          1/P ≤ (maxHits w : ℝ) / 2^d →
          (d:ℝ) ≤ (k:ℝ)^(1/4:ℝ) + C * P^(2/3:ℝ) ∧
          ∃ A ∈ 𝒜, ∃ (σ : Equiv.Perm (Fin d)) (γ : Fin g → G), ∀ j, w (σ j) = ∑ l, A j l • γ l := by
  obtain ⟨R, n₁, C₁, hn₁, hC₁, hStep⟩ := step_of_inverse HLO
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨36*C₁ + 30*R + 10, by positivity, ?_⟩
  have hL : ∀ c e : ℝ, 0 < e → ∀ᶠ k : ℕ in atTop, c * Real.logb 2 k ≤ (k:ℝ)^e := by
    intro c e he
    have h3 := (isLittleO_log_rpow_atTop he).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
    have h4 := (h3.const_mul_left (c / Real.log 2)).bound (show (0:ℝ) < 1 by norm_num)
    filter_upwards [h4] with k hk
    simp only [Function.comp, one_mul, Real.norm_eq_abs] at hk
    rw [abs_of_nonneg (show (0:ℝ) ≤ (k:ℝ)^e by positivity)] at hk
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hk)
    unfold Real.logb; ring
  have hbig : ∀ (c e : ℝ), 0 < e → ∀ᶠ k : ℕ in atTop, c ≤ (k:ℝ)^e := fun c e he =>
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [hL 1 (1/4) (by norm_num), hbig (2^39*C₁) (1/2) (by norm_num), hbig n₁ (1/4) (by norm_num),
    hbig (2^39) (3/4) (by norm_num), eventually_ge_atTop 2] with k hLk hk1 hk2 hk3 hk4 P hP1 hP2 d hdk
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1' : 1 ≤ k := by omega
  set L := Real.logb 2 k with hLdef
  rw [one_mul] at hLk
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_logb_iff_rpow_le (by norm_num) hk0, Real.rpow_one]; exact_mod_cast hk4
  have h2L : (2:ℝ)^L = k := Real.rpow_logb (by norm_num) (by norm_num) hk0
  have hP0 : 0 < P := by linarith
  set u := (k:ℝ)^(1/4:ℝ) with hu
  have hu1 : 1 ≤ u := hL1.trans hLk
  let G₀ := ⌈u⌉₊
  have hG₀u : u ≤ (G₀:ℝ) := Nat.le_ceil _
  have hG₀2 : (G₀:ℝ) ≤ 2*u := by linarith [Nat.ceil_lt_add_one (show 0 ≤ u by linarith)]
  have hG₀1 : 1 ≤ G₀ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hG₀n : n₁ ≤ G₀ := by exact_mod_cast hk2.trans hG₀u
  let t := ⌈2*L⌉₊
  have ht3 : (t:ℝ) ≤ 3*L := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*L by linarith)]
  let p : ℝ := (C₁*P)^(1/3:ℝ)
  have hp0 : 0 < p := Real.rpow_pos_of_pos (mul_pos hC₁0 hP0) _
  have hp3 : p^3 = C₁*P := by
    simp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hC₁0 hP0).le]; norm_num
  have hp2 : p^2 ≤ C₁ * P^(2/3:ℝ) := by
    have h1 : p^2 = C₁^(2/3:ℝ) * P^(2/3:ℝ) := by
      simp only [p]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hC₁0 hP0).le,
        ← Real.mul_rpow hC₁0.le hP0.le]
      norm_num
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc C₁^(2/3:ℝ) ≤ C₁^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hC₁ (by norm_num)
      _ = C₁ := Real.rpow_one _
  have hCP : C₁*P ≤ ((k^2 : ℕ):ℝ) := by
    push_cast
    have h1 : (k:ℝ)^(1/2:ℝ) * (k:ℝ)^(3/2:ℝ) = (k:ℝ)^2 := by
      rw [← Real.rpow_add hk0]; norm_num
    calc C₁*P ≤ C₁*(2^39*(k:ℝ)^(3/2:ℝ)) := by gcongr
      _ = (2^39*C₁) * (k:ℝ)^(3/2:ℝ) := by ring
      _ ≤ (k:ℝ)^(1/2:ℝ) * (k:ℝ)^(3/2:ℝ) := by gcongr
      _ = _ := h1
  have hP9 : P ≤ (G₀:ℝ)^9 := by
    have h1 : (k:ℝ)^(3/4:ℝ) * (k:ℝ)^(3/2:ℝ) = u^9 := by
      rw [hu, ← Real.rpow_add hk0, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
    calc P ≤ 2^39*(k:ℝ)^(3/2:ℝ) := hP2
      _ ≤ (k:ℝ)^(3/4:ℝ) * (k:ℝ)^(3/2:ℝ) := by gcongr
      _ = u^9 := h1
      _ ≤ _ := by gcongr
  have hdt : d < 2^t * G₀ := by
    have ht2 : (k:ℝ)^2 ≤ 2^t := by
      calc (k:ℝ)^2 = (2:ℝ)^(L*2) := by rw [Real.rpow_mul (by norm_num), h2L]; norm_num
        _ ≤ (2:ℝ)^(t:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have := Nat.le_ceil (2*L); linarith)
        _ = _ := Real.rpow_natCast _ _
    have ht2' : k^2 ≤ 2^t := by exact_mod_cast ht2
    have hk5 : 2 < k := by
      by_contra h
      have : k = 2 := by omega
      subst this
      have : ((2:ℕ):ℝ)^(3/4:ℝ) ≤ ((2:ℕ):ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      norm_num at this hk3
      linarith
    calc d ≤ 2*k := hdk
      _ < k^2 := by nlinarith
      _ ≤ 2^t := ht2'
      _ ≤ _ := Nat.le_mul_of_pos_right _ hG₀1
  -- the family
  have hfam : ∃ Bd : ℝ, 0 ≤ Real.logb 2 Bd ∧ Family (gg G₀ R t) d (k^2) P Bd ∧
      Real.logb 2 Bd ≤ (36*C₁ + 30*R + 10) * (P^(2/3:ℝ) + L^2) := by
    by_cases hdG : d < G₀
    · refine ⟨1, by rw [Real.logb_one], family_small t (Nat.one_le_pow _ _ hk1') hdG P, ?_⟩
      rw [Real.logb_one]; positivity
    · push Not at hdG
      by_cases hsmall : (d:ℝ)*√d ≤ 2*(C₁*P)
      · refine ⟨_, Real.logb_nonneg (by norm_num) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by linarith [(Nat.cast_nonneg (k^2) : (0:ℝ) ≤ ((k^2:ℕ):ℝ))]))) (Real.one_le_exp (by positivity))), families hStep hG₀n hG₀1 hP0 hP9 hC₁ hCP
          (Nat.one_le_pow _ _ hk1') hp0 hp3 t d hdt, ?_⟩
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
        have h1 : √(d:ℝ) ≤ 2*p := by
          by_contra h
          push Not at h
          have h3 : (√(d:ℝ))^3 = d*√d := by
            rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg _)]
          have h4 : (2*p)^3 < (√(d:ℝ))^3 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
          rw [h3, mul_pow, hp3] at h4
          have : 0 < C₁*P := mul_pos hC₁0 hP0
          linarith
        have h2 : Real.logb 2 (Real.exp (12*(p*√d))) ≤ 36 * p^2 := by
          rw [Real.logb, Real.log_exp, div_le_iff₀ (Real.log_pos (by norm_num))]
          have := Real.log_two_gt_d9
          have h5 : p*√(d:ℝ) ≤ p*(2*p) := by gcongr
          nlinarith [sq_nonneg p]
        have h3 : Real.logb 2 (((k^2 : ℕ):ℝ)+1) ≤ 3*L := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), mul_comm, Real.rpow_mul (by norm_num), h2L]
          have : ((k^2 + 1 : ℕ):ℝ) ≤ ((k^3 : ℕ):ℝ) := by
            apply Nat.cast_le.mpr
            have : 2*k^2 ≤ k^3 := by rw [pow_succ k 2, mul_comm]; exact Nat.mul_le_mul_left _ hk4
            have : 1 ≤ k^2 := Nat.one_le_pow _ _ hk1'
            omega
          push_cast at this ⊢
          exact_mod_cast this
        have h30 : 0 ≤ Real.logb 2 (((k^2 : ℕ):ℝ)+1) := Real.logb_nonneg (by norm_num) (by
          linarith [(Nat.cast_nonneg (k^2) : (0:ℝ) ≤ ((k^2:ℕ):ℝ))])
        have h4 : (t:ℝ)*(R*Real.logb 2 (((k^2 : ℕ):ℝ)+1)) ≤ 9*R*L^2 := by
          calc _ ≤ (3*L)*(R*(3*L)) := by gcongr
            _ = _ := by ring
        have e1 : 0 ≤ P^(2/3:ℝ) := by positivity
        have e2 : 0 ≤ L^2 := by positivity
        have e3 : (0:ℝ) ≤ R := Nat.cast_nonneg _
        calc _ ≤ 9*R*L^2 + 36*(C₁*P^(2/3:ℝ)) := by linarith
          _ ≤ _ := by nlinarith [mul_nonneg e3 e1, mul_nonneg e3 e2, mul_nonneg hC₁0.le e2]
      · refine ⟨1, by rw [Real.logb_one], ⟨∅, by simp, by simp, ?_⟩, by rw [Real.logb_one]; positivity⟩
        intro G _ _ W hW hW2
        exfalso
        apply hsmall
        have := distinct_le hStep hP0 W (hW ▸ hG₀n.trans hdG) (hW ▸ hG₀1.trans hdG) (by
          rw [hW]; exact hP9.trans (by gcongr)) (by rw [hW]; exact hW2)
        rwa [hW] at this
  obtain ⟨Bd, hBd1, ⟨ℱ, hℱ1, hℱ2, hℱ3⟩, hBd⟩ := hfam
  refine ⟨gg G₀ R t, (ℱ.filter fun S => #S = d).image (matOf d), ?_, ?_, ?_, ?_⟩
  · rw [gg_eq]; push_cast
    have : (R:ℝ)*t ≤ R*(3*u) := by gcongr; linarith
    have e3 : (0:ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith [mul_nonneg e3 (show 0 ≤ u by linarith), mul_nonneg hC₁0.le (show 0 ≤ u by linarith)]
  · refine le_trans ?_ hBd
    by_cases h0 : #((ℱ.filter fun S => #S = d).image (matOf d)) = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      exact hBd1
    · refine Real.logb_le_logb_of_le (by norm_num) (by positivity) (le_trans ?_ hℱ1)
      exact_mod_cast card_image_le.trans (card_filter_le _ _)
  · intro A hA j l
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
    unfold matOf
    rw [dite_eq_left hS2]
    exact_mod_cast (hℱ2 S hS1).2 _ (S.equivFin.symm (Fin.cast hS2.symm j)).2 l
  · intro G _ _ w hw hρ
    have hc : #(rng w) = d := by
      unfold rng; rw [card_image_of_injective _ hw]; simp
    have hset : (2:ℝ)^d ≤ P * setHits (rng w) := by
      have h1 : maxHits w ≤ setHits (rng w) := by
        have hb : Function.Bijective (fun j => (⟨w j, mem_rng w j⟩ : rng w)) := by
          refine ⟨fun a b h => hw (congrArg Subtype.val h), fun z => ?_⟩
          obtain ⟨j, _, hj⟩ := mem_image.mp z.2
          exact ⟨j, Subtype.ext hj⟩
        have := maxHits_equiv w (Equiv.ofBijective _ hb).symm
        refine this.trans (le_of_eq ?_)
        unfold setHits
        congr 1
        funext z
        exact congrArg Subtype.val ((Equiv.ofBijective _ hb).apply_symm_apply z)
      rw [div_le_div_iff₀ hP0 (by positivity), one_mul] at hρ
      have h2 : (maxHits w : ℝ) ≤ setHits (rng w) := by exact_mod_cast h1
      nlinarith
    constructor
    · by_cases hdG : d < G₀
      · have h3 : d + 1 ≤ G₀ := hdG
        have h4 : ((d:ℝ)) + 1 ≤ G₀ := by exact_mod_cast h3
        have h5 := Nat.ceil_lt_add_one (show 0 ≤ u by linarith)
        have : 0 ≤ (36*C₁ + 30*R + 10) * P^(2/3:ℝ) := by positivity
        linarith
      · push Not at hdG
        have h1 := distinct_le hStep hP0 (rng w) (hc.symm ▸ hG₀n.trans hdG) (hc.symm ▸ hG₀1.trans hdG) (by
          rw [hc]; exact hP9.trans (by gcongr)) (by rw [hc]; exact hset)
        rw [hc, ← hp3] at h1
        have h2 : (d:ℝ) ≤ 2*p^2 := by
          by_contra hlt
          push Not at hlt
          have h4 : p < √(d:ℝ) := by
            rw [Real.lt_sqrt hp0.le]; nlinarith [sq_nonneg p]
          have h5 : 2*p^2 * p < d * √(d:ℝ) := mul_lt_mul hlt h4.le hp0 (Nat.cast_nonneg _)
          nlinarith
        have e1 : 0 ≤ P^(2/3:ℝ) := by positivity
        have e3 : (0:ℝ) ≤ R := Nat.cast_nonneg _
        nlinarith [mul_nonneg e3 e1, mul_nonneg hC₁0.le e1]
    · obtain ⟨S, hS, hSL⟩ := hℱ3 G (rng w) hc hset
      obtain ⟨γ, hγ, hγc⟩ := hSL.elim
      have hSc : #S = d := le_antisymm (hℱ2 S hS).1 (hc ▸ hγc)
      refine ⟨matOf d S, mem_image_of_mem _ (mem_filter.mpr ⟨hS, hSc⟩), ?_⟩
      let eS : Fin d ≃ S := (finCongr hSc.symm).trans S.equivFin.symm
      have hmat : ∀ j, matOf d S j = eS j := by
        intro j; unfold matOf; rw [dite_eq_left hSc]; rfl
      have hτ : ∀ e, ∃ j, w e = lin γ (matOf d S j) := by
        intro e
        obtain ⟨c, hc, hce⟩ := hγ _ (mem_rng w e)
        refine ⟨eS.symm ⟨c, hc⟩, ?_⟩
        rw [hmat, Equiv.apply_symm_apply, hce]
      choose τ hτ using hτ
      have hτi : Function.Injective τ := fun a b hab => hw (by rw [hτ a, hτ b, hab])
      let τe : Equiv.Perm (Fin d) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)
      refine ⟨τe.symm, γ, fun j => ?_⟩
      rw [hτ (τe.symm j)]
      have : τ (τe.symm j) = j := τe.apply_symm_apply j
      rw [this]; rfl

end CubeRate
