module

public import Review.CubeSectionRateProof.RateMain

@[expose] public section
/-! # The number of sizes above a moving threshold -/

noncomputable section
namespace CubeRate
open Finset Filter
open scoped Classical Topology

/-- The values of a family have enough coincidences. -/
lemma rng_hits {κ G : Type} [Fintype κ] [AddCommGroup G] (w : κ → G) :
    maxHits w ≤ setHits (rng w) * 2^(Fintype.card κ - #(rng w)) := by
  have hs : ∀ c : rng w, ∃ e, w e = c := fun c => by
    obtain ⟨e, _, he⟩ := mem_image.mp c.2; exact ⟨e, he⟩
  choose g hg using hs
  have hinj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab])
  have h1 := maxHits_sub w ⟨g, hinj⟩
  rw [Fintype.card_coe] at h1
  refine h1.trans (le_of_eq ?_)
  congr 2
  funext c
  exact hg c

lemma rng_card {κ G : Type} [Fintype κ] (w : κ → G) : #(rng w) ≤ Fintype.card κ :=
  card_image_le.trans (le_of_eq card_univ)

/-- The admissible tuples of parameters at `k`. -/
def Adms (C : ℝ) (k : ℕ) (x : ℝ) (dmax : ℕ → ℝ) (π : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  let ⟨s, h, r, n, d, i⟩ := π
  s ≤ 39 ∧ h + n = k + s ∧ (h:ℝ) ≤ C * x^10 * Real.logb 2 k ∧ (r:ℝ) ≤ 4 * Real.logb 2 k ∧ d ≤ n ∧
    i < 10 ∧ (d:ℝ) ≤ dmax r

set_option maxHeartbeats 4000000 in
theorem rate_tests (HLO : InverseLO) : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ k : ℕ in atTop, ∀ V : Set ℕ,
    (∀ a ∈ V, ∃ (J : Type) (_ : Fintype J) (A : J → Fin k → ℚ) (b : J → ℚ),
      a = #(sols A b) ∧ M * (k:ℝ)^(-(3/2):ℝ) * 2^k ≤ a) →
    V.Finite ∧ (V.ncard : ℝ) ≤ (2:ℝ)^((k:ℝ) - (k:ℝ)^(9/10:ℝ)) := by
  obtain ⟨R, n₁, C₁, hn₁, hC₁, hStep⟩ := step_of_inverse HLO
  obtain ⟨C, k₀, hC, hNF⟩ := normal_form
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ, μ = 160000 := ⟨_, rfl⟩
  have hμ0 : 160000 ≤ μ := hμ.ge
  have hM1 : (1:ℝ) ≤ 2^39 * C₁ * 8^μ := by
    have h1 : (1:ℝ) ≤ 8^μ := one_le_pow₀ (by norm_num)
    have h2 : (1:ℝ) ≤ 2^39 * C₁ := by linarith
    nlinarith
  refine ⟨2^39 * C₁ * 8^μ, hM1, ?_⟩
  filter_upwards [large_eventually C R n₁ μ, eventually_ge_atTop k₀] with k hLa hkk V hV
  set x : ℝ := (k:ℝ)^(1/100:ℝ) with hx
  have hLa' := hLa
  obtain ⟨hk, hx6, hL, hL1, _⟩ := hLa'
  have hx1 : (1:ℝ) ≤ x := le_trans (by norm_num) hx6
  have hx0 : (0:ℝ) < x := by linarith
  have hk0 : (0:ℝ) < k := by rw [hk]; positivity
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hxk : ∀ (m : ℕ) (e : ℝ), e = m/100 → (k:ℝ)^e = x^m := by
    intro m e he
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le, he]; congr 1; ring
  have h2L : (2:ℝ)^(Real.logb 2 k) = k := Real.rpow_logb (by norm_num) (by norm_num) hk0
  set L := Real.logb 2 k with hLdef
  have hL60 : 60 * L ≤ x := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hL
    have a1 : (0:ℝ) ≤ μ := Nat.cast_nonneg _
    have a2 : (0:ℝ) ≤ R := Nat.cast_nonneg _
    have a3 : (0:ℝ) ≤ n₁ := Nat.cast_nonneg _
    linarith
  -- the real parameter attached to `r`
  let P : ℕ → ℝ := fun r => x^150 * (3/4)^r / 8^μ / C₁
  let p : ℕ → ℝ := fun r => (C₁ * P r)^(1/3:ℝ)
  have hC₁0 : 0 < C₁ := by linarith
  have hP0 : ∀ r, 0 < P r := fun r => by positivity
  have hp0 : ∀ r, 0 < p r := fun r => Real.rpow_pos_of_pos (mul_pos hC₁0 (hP0 r)) _
  have hCP : ∀ r, C₁ * P r = x^150 * (3/4)^r / 8^μ := fun r => by
    simp only [P]; field_simp
  have hp3 : ∀ r, (p r)^3 = C₁ * P r := fun r => by
    simp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hC₁0 (hP0 r)).le]; norm_num
  have hCPle : ∀ r, C₁ * P r ≤ x^150 := fun r => by
    rw [hCP]
    have h1 : (3/4:ℝ)^r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1:ℝ) ≤ 8^μ := one_le_pow₀ (by norm_num)
    calc _ ≤ x^150 * 1 / 1 := by gcongr
      _ = _ := by ring
  have hPle : ∀ r, P r ≤ x^150 := fun r =>
    (le_mul_of_one_le_left (hP0 r).le hC₁).trans (hCPle r)
  let G₀ := max n₁ ⌈x^25⌉₊
  have hG₀x : x^25 ≤ (G₀:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hG₀1 : 1 ≤ G₀ := le_trans (by omega) (le_max_left n₁ ⌈x^25⌉₊)
  let t := ⌈2*L⌉₊
  let dmax : ℕ → ℝ := fun r => (G₀ : ℕ) + 2*(p r)^2
  -- normal forms
  let W : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Set ℕ := fun π =>
    let b := (μ + π.2.2.1)/1000
    Vals π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2.1 (k / 2^((π.2.2.2.2.2+1)*b))
      (k / 2^(π.2.2.2.2.2*b)) ((π.2.2.1+1)/10) (P π.2.2.1)
  have hcover : ∀ a ∈ V, ∃ π, Adms C k x dmax π ∧ a ∈ W π := by
    intro a ha
    obtain ⟨J, _, A, b, rfl, hab⟩ := hV a ha
    obtain ⟨s, h, r, n, D, hs, hhn, hh, hr, hcount, hprod⟩ := hNF (Fin k) J (by simpa using hkk) A b (by
      refine le_trans ?_ hab
      rw [Fintype.card_fin, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hM1)
    rw [Fintype.card_fin] at hhn hh hr
    rw [hxk 10 (1/10) (by norm_num)] at hh
    have hapos : (0:ℝ) < #(sols A b) := lt_of_lt_of_le (by positivity) hab
    have hne : D.F.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have : D.count = 0 := by unfold Core.count; rw [hemp]; rfl
      rw [hcount] at this
      rw [this] at hapos; simp at hapos
    -- few coincidences
    have hmain : (2:ℝ)^n ≤ P r * maxHits D.w := by
      have h1 : (#(sols A b) : ℝ) * 4^r ≤ 3^r * 2^h * maxHits D.w := by
        rw [← hcount]; exact_mod_cast hprod
      have h2 : (2:ℝ)^n * 2^h ≤ 2^k * 2^39 := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (k:ℝ)^(-(3/2):ℝ) * x^150 = 1 := by
        rw [← hxk 150 (3/2) (by norm_num), ← Real.rpow_add hk0]; norm_num
      have h4 : (2:ℝ)^k * 2^39 * (C₁ * 8^μ) ≤ x^150 * #(sols A b) := by
        calc _ = ((k:ℝ)^(-(3/2):ℝ) * x^150) * (2^k * 2^39 * (C₁ * 8^μ)) := by rw [h3, one_mul]
          _ = x^150 * (2^39 * C₁ * 8^μ * (k:ℝ)^(-(3/2):ℝ) * 2^k) := by ring
          _ ≤ _ := by gcongr
      have h5 : ((2:ℝ)^n * (C₁ * 8^μ)) * (2^h * 4^r) ≤ (x^150 * 3^r * maxHits D.w) * (2^h) := by
        calc _ = ((2:ℝ)^n * 2^h) * (C₁ * 8^μ) * 4^r := by ring
          _ ≤ (2^k*2^39) * (C₁*8^μ) * 4^r := by gcongr
          _ ≤ (x^150 * #(sols A b)) * 4^r := by gcongr
          _ = x^150 * (#(sols A b) * 4^r) := by ring
          _ ≤ x^150 * (3^r * 2^h * maxHits D.w) := by gcongr
          _ = _ := by ring
      have h6 : ((2:ℝ)^n * (C₁ * 8^μ)) * 4^r ≤ x^150 * 3^r * maxHits D.w := by
        have h2h : (0:ℝ) < 2^h := by positivity
        refine le_of_mul_le_mul_right ?_ h2h
        refine le_trans (le_of_eq (by ring)) h5
      have h7 : P r * maxHits D.w = x^150 * 3^r * maxHits D.w / (4^r * (C₁*8^μ)) := by
        simp only [P]; rw [div_pow]; field_simp
      rw [h7, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq (by ring)) h6
    set d := #(rng D.w) with hd
    have hdn : d ≤ n := by simpa using rng_card D.w
    have hset : (2:ℝ)^d ≤ P r * setHits (rng D.w) := by
      have h1 := rng_hits D.w
      rw [Fintype.card_fin] at h1
      have h2 : (maxHits D.w : ℝ) ≤ setHits (rng D.w) * 2^(n-d) := by exact_mod_cast h1
      have h3 : (2:ℝ)^d * 2^(n-d) ≤ P r * setHits (rng D.w) * 2^(n-d) := by
        rw [← pow_add, Nat.add_sub_cancel' hdn, mul_assoc]
        exact hmain.trans (mul_le_mul_of_nonneg_left h2 (hP0 r).le)
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hdm : (d:ℝ) ≤ dmax r := by
      by_cases hdG : d < G₀
      · have : (d:ℝ) ≤ G₀ := by exact_mod_cast hdG.le
        have := hp0 r
        simp only [dmax]; nlinarith [sq_nonneg (p r)]
      · push Not at hdG
        have h1 : x^25 ≤ (d:ℝ) := hG₀x.trans (by exact_mod_cast hdG)
        have h2 := distinct_le hStep (hP0 r) (rng D.w) ((le_max_left _ _).trans hdG)
          (hG₀1.trans hdG) (by
            refine (hPle r).trans ((pow_le_pow_right₀ hx1 (show 150 ≤ 25*9 by norm_num)).trans ?_)
            rw [pow_mul]; gcongr) hset
        rw [← hd, ← hp3] at h2
        have hpr := hp0 r
        by_contra hlt
        push Not at hlt
        have h3 : 2*(p r)^2 < d := lt_of_le_of_lt (by simp only [dmax]; linarith [(Nat.cast_nonneg G₀ : (0:ℝ) ≤ G₀)]) hlt
        have h4 : p r < √(d:ℝ) := by
          rw [Real.lt_sqrt hpr.le]; nlinarith [sq_nonneg (p r)]
        have h5 : 2*(p r)^2 * p r < d * √(d:ℝ) := by
          refine mul_lt_mul h3 h4.le hpr (Nat.cast_nonneg _)
        nlinarith
    let b := (μ + r)/1000
    obtain ⟨i, hi, hdim⟩ := pigeon (fun i => D.dimU (k / 2^(i*b))) r (fun i => by
      apply D.dimU_mono
      apply Nat.div_le_div_left _ (by positivity)
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))) (D.dimU_le _)
    exact ⟨(s, h, r, n, d, i), ⟨hs, hhn, hh, hr, hdn, hi, hdm⟩, D, hcount, hne, rfl, hset, hdim⟩
  -- each tuple gives few counts
  have hbound : ∀ π, Adms C k x dmax π → (W π).Finite ∧
      ((W π).ncard : ℝ) ≤ (2:ℝ)^((k:ℝ) + 40 - x^94/2) := by
    rintro ⟨s, h, r, n, d, i⟩ ⟨hs, hhn, hh, hr, hdn, hi, hdm⟩
    have hPar := make_par (R := R) (n₁ := n₁) hC hμ0 hLa hs hhn hh hr hdn hi (hp0 r)
      ((hp3 r).trans (hCP r)) hdm
    have ht2 : (k:ℝ)^2 ≤ 2^t := by
      calc (k:ℝ)^2 = (2:ℝ)^(L*2) := by rw [Real.rpow_mul (by norm_num), h2L]; norm_num
        _ ≤ (2:ℝ)^(t:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have := Nat.le_ceil (2*L); linarith)
        _ = _ := Real.rpow_natCast _ _
    have ht2' : k^2 ≤ 2^t := by exact_mod_cast ht2
    have hk100 : 100 ≤ k := by
      have : (100:ℝ) ≤ k := by
        rw [hk]
        calc (100:ℝ) ≤ x := le_trans (by norm_num) hx6
          _ ≤ x^100 := le_self_pow₀ hx1 (by norm_num)
      exact_mod_cast this
    have hdt : d < 2^t * G₀ := by
      have h1 : n ≤ 2*k := by omega
      have h2 : 2*k < k^2 := by nlinarith
      calc d ≤ 2*k := hdn.trans h1
        _ < k^2 := h2
        _ ≤ 2^t := ht2'
        _ ≤ 2^t*G₀ := Nat.le_mul_of_pos_right _ hG₀1
    have hfam := families hStep (le_max_left n₁ ⌈x^25⌉₊) hG₀1 (hP0 r) (by
        refine (hPle r).trans ((pow_le_pow_right₀ hx1 (show 150 ≤ 25*9 by norm_num)).trans ?_)
        rw [pow_mul]; gcongr) hC₁ (E := k^2) (by
        refine (hCPle r).trans ?_
        push_cast
        rw [hk, ← pow_mul]; exact pow_le_pow_right₀ hx1 (by norm_num)) (Nat.one_le_pow _ _ hk1)
      (hp0 r) (hp3 r) t d hdt
    have hqQ : k / 2^((i+1)*((μ+r)/1000)) ≤ k / 2^(i*((μ+r)/1000)) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
        (by positivity)
    obtain ⟨hfin, a, ha, hcard⟩ := local_card (s := s) (h := h) (r := r) (n := n) (Δ := (r+1)/10)
      hqQ (Nat.one_le_pow _ _ hk1) hPar.hn1 hfam
    refine ⟨hfin, ?_⟩
    have hbud := hPar.budget ha
    have hQge := hPar.Q_ge
    set Q := k / 2^(i*((μ+r)/1000)) with hQ
    have hQk : Q ≤ k := Nat.div_le_self _ _
    have h1 : ((W (s, h, r, n, d, i)).ncard : ℝ) ≤ Real.exp (Q/5) * ((2^(h+n)/2^Q + 1 : ℕ):ℝ) := by
      refine le_trans (Nat.cast_le.mpr hcard) ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hbud (Nat.cast_nonneg _)
    have h2 : 2^(h+n)/2^Q + 1 ≤ 2^(k+40-Q) := by
      have h3 : 2^(h+n)/2^Q = 2^(h+n-Q) := Nat.pow_div (by omega) (by norm_num)
      rw [h3]
      have h4 : 2^(h+n-Q) ≤ 2^(k+39-Q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : 2^(k+40-Q) = 2*2^(k+39-Q) := by
        rw [show k+40-Q = (k+39-Q)+1 by omega, pow_succ]; ring
      have h6 : 1 ≤ 2^(k+39-Q) := Nat.one_le_two_pow
      omega
    have h3 : Real.exp ((Q:ℝ)/5) ≤ (2:ℝ)^((Q:ℝ)/2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have := Real.log_two_gt_d9
      nlinarith [(Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
    calc ((W (s, h, r, n, d, i)).ncard : ℝ) ≤ (2:ℝ)^((Q:ℝ)/2) * ((2^(k+40-Q) : ℕ):ℝ) :=
          h1.trans (mul_le_mul h3 (by exact_mod_cast h2) (Nat.cast_nonneg _) (by positivity))
      _ = (2:ℝ)^((Q:ℝ)/2 + ((k:ℝ)+40-Q)) := by
          rw [Real.rpow_add (by norm_num)]
          congr 1
          push_cast
          rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]; push_cast; rfl
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith
  -- all tuples together
  let rg : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := range 40 ×ˢ range (2*k+1) ×ˢ range (2*k+1) ×ˢ
    range (2*k+1) ×ˢ range (2*k+1) ×ˢ range 10
  let F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Finset ℕ := fun π =>
    if hπ : Adms C k x dmax π then (hbound π hπ).1.toFinset else ∅
  have hF : ∀ π, (#(F π) : ℝ) ≤ (2:ℝ)^((k:ℝ) + 40 - x^94/2) := by
    intro π
    simp only [F]
    split_ifs with hπ
    · rw [← Set.ncard_eq_toFinset_card _ (hbound π hπ).1]; exact (hbound π hπ).2
    · simp; positivity
  have hsub : V ⊆ (rg.biUnion F : Finset ℕ) := by
    intro a ha
    obtain ⟨π, hπ, haπ⟩ := hcover a ha
    refine mem_coe.mpr (mem_biUnion.mpr ⟨π, ?_, ?_⟩)
    · obtain ⟨s, h, r, n, d, i⟩ := π
      obtain ⟨hs, hhn, hh, hr, hdn, hi, hdm⟩ := hπ
      have hk39 : 39 ≤ k := by
        have : (39:ℝ) ≤ k := by
          rw [hk]
          calc (39:ℝ) ≤ x := le_trans (by norm_num) hx6
            _ ≤ x^100 := le_self_pow₀ hx1 (by norm_num)
        exact_mod_cast this
      have hrk : r ≤ k := by
        have : (r:ℝ) ≤ k := by
          rw [hk]
          calc (r:ℝ) ≤ x := by linarith
            _ ≤ x^100 := le_self_pow₀ hx1 (by norm_num)
        exact_mod_cast this
      simp only [rg, mem_product, mem_range]
      refine ⟨by omega, by omega, by omega, by omega, by omega, hi⟩
    · simp only [F]
      rw [dite_eq_left hπ, Set.Finite.mem_toFinset]
      exact haπ
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have hcardrg : #rg = 40 * ((2*k+1)*((2*k+1)*((2*k+1)*((2*k+1)*10)))) := by
    simp only [rg, card_product, card_range]
  have h1 : (V.ncard : ℝ) ≤ #rg * (2:ℝ)^((k:ℝ) + 40 - x^94/2) := by
    have h2 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    calc (V.ncard : ℝ) ≤ (#(rg.biUnion F) : ℝ) := by exact_mod_cast h2
      _ ≤ ∑ π ∈ rg, (#(F π) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ #rg • (2:ℝ)^((k:ℝ) + 40 - x^94/2) := sum_le_card_nsmul _ _ _ fun π _ => hF π
      _ = _ := nsmul_eq_mul _ _
  refine h1.trans ?_
  have h3 : (#rg : ℝ) ≤ (2:ℝ)^(17 + L*4) := by
    rw [hcardrg, Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), h2L]
    push_cast
    have h4 : (2:ℝ)*k + 1 ≤ 4*k := by
      have : (1:ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    calc (40:ℝ) * ((2*k+1)*((2*k+1)*((2*k+1)*((2*k+1)*10)))) = 400 * (2*k+1)^4 := by ring
      _ ≤ 400 * (4*k)^4 := by gcongr
      _ = 102400 * (k:ℝ)^4 := by ring
      _ ≤ _ := by
        have e1 : (2:ℝ)^(17:ℝ) = 131072 := by norm_num
        have e2 : (k:ℝ)^(4:ℝ) = (k:ℝ)^4 := by norm_num
        rw [e1, e2]
        nlinarith [show (0:ℝ) ≤ (k:ℝ)^4 by positivity]
  calc _ ≤ (2:ℝ)^(17 + L*4) * (2:ℝ)^((k:ℝ) + 40 - x^94/2) := by gcongr
    _ = (2:ℝ)^(17 + L*4 + ((k:ℝ) + 40 - x^94/2)) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hxk 90 (9/10) (by norm_num)]
      have e1 : 6 * x^90 ≤ x^94 := by
        calc 6*x^90 ≤ x*x^90 := by gcongr; linarith
          _ = x^91 := by ring
          _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
      have e2 : x ≤ x^90 := le_self_pow₀ hx1 (by norm_num)
      linarith

end CubeRate
