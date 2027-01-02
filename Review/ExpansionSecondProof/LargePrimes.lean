module

public import Review.ExpansionSecondProof.Levels

@[expose] public section

/-! # Large orders supported on large primes -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Filter Topology
open scoped Classical Nat
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m : ℕ}

theorem hit_iff_test {q : ℕ} (v : Fin m → ℤ) (y : Fin m → Fin 5) :
    hit q v y ↔ test (fun i => (v i : ZMod q)) y = 0 := by
  unfold hit
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : ((dot v y : ℤ) : ZMod q) = test (fun i => (v i : ZMod q)) y := by
    unfold dot test; push_cast; rfl
  rw [this]

/-- The event: full row rank and an eligible order of the list. -/
def LargeOrder (D : ℕ) (x : Arr m) : Prop :=
  FullRow (tr x) ∧ ∃ q v, Wit D m q v ∧ ∀ j, hit q v (x j)

/-- Witnesses at a matrix outside the narrow event have large support at each prime. -/
theorem wide_witness {D q : ℕ} [NeZero q] (hD : 2 ≤ D) {x : Arr m} (hx : ¬ Narrow D (m/2) x)
    {v : Fin m → ℤ} (hv : Wit D m q v) (hh : ∀ j, hit q v (x j)) :
    Wide ((m : ℝ)/2) (fun i => 2 * (v i : ZMod q)) := by
  have h₁ : Wide ((m/2 + 1 : ℕ) : ℝ) (fun i => 2 * (v i : ZMod q)) := by
    apply wide_of_primes
    intro p hp hd
    have hDp := hv.large.primes p hp hd
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h₂ : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h₂)
      omega
    have hred (i : Fin m) : red hd (fun i => 2 * (v i : ZMod q)) i = 2 * (v i : ZMod p) := by
      unfold red
      rw [map_mul, map_intCast, map_ofNat]
    by_contra! hc
    apply hx
    refine ⟨p, hp, hDp, fun i => (v i : ZMod p), ?_, fun j => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hv.prim p hp hd
      intro h
      exact hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i))
    · rw [← hit_iff_test]
      exact (Int.natCast_dvd_natCast.mpr hd).trans (hh j)
    · have : (univ.filter fun i => (v i : ZMod p) ≠ 0) ⊆
          univ.filter fun i => red hd (fun i => 2 * (v i : ZMod q)) i ≠ 0 := by
        intro i hi
        rw [mem_filter] at hi ⊢
        rw [hred]
        exact ⟨hi.1, mul_ne_zero hp2 hi.2⟩
      exact (card_le_card this).trans (by omega)
  intro g hg
  refine le_trans ?_ (h₁ g hg)
  have : m < 2 * (m/2 + 1) := by omega
  have h : (m : ℝ) < 2 * ((m/2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

theorem noShort_of_fullRow {x : Arr m} (hx : FullRow (tr x)) (L : ℕ) : NoShort L x := by
  intro u hu h
  exact absurd (fullRow_eq_zero hx h) hu

theorem half_event : ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ m : ℕ in atTop, ∀ ρ δ, Near0 ρ δ →
    mass (weight fun _ : Fin (m+1) => orCol ρ δ m) (fun x => FullRow (tr x) ∧ Narrow D (m/2) x) ≤
      Real.exp (-(2*m)) := by
  obtain ⟨L, D₁, hcost⟩ := exists_small_cost (Real.exp_pos (-10))
  refine ⟨max (max 2 D₁) (L ! * 2 ^ L), fun D hD => ?_⟩
  have hD2 : 2 ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have hDD₁ : D₁ ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hDL : L ! * 2 ^ L ≤ D := (le_max_right _ _).trans hD
  have hc := hcost L le_rfl D hDD₁
  have hc₀ := rectCost_nonneg (1/20) D L
  have hc1 : rectCost (1/20) D L ≤ 1 := hc.trans (Real.exp_le_one_iff.mpr (by norm_num))
  filter_upwards [eventually_ge_atTop 10, eventually_poly_le 4 3 (show (0:ℝ) < 1 by norm_num)]
    with m hm hpoly ρ δ hρ
  have hm₀ : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hρ.lawCol m
  refine (mass_mono hlaw.nonneg (F := fun x => NoShort L x ∧ Narrow D (m/2) x)
    fun x hx => ⟨noShort_of_fullRow hx.1 L, hx.2⟩).trans ?_
  refine (rect_test (m := m+1) (N := m) (by norm_num) (fun _ => hρ.law) (fun _ => hρ.mild) hD2 hDL
    hc1).trans ?_
  have h₁ : rectCost (1/20) D L ^ (m + 1 - m/2) ≤ Real.exp (-(5*m)) := by
    calc _ ≤ Real.exp (-10) ^ (m + 1 - m/2) := pow_le_pow_left₀ hc₀ hc _
      _ = Real.exp (((m + 1 - m/2 : ℕ) : ℝ) * -10) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : m ≤ 2 * (m + 1 - m/2) := by omega
        have h : (m : ℝ) ≤ 2 * ((m + 1 - m/2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
  have h₂ : (1 + ((m+1 : ℕ) : ℝ) * ((2 * m^2 : ℕ) : ℝ)) ≤ Real.exp m := by
    refine le_trans ?_ (hpoly.trans_eq (by rw [one_mul]))
    push_cast
    have : (0:ℝ) ≤ m := by linarith
    nlinarith [pow_nonneg this 3, pow_nonneg this 2]
  have h₃ : (2:ℝ)^m * 2^(m+1) ≤ Real.exp (1.5 * m) := by
    rw [← pow_add, ← Real.exp_log (show (0:ℝ) < 2^(m + (m+1)) by positivity), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [log_two_lt, log_two_gt]
  calc _ ≤ Real.exp (1.5 * m) * Real.exp m * Real.exp (-(5*m)) := by
        apply mul_le_mul (mul_le_mul h₃ h₂ (by positivity) (Real.exp_pos _).le) h₁
          (pow_nonneg hc₀ _) (by positivity)
    _ = Real.exp (1.5*m + m + -(5*m)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem short_event (L : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ ρ δ, Near0 ρ δ →
    mass (weight fun _ : Fin (m+1) => orCol ρ δ m) (fun x => ¬ NoShort L (tr x)) ≤
      Real.exp (-(0.5*m)) := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop L,
    eventually_poly_le (0.51⁻¹ ^ L) (2*L) (show (0:ℝ) < 0.1 by norm_num)] with m hm hL hpoly ρ δ hρ
  have h := mass_transpose (m := m) (fun _ => orig ρ δ) fun B => ¬ NoShort L B
  change mass (weight fun _ : Fin (m+1) => weight fun _ : Fin m => orig ρ δ) _ ≤ _
  rw [h]
  refine (mass_short (fun _ => hρ.law) (fun _ => hρ.letter_le) (by norm_num) (by norm_num) L
    hm).trans ?_
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h₁ : (0.51 : ℝ) ^ m ≤ Real.exp (-(0.6*m)) := by
    have h₂ : (0.51 : ℝ) ≤ Real.exp (-0.6) := by
      have h₃ := exp_div_le (k := 3) (n := 5) (r := 1.9) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h₃ ⊢
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      refine h₃.trans (by norm_num)
    calc (0.51 : ℝ) ^ m ≤ Real.exp (-0.6) ^ m := pow_le_pow_left₀ (by norm_num) h₂ m
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h₂ : (0.51 : ℝ) ^ (m - L) = 0.51 ^ m * 0.51⁻¹ ^ L := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add]
    congr 1; omega
  rw [h₂]
  calc ((m+1 : ℕ) : ℝ)^L * (m : ℝ)^L * (0.51^m * 0.51⁻¹^L)
      ≤ ((m:ℝ)+1)^L * ((m:ℝ)+1)^L * (0.51^m * 0.51⁻¹^L) := by
        push_cast
        gcongr
        linarith
    _ = (0.51⁻¹^L * ((m:ℝ)+1)^(2*L)) * 0.51^m := by rw [two_mul, pow_add]; ring
    _ ≤ Real.exp (0.1*m) * Real.exp (-(0.6*m)) :=
        mul_le_mul hpoly h₁ (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem mass_mark_le {w : Fin (m+1) → (Fin m → Fin 5) → ℝ} (hw : ∀ i, Law (w i))
    (E : ℕ → Arr m → Prop) :
    mass (weight w) (fun x => ∃ q : Ord m, E q x) ≤ marks w E := by
  have h := mass_exists_mem_le (Law.weight hw).nonneg (univ : Finset (Ord m)) fun q x => E q x
  simp only [mem_univ, true_and] at h
  exact h

/-- The bound for eligible orders supported on primes above D. -/
theorem large_primes : ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ η > 0, ∀ᶠ m : ℕ in atTop, ∀ ρ δ, Near0 ρ δ →
    mass (weight fun _ : Fin (m+1) => orCol ρ δ m) (LargeOrder D) ≤
      Real.exp (-((cost - η) * m)) := by
  obtain ⟨L, D₁, hrem⟩ := removal (ε := 1/10^8) (by norm_num)
  obtain ⟨D₂, hhalf⟩ := half_event
  refine ⟨max 2 (max D₁ D₂), fun D hD η hη => ?_⟩
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD
  have hrem := hrem D ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hhalf := hhalf D ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let κ := min (1/10^4) (η/2)
  have hκ : 0 < κ := lt_min (by norm_num) (by linarith)
  have hκ₁ : κ ≤ 1/10^4 := min_le_left _ _
  have hκ₂ : κ ≤ η/2 := min_le_right _ _
  have hcost := cost_lt
  have hcost₀ := cost_pos
  let θ := min (1/10^4) (η/2)
  filter_upwards [hrem, hhalf, short_event L, eventually_large_orders hκ, newLaw_admissible,
    new_law, eventually_ge_atTop 1000,
    eventually_poly_le (10^5 * 5^L) L (show (0:ℝ) < 1/10^11 by norm_num),
    eventually_poly_le (4 * 10^6) 3 hκ]
    with m hrem hhalf hshort hfew hadm hnew hm hdL hpoly ρ δ hρ
  have hm₀ : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hfew : FewOrders D m (Real.exp (κ*m)) := hfew D
  have hK₀ := (Real.exp_pos (κ*m)).le
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hρ.lawCol m
  have hdL' : (m+1 : ℝ)^L * 5^L ≤ 1/10^5 * Real.exp (1/10^11 * m) := by linarith
  -- the levels
  let αs (n : ℕ) : ℝ := cost - n * (1/20000) / m
  let M := 6000 * m
  let Lev := (range (M+1) ×ˢ (univ : Finset (Option (Fin 8)))).filter fun z =>
    0 ≤ αs z.1 ∧ ∀ y, newLaw m z.2 y ≤ Real.exp (-((αs z.1 + 1/10^11) * m))
  have hcover : ∀ x : Arr m, LargeOrder D x →
      (FullRow (tr x) ∧ Narrow D (m/2) x) ∨ (¬ NoShort L (tr x)) ∨
      (∃ q : Ord m, Mark L (fitsLow D m ρ δ) q x) ∨
      ∃ z ∈ Lev, ∃ q : Ord m, Mark L (fitsAt D m ρ δ (αs z.1) z.2) q x := by
    rintro x ⟨hfull, q, v, hv, hh⟩
    by_cases h₁ : Narrow D (m/2) x
    · exact Or.inl ⟨hfull, h₁⟩
    by_cases h₂ : NoShort L (tr x)
    swap
    · exact Or.inr (Or.inl h₂)
    right; right
    have hq1 := hv.large.one_lt
    have : NeZero q := ⟨by omega⟩
    have hq : q < (2*m)^m + 1 := by
      obtain ⟨i, hi⟩ := exists_minor hfull
      have h₃ := dvd_minor (i := i) hv.prim fun j _ => hh j
      rw [Int.natCast_dvd] at h₃
      have h₄ := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) h₃
      have h₅ : ((minorZ (tr x) i).natAbs : ℝ) ≤ (((2*m)^m : ℕ) : ℝ) := by
        push_cast; exact minor_le _ i
      have h₆ : (minorZ (tr x) i).natAbs ≤ (2*m)^m := by exact_mod_cast h₅
      omega
    by_cases h₃ : passes ρ δ m q v ≤ Real.exp (-(cost * m))
    · exact Or.inl ⟨⟨q, hq⟩, ⟨hfull, h₂⟩, v, ⟨hv, h₃⟩, hh⟩
    right
    push Not at h₃
    set P := passes ρ δ m q v with hP
    have hP₀ : 0 < P := (Real.exp_pos _).trans h₃
    have hP₁ : P ≤ 1 := mass_le_one (hρ.lawCol m) _
    have hlogP : -(cost * m) < Real.log P := (Real.lt_log_iff_exp_lt hP₀).mpr h₃
    have hlogP' : Real.log P ≤ 0 := Real.log_nonpos hP₀.le hP₁
    let n := ⌊(Real.log P + cost * m) * 20000⌋₊
    have hn₁ : (n : ℝ) ≤ (Real.log P + cost * m) * 20000 := Nat.floor_le (by linarith)
    have hn₂ : (Real.log P + cost * m) * 20000 < n + 1 := Nat.lt_floor_add_one _
    have hαm : αs n * m = cost * m - n * (1/20000) := by
      simp only [αs]; field_simp
    have hα₀ : 0 ≤ αs n := by
      have h₄ : 0 ≤ αs n * m := by rw [hαm]; linarith
      exact nonneg_of_mul_nonneg_left h₄ (by linarith)
    have hα₁ : αs n ≤ cost := by
      have : 0 ≤ (n:ℝ) * (1/20000) / m := by positivity
      simp only [αs]; linarith
    have hnM : n ≤ M := by
      have h₄ : (n : ℝ) ≤ ((6000 * m : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast h₄
    have hu₁ : Real.exp (-(αs n * m)) ≤ P := by
      rw [← Real.le_log_iff_exp_le hP₀, hαm]; linarith
    have hu₂ : P ≤ Real.exp (1/20000) * Real.exp (-(αs n * m)) := by
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp hP₀, hαm]; linarith
    have hPt : P = mass (weight fun _ : Fin m => orig ρ δ)
        (fun y => test (fun i => (v i : ZMod q)) y = 0) := mass_congr fun y => hit_iff_test v y
    obtain ⟨k, hk₁, hk₂⟩ := hnew ρ δ hρ.1 hρ.2.1 hρ.2.2 q hv.ge (fun i => (v i : ZMod q))
      (wide_witness hD2 h₁ hv hh) (αs n) hα₀ hα₁ (by rw [← hPt]; exact hu₁)
    refine ⟨(n, k), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_univ _⟩,
      hα₀, hk₂⟩, ⟨q, hq⟩, ⟨hfull, h₂⟩, v, ⟨hv, hu₁, hu₂, ?_⟩, hh⟩
    have e : mass (newLaw m k) (hit q v) =
        mass (newLaw m k) (fun y => test (fun i => (v i : ZMod q)) y = 0) :=
      mass_congr fun y => hit_iff_test v y
    dsimp only
    rw [e, ← hP, hPt]
    exact hk₁
  -- the bounds
  have B₁ := hhalf ρ δ hρ
  have B₂ := hshort ρ δ hρ
  have hexp3 : Real.exp 1 * Real.exp (-(3*m)) ≤ Real.exp (-(2*m)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have B₃ : mass (weight fun _ : Fin (m+1) => orCol ρ δ m)
      (fun x => ∃ q : Ord m, Mark L (fitsLow D m ρ δ) q x) ≤
      (m+2) * (Real.exp (κ*m) * Real.exp (-(cost*m))) := by
    refine (mass_mark_le (fun _ => hρ.lawCol m) _).trans
      ((marks_low_le hrem hfew hK₀ hρ (hadm none)).trans ?_)
    have h₁ : Real.exp 1 * Real.exp (-(3*m)) ≤ Real.exp (-(cost*m)) :=
      hexp3.trans (Real.exp_le_exp.mpr (by nlinarith))
    have h₂ := mul_le_mul_of_nonneg_left h₁ hK₀
    linarith
  have B₄ : mass (weight fun _ : Fin (m+1) => orCol ρ δ m)
      (fun x => ∃ z ∈ Lev, ∃ q : Ord m, Mark L (fitsAt D m ρ δ (αs z.1) z.2) q x) ≤
      Lev.card * ((m+1) * (3 * (Real.exp (κ*m) * Real.exp (-(0.2905*m))))) := by
    refine mass_exists_mem_le_card hlaw.nonneg _ _ fun z hz => ?_
    obtain ⟨_, hz₁, hz₂⟩ := mem_filter.mp hz
    refine (mass_mark_le (fun _ => hρ.lawCol m) _).trans ((marks_at_le hrem hfew hK₀ hρ z.2
      (hadm z.2) hz₁ ?_ hz₂ hm hdL').trans ?_)
    · have : 0 ≤ (z.1:ℝ) * (1/20000) / m := by positivity
      simp only [αs]; linarith
    · have h₁ : Real.exp 1 * Real.exp (-(3*m)) ≤ Real.exp (-(0.2905*m)) :=
        hexp3.trans (Real.exp_le_exp.mpr (by linarith))
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hK₀)
        (show (0:ℝ) ≤ m + 1 by linarith)
      linarith
  have hLev : (Lev.card : ℝ) ≤ 54009 * (m+1) := by
    have h₁ : Lev.card ≤ (6000*m+1) * 9 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, card_range, card_univ, Fintype.card_option, Fintype.card_fin]
    have h₂ : (Lev.card : ℝ) ≤ (((6000*m+1) * 9 : ℕ) : ℝ) := by exact_mod_cast h₁
    push_cast at h₂
    linarith
  -- collecting
  set E := Real.exp (-(cost*m)) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have c₁ : Real.exp (-(2*m)) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
  have c₂ : Real.exp (-(0.5*m)) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
  have c₄ : Real.exp (-(0.2905*m)) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
  have h1K : 1 ≤ Real.exp (κ*m) := Real.one_le_exp (by positivity)
  have hKE : E ≤ Real.exp (κ*m) * E := le_mul_of_one_le_left hE₀.le h1K
  refine (mass_mono hlaw.nonneg hcover).trans ((mass_or_le hlaw.nonneg _ _).trans
    ((add_le_add B₁ ((mass_or_le hlaw.nonneg _ _).trans (add_le_add B₂
      ((mass_or_le hlaw.nonneg _ _).trans (add_le_add B₃ B₄))))).trans ?_))
  have h₅ : (Lev.card : ℝ) * ((m+1) * (3 * (Real.exp (κ*m) * Real.exp (-(0.2905*m))))) ≤
      54009 * (m+1) * ((m+1) * (3 * (Real.exp (κ*m) * E))) := by
    apply mul_le_mul hLev _ (by positivity) (by positivity)
    gcongr
  set KE := Real.exp (κ*m) * E
  have hKE₀ : 0 < KE := by positivity
  have h₆ : (4 * 10^6 * ((m:ℝ)+1)^3) * KE ≤ Real.exp (κ*m) * KE :=
    mul_le_mul_of_nonneg_right hpoly hKE₀.le
  have h₇ : Real.exp (κ*m) * KE ≤ Real.exp (-((cost - η) * m)) := by
    simp only [KE, hE]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hκ₂ (show (0:ℝ) ≤ m by linarith)
    linarith
  refine le_trans ?_ (h₆.trans h₇)
  have h₈ : 1 + 1 + (m+2) + 54009 * ((m:ℝ)+1) * ((m+1) * 3) ≤ 4 * 10^6 * ((m:ℝ)+1)^3 := by
    have : (1:ℝ) ≤ m + 1 := by linarith
    nlinarith [pow_pos (show (0:ℝ) < m+1 by linarith) 2]
  have h₉ := mul_le_mul_of_nonneg_right h₈ hKE₀.le
  linarith

end FiniteMath.SecondTerm
end
