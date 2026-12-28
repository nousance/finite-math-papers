module

public import Review.SymmNameHostsProof.Upper
public import Review.SymmNameHostsProof.Lower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # The size of the smallest catalogue of hosts -/

noncomputable section
namespace FiniteMath.SymmName
open Finset Module

variable {t : ℕ}

/-- First upper bound. -/
theorem upper_one (r : ℝ) (hr : 0 ≤ r) : ∃ F, Hosts t r F ∧
    F.card ≤ 2^t * (2*t+1)^t * 2^(t*(⌊1933*r⌋₊+1)) := by
  classical
  let Γ := Finset (Fin t) × (Fin t → Option (Fin t × Bool)) × (Fin (⌊1933*r⌋₊+1) → Fin t → Bool)
  refine ⟨(univ : Finset Γ).image fun c => hostSpace c.1 c.2.1 c.2.2, ?_, ?_⟩
  · intro P hne hP hd
    obtain ⟨D, J, pts, h1, h2⟩ := host P hne hP r hr hd
    exact ⟨_, mem_image_of_mem _ (mem_univ (D, J, pts)), h1, h2⟩
  · refine card_image_le.trans (le_of_eq ?_)
    rw [card_univ]
    simp only [Γ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_option,
      Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, mul_comm t 2, mul_assoc]

/-- Second upper bound: `s + 1` projected points. -/
theorem upper_two (r : ℝ) (hr : 0 ≤ r) (s : ℕ) (hs : s + ⌊r⌋₊ = t) : ∃ F, Hosts t r F ∧
    F.card ≤ 2^(s*(s+1)) := by
  classical
  let g : Fin s → Fin t := Fin.castLE (by omega)
  have hg : Function.Injective g := Fin.castLE_injective _
  let ex : (Fin s → Bool) → Fin t → Bool := fun x i => if h : i.1 < s then x ⟨i, h⟩ else false
  let H : (Fin (s+1) → Fin s → Bool) → AffineSubspace ℚ (Fin t → ℚ) := fun q =>
    (affineSpan ℚ (Set.range fun k => pick g (bit (ex (q k))))).comap (pick g).toAffineMap
  refine ⟨(univ : Finset (Fin (s+1) → Fin s → Bool)).image H, ?_, ?_⟩
  · intro P hne hP _
    have hv : finrank ℚ (vectorSpan ℚ (pick g '' P)) + 1 ≤ s + 1 := by
      have := Submodule.finrank_le (vectorSpan ℚ (pick g '' P))
      simp only [finrank_fin_fun] at this
      omega
    obtain ⟨pts, hpts⟩ := span_points (pick g) P hne hP (s+1) hv
    let q : Fin (s+1) → Fin s → Bool := fun k i => pts k (g i)
    have hq : (fun k => pick g (bit (ex (q k)))) = fun k => pick g (bit (pts k)) := by
      funext k i
      change bit (ex (q k)) (g i) = bit (pts k) (g i)
      unfold bit
      have : ex (q k) (g i) = pts k (g i) := dite_eq_left i.2
      rw [this]
    refine ⟨H q, mem_image_of_mem _ (mem_univ _), ?_, ?_⟩
    · intro z hz
      change pick g z ∈ affineSpan ℚ _
      rw [hq, hpts]
      exact subset_affineSpan ℚ _ ⟨z, hz, rfl⟩
    · have h1 := finrank_comap (pick g) (affineSpan ℚ (Set.range fun k => pick g (bit (ex (q k)))))
      change finrank ℚ (H q).direction ≤ _ at h1
      rw [hq, hpts, direction_affineSpan, image_span] at h1
      have h2 : finrank ℚ ((vectorSpan ℚ P).map (pick g)) ≤ finrank ℚ (vectorSpan ℚ P) :=
        Submodule.finrank_map_le _ _
      have h3 := (pick g).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (pick_surj hg), finrank_top] at h3
      simp only [finrank_fin_fun] at h3
      have h4 : finrank ℚ (H q).direction ≤ finrank ℚ (vectorSpan ℚ P) + ⌊r⌋₊ := by omega
      have h5 : (finrank ℚ (H q).direction : ℝ) ≤ finrank ℚ (vectorSpan ℚ P) + ⌊r⌋₊ := by exact_mod_cast h4
      linarith [Nat.floor_le hr]
  · refine card_image_le.trans (le_of_eq ?_)
    rw [card_univ]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul]

theorem log_small {x : ℝ} (hx : 17 ≤ x) : x + 1 ≤ 2^(x/4) := by
  have h1 : x/4 = 4 + (x-16)/4 := by ring
  rw [h1, Real.rpow_add (by norm_num), show (2:ℝ)^(4:ℝ) = 16 by norm_num,
    Real.rpow_def_of_pos (by norm_num)]
  have h2 := Real.add_one_le_exp (Real.log 2 * ((x-16)/4))
  have h3 := Real.log_two_gt_d9
  have h4 : 1/2 * ((x-16)/4) ≤ Real.log 2 * ((x-16)/4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

theorem log_factorial (m : ℕ) (hm : 1 ≤ m) : m * Real.logb 2 m - 2*m ≤ Real.logb 2 m.factorial := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h1 : (m:ℝ)^m / m.factorial ≤ Real.exp m := Real.pow_div_factorial_le_exp m hm0.le m
  have h2 : Real.exp m ≤ 4^m := by
    rw [show (m:ℝ) = m * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith) _
  rw [div_le_iff₀ hf] at h1
  have h3 : (m:ℝ)^m ≤ 4^m * m.factorial := h1.trans (mul_le_mul_of_nonneg_right h2 hf.le)
  have h4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h3
  rw [Real.logb_mul (by positivity) hf.ne', Real.logb_pow, Real.logb_pow, show (4:ℝ) = 2^(2:ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h4
  push_cast at h4
  linarith

/-- The upper bounds in logarithmic form. -/
theorem upper_log (ht : 1 ≤ t) (r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) : ∃ F, Hosts t r F ∧
    Real.logb 2 F.card ≤ 1933 * min (t * (r + Real.logb 2 (t+1))) (((t:ℝ) - ⌊r⌋₊)^2) := by
  have ht0 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hl : 1 ≤ Real.logb 2 ((t:ℝ)+1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  have hlog : ∀ (n k : ℕ), n ≤ 2^k → Real.logb 2 n ≤ k := by
    intro n k h
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; simp
    · rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h0), Real.rpow_natCast]
      exact_mod_cast h
  have hb : ⌊r⌋₊ ≤ t := Nat.floor_le_of_le hrt
  rcases le_total ((t:ℝ) * (r + Real.logb 2 (t+1))) (((t:ℝ) - ⌊r⌋₊)^2) with h | h
  · rw [min_eq_left h]
    obtain ⟨F, hF, hc⟩ := upper_one (t := t) r hr
    refine ⟨F, hF, ?_⟩
    rcases Nat.eq_zero_or_pos F.card with h0 | h0
    · rw [h0]; simp; positivity
    have h1 : Real.logb 2 F.card ≤ Real.logb 2 (2^t * (2*t+1)^t * 2^(t*(⌊1933*r⌋₊+1))) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by exact_mod_cast hc)
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    have h2 : Real.logb 2 (2*t+1) ≤ 1 + Real.logb 2 (t+1) := by
      have e : Real.logb 2 (2*((t:ℝ)+1)) = 1 + Real.logb 2 (t+1) := by
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
      rw [← e]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have h3 : (⌊1933*r⌋₊:ℝ) ≤ 1933*r := Nat.floor_le (by positivity)
    push_cast at h1
    refine h1.trans ?_
    have h4 : (t:ℝ)*1 + t * Real.logb 2 (2*t+1) + t * (⌊1933*r⌋₊ + 1) * 1 =
      t * (2 + Real.logb 2 (2*t+1) + ⌊1933*r⌋₊) := by ring
    rw [h4, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · rw [min_eq_right h]
    obtain ⟨F, hF, hc⟩ := upper_two (t := t) r hr (t - ⌊r⌋₊) (by omega)
    refine ⟨F, hF, (hlog _ _ hc).trans ?_⟩
    have e : ((t - ⌊r⌋₊ : ℕ) : ℝ) = (t:ℝ) - ⌊r⌋₊ := by push_cast [Nat.cast_sub hb]; rfl
    rw [← e]
    generalize t - ⌊r⌋₊ = s
    push_cast
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0]; simp
    · have : (1:ℝ) ≤ s := by exact_mod_cast h0
      nlinarith

/-- The constant of the lower bound. -/
def lowC : ℝ := 1/(51*2^17)

/-- The lower bounds in logarithmic form. -/
theorem lower_log (ht : 1 ≤ t) (r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) (F : Finset (AffineSubspace ℚ (Fin t → ℚ)))
    (hF : Hosts t r F) :
    lowC * min (t * (r + Real.logb 2 (t+1))) (((t:ℝ) - ⌊r⌋₊)^2) ≤ Real.logb 2 F.card := by
  have ht0 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hC : 0 < lowC := by unfold lowC; positivity
  have hCle : lowC ≤ 1/24 := by unfold lowC; norm_num
  set ℓ := Real.logb 2 ((t:ℝ)+1) with hℓ
  have hl : 1 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  have hb : ⌊r⌋₊ ≤ t := Nat.floor_le_of_le hrt
  set b := ⌊r⌋₊ with hbdef
  have hrb : r < b + 1 := Nat.lt_floor_add_one r
  have hb0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have hcard : 1 ≤ F.card := by
    have := lower_lists hr 0 (Nat.zero_le _) F hF
    simpa using this
  have hF0 : (0:ℝ) < F.card := by exact_mod_cast hcard
  set L := Real.logb 2 F.card with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hcard)
  obtain ⟨s, hs⟩ : ∃ s, s + b = t := ⟨t - b, by omega⟩
  have hsr : (s:ℝ) + b = t := by exact_mod_cast hs
  have e : (t:ℝ) - b = s := by linarith
  rw [e]
  rcases Nat.eq_zero_or_pos s with h0 | hs0
  · rw [h0]
    have : min ((t:ℝ) * (r + ℓ)) (((0:ℕ):ℝ)^2) = 0 := by
      rw [min_eq_right]
      · simp
      · simp; positivity
    rw [this, mul_zero]; exact hL0
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs0
  have hL1 : 1 ≤ L := by
    have h2 := lower_two hr (by omega) F hF
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hF0, Real.rpow_one]
    exact_mod_cast h2
  -- lists
  have hlist : ∀ k ≤ b, (k:ℝ) * (s - k) ≤ L := by
    intro k hk
    have h1 := lower_lists hr k hk F hF
    have h2 : Real.logb 2 ((2:ℝ)^(t*k)) ≤ Real.logb 2 ((F.card:ℝ) * 2^((k + b)*k)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h1)
    rw [Real.logb_mul hF0.ne' (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h2
    push_cast at h2
    rw [← hsr] at h2
    linarith
  by_cases hbs : s ≤ 2*b + 1
  · -- quadratic regime
    have hk : s/2 ≤ b := by omega
    have h1 := hlist (s/2) hk
    have h2 : (s:ℝ) ≤ 2 * (s/2 : ℕ) + 1 := by exact_mod_cast (show s ≤ 2*(s/2)+1 by omega)
    have h3 : 2 * ((s/2 : ℕ):ℝ) ≤ s := by exact_mod_cast (show 2*(s/2) ≤ s by omega)
    have h4 : (s:ℝ)^2 ≤ 8 * L := by nlinarith
    calc lowC * min ((t:ℝ) * (r + ℓ)) ((s:ℝ)^2) ≤ (1/24) * (s:ℝ)^2 :=
          mul_le_mul hCle (min_le_right _ _) (by positivity) (by norm_num)
      _ ≤ L := by linarith
  · have hb2 : 2*(b:ℝ) + 2 ≤ s := by exact_mod_cast (show 2*b+2 ≤ s by omega)
    have hmin : min ((t:ℝ) * (r + ℓ)) ((s:ℝ)^2) ≤ t * (b + 2*ℓ) :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hminb : t * (b + 2*ℓ) ≤ 24*L ∨ t * (b + 2*ℓ) ≤ 51*2^17 * L := by
      rcases le_total ℓ b with hlb | hlb
      · left
        have h1 := hlist b le_rfl
        have h2 : (t:ℝ) * b ≤ 3 * L := by rw [← hsr]; nlinarith
        have h3 : (t:ℝ) * ℓ ≤ t * b := mul_le_mul_of_nonneg_left hlb (by linarith)
        nlinarith
      · rcases le_or_gt 17 ℓ with h17 | h17
        · left
          have htbig : (2:ℝ)^(17:ℝ) ≤ t + 1 := by
            rw [← Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; exact h17
          have ht3 : (4:ℝ) ≤ t := by
            have : (2:ℝ)^(17:ℝ) = 131072 := by norm_num
            linarith
          have ht3' : 4 ≤ t := by exact_mod_cast ht3
          obtain ⟨m, hm1, hm2⟩ : ∃ m, 2*m ≤ t ∧ t ≤ 2*m+1 := ⟨t/2, by omega, by omega⟩
          have hm2' : (t:ℝ) ≤ 2*m+1 := by exact_mod_cast hm2
          have hm4 : (t:ℝ)/4 ≤ m := by linarith
          have hm5 : ((t:ℝ)+1)/4 ≤ m := by linarith
          have hm0 : (0:ℝ) < m := by linarith
          have h1 := lower_perm hr m hm1 F hF
          have h2 := log_factorial m (by exact_mod_cast hm0)
          have h3 : Real.logb 2 m.factorial ≤ L + m * Real.logb 2 (b+1) := by
            rw [hL, ← Real.logb_pow, ← Real.logb_mul hF0.ne' (by positivity)]
            exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.factorial_pos m)
              (by exact_mod_cast h1)
          have h4 : ℓ - 2 ≤ Real.logb 2 m := by
            have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hm5
            rw [Real.logb_div (by linarith) (by norm_num), show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)] at this
            push_cast at this; linarith
          have h5 : Real.logb 2 ((b:ℝ)+1) ≤ ℓ/4 := by
            rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
            exact (by linarith : (b:ℝ)+1 ≤ ℓ+1).trans (log_small h17)
          have h6 : (m:ℝ) * (ℓ/2) ≤ L := by
            have a1 := mul_le_mul_of_nonneg_left h4 hm0.le
            have a2 := mul_le_mul_of_nonneg_left h5 hm0.le
            have a3 := mul_le_mul_of_nonneg_left (show (0:ℝ) ≤ ℓ/4 - 4 by linarith) hm0.le
            nlinarith
          have h7 : (t:ℝ)/4 * (ℓ/2) ≤ L := (mul_le_mul_of_nonneg_right hm4 (by linarith)).trans h6
          have h8 : (t:ℝ) * b ≤ t * ℓ := mul_le_mul_of_nonneg_left hlb (by linarith)
          linarith
        · right
          have h1 : (t:ℝ) + 1 ≤ 2^17 := by
            have := (Real.logb_lt_iff_lt_rpow (b := 2) (by norm_num) (by linarith)).1 h17
            have h2 : (2:ℝ)^(17:ℝ) = 2^17 := by norm_num
            rw [h2] at this; exact this.le
          calc (t:ℝ) * (b + 2*ℓ) ≤ 2^17 * 51 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
            _ ≤ 51*2^17*L := by nlinarith
    have hmin0 : 0 ≤ (t:ℝ) * (b + 2*ℓ) := by positivity
    calc lowC * min ((t:ℝ) * (r + ℓ)) ((s:ℝ)^2) ≤ lowC * (t * (b + 2*ℓ)) :=
          mul_le_mul_of_nonneg_left hmin hC.le
      _ ≤ L := by
        rcases hminb with h | h
        · calc lowC * (t * (b + 2*ℓ)) ≤ 1/24 * (24*L) := mul_le_mul hCle h hmin0 (by norm_num)
            _ = L := by ring
        · calc lowC * (t * (b + 2*ℓ)) ≤ lowC * (51*2^17*L) := mul_le_mul_of_nonneg_left h hC.le
            _ = L := by unfold lowC; field_simp

/-- The smallest size of a catalogue. -/
theorem smallest (t : ℕ) (ht : 1 ≤ t) (r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) (n : ℕ)
    (hn : IsLeast {n | ∃ F, Hosts t r F ∧ F.card = n} n) :
    lowC * min (t * (r + Real.logb 2 (t+1))) (((t:ℝ) - ⌊r⌋₊)^2) ≤ Real.logb 2 n ∧
    Real.logb 2 n ≤ 1933 * min (t * (r + Real.logb 2 (t+1))) (((t:ℝ) - ⌊r⌋₊)^2) := by
  obtain ⟨⟨F, hF, rfl⟩, hmin⟩ := hn
  refine ⟨lower_log ht r hr hrt F hF, ?_⟩
  obtain ⟨F', hF', h⟩ := upper_log ht r hr hrt
  refine le_trans ?_ h
  rcases Nat.eq_zero_or_pos F.card with h0 | h0
  · have := lower_lists hr 0 (Nat.zero_le _) F hF
    simp [h0] at this
  · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by exact_mod_cast hmin ⟨F', hF', rfl⟩)

theorem exists_smallest (t : ℕ) (ht : 1 ≤ t) (r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    {n | ∃ F, Hosts t r F ∧ F.card = n}.Nonempty := by
  obtain ⟨F', hF', _⟩ := upper_log ht r hr hrt
  exact ⟨_, F', hF', rfl⟩

end FiniteMath.SymmName
