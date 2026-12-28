module

public import Review.CorankFastProof.Reduce

@[expose] public section

/-! # A large low-order contribution gives a list from the collection -/

noncomputable section
namespace CorankFast
open Finset Sparse Matrix
open scoped BigOperators Classical

variable {N k u v J : ℕ}

/-- The numerical comparison for the sum over all weights. -/
lemma weights_small (hu : 16 ≤ u) (hv0 : 1 ≤ v) (hv : v ≤ u) (hN : 2^64*u^2*v ≤ N) :
    ((N+1 : ℕ):ℝ) * (2:ℝ)^(-((N:ℝ)/(2^40*u*v))) ≤ 1/(4*u) := by
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  have hvR : (1:ℝ) ≤ v := by exact_mod_cast hv0
  have hvu : (v:ℝ) ≤ u := by exact_mod_cast hv
  have hNR : 2^64*(u:ℝ)^2*v ≤ N := by exact_mod_cast hN
  set X : ℝ := N/(2^40*u*v) with hX
  have e : (N:ℝ) = 2^40*u*v*X := by rw [hX]; field_simp
  have hX1 : 2^24*(u:ℝ) ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]; nlinarith
  have hX0 : 0 < X := by nlinarith
  have h8 : X^4 ≤ 2^12*(2:ℝ)^(X/2) := by
    have h := pow_le_pow_left₀ (by positivity) (le_two_rpow (show 0 < X/8 by positivity)) 4
    rw [← Real.rpow_mul_natCast (by norm_num), show X/8*((4:ℕ):ℝ) = X/2 by push_cast; ring] at h
    rw [div_pow] at h
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2^12)
    linarith
  have h2 : (2:ℝ)^(X/2) ≤ 2^X := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hN1 : ((N+1 : ℕ):ℝ) ≤ 2^41*u*v*X := by
    push_cast
    rw [e]
    have : 1 ≤ (u:ℝ)*v*X := by
      have h1 : 1 ≤ (u:ℝ)*v := by nlinarith
      have h2 : 1 ≤ X := by nlinarith
      nlinarith
    nlinarith
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have hu3 : (u:ℝ)*v*u*X*2^43 ≤ X^4 := by
    have h1 : (u:ℝ)*v ≤ u*u := mul_le_mul_of_nonneg_left hvu (by positivity)
    have h3 : (u:ℝ)*u*u*2^43 ≤ X^3 := by
      have h4 := pow_le_pow_left₀ (by positivity) hX1 3
      nlinarith [pow_pos (show (0:ℝ) < u by linarith) 3]
    calc (u:ℝ)*v*u*X*2^43 ≤ (u*u)*u*X*2^43 := by gcongr
      _ = (u:ℝ)*u*u*2^43*X := by ring
      _ ≤ X^3*X := mul_le_mul_of_nonneg_right h3 hX0.le
      _ = X^4 := by ring
  have hu3' : (u:ℝ)*v*u*X*2^43*2^12 ≤ X^4 := by
    have h1 : (u:ℝ)*v ≤ u*u := mul_le_mul_of_nonneg_left hvu (by positivity)
    have h3 : (u:ℝ)*u*u*2^55 ≤ X^3 := by
      have h4 := pow_le_pow_left₀ (by positivity) hX1 3
      nlinarith [pow_pos (show (0:ℝ) < u by linarith) 3]
    calc (u:ℝ)*v*u*X*2^43*2^12 ≤ (u*u)*u*X*2^43*2^12 := by gcongr
      _ = (u:ℝ)*u*u*2^55*X := by ring
      _ ≤ X^3*X := mul_le_mul_of_nonneg_right h3 hX0.le
      _ = X^4 := by ring
  calc ((N+1 : ℕ):ℝ)*(4*u) ≤ 2^41*u*v*X*(4*u) := by gcongr
    _ = (u:ℝ)*v*u*X*2^43 := by ring
    _ ≤ 2^X := by linarith

/-- If all nonzero low vectors have weight above `N/(4uv)`, one weight is very popular. -/
theorem popular (V : Lifted N k J) (hu : 16 ≤ u) (hv0 : 1 ≤ v) (hv : v ≤ u)
    (hN : 2^64*u^2*v ≤ N) (hlong : ∀ z ∈ lowPart J k, (N:ℝ)/(4*u*v) < wt V z)
    (hS : 1/(4*(u:ℝ)) < lowSum V) :
    ∃ w : ℕ, (N:ℝ)/(4*u*v) < w ∧ (2^(w/2^42))^16 < #{z ∈ lowPart J k | wt V z = w} := by
  by_contra! hno
  apply not_le.mpr hS
  refine le_trans ?_ (weights_small hu hv0 hv hN)
  have hfib : lowSum V = ∑ w ∈ range (N+1), ∑ z ∈ lowPart J k with wt V z = w,
      ∏ i, Grid.b (V z i) := by
    rw [lowSum, sum_fiberwise_of_maps_to]
    exact fun z _ => mem_range.mpr (Nat.lt_succ_of_le (wt_le V z))
  rw [hfib, ← nsmul_eq_mul]
  nth_rw 2 [← card_range (N+1)]
  apply sum_le_card_nsmul
  intro w _
  rcases ({z ∈ lowPart J k | wt V z = w} : Finset _).eq_empty_or_nonempty with h0 | ⟨z0, h0⟩
  · rw [h0, sum_empty]
    positivity
  have hw : (N:ℝ)/(4*u*v) < w := by
    have := hlong z0 (mem_filter.mp h0).1
    rwa [(mem_filter.mp h0).2] at this
  calc ∑ z ∈ lowPart J k with wt V z = w, ∏ i, Grid.b (V z i)
      ≤ ∑ _z ∈ lowPart J k with wt V _z = w, (2:ℝ)^(-((w:ℝ)/2^37)) := by
        apply sum_le_sum
        intro z hz
        have := low_factor V (mem_filter.mp hz).1
        rwa [(mem_filter.mp hz).2] at this
    _ = #{z ∈ lowPart J k | wt V z = w} * (2:ℝ)^(-((w:ℝ)/2^37)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^((w:ℝ)/2^38) * (2:ℝ)^(-((w:ℝ)/2^37)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 : (#{z ∈ lowPart J k | wt V z = w} : ℝ) ≤ (2:ℝ)^((w/2^42*16 : ℕ):ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
          exact_mod_cast hno w hw
        refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have h2 : ((w/2^42 : ℕ):ℝ) ≤ (w:ℝ)/((2^42 : ℕ):ℝ) := Nat.cast_div_le
        push_cast at h2 ⊢
        linarith
    _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have e : (N:ℝ)/(2^40*u*v) = N/(4*u*v)/2^38 := by rw [div_div]; congr 1; ring
        rw [e]
        have := div_le_div_of_nonneg_right hw.le (by norm_num : (0:ℝ) ≤ 2^38)
        linarith

/-- A large low-order sum puts an independent list from the collection into the kernel. -/
theorem cheap (hu : 16 ≤ u) (hv0 : 4 ≤ v) (hv : v ≤ u) (hN : 2^64*u^2*v ≤ N) (hk : 1 ≤ k)
    (hJ : 1 ≤ J) (W : SignRank.Square N) (V : Lifted N k J) (e : Fin k → Fin N)
    (hp : ∀ z i, V z (e i) = z i) (hW : ∀ z, Lift.bits (ZMod (2^J)) W *ᵥ V z = 0)
    (hS : 1/(4*(u:ℝ)) < lowSum V) :
    ∃ d, 1 ≤ d ∧ d ≤ k ∧ ∃ w ∈ lists N k u v d, ∀ j, Kills W (w j) := by
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  have hvR : (4:ℝ) ≤ v := by exact_mod_cast hv0
  by_cases hshort : ∃ z ∈ lowPart J k, (wt V z : ℝ) ≤ N/(4*u*v)
  · obtain ⟨z, hz, hwt⟩ := hshort
    have hne : V z ≠ 0 := by
      intro h
      apply (mem_filter.mp hz).2.1
      funext i
      rw [← hp z i, h]
      rfl
    obtain ⟨w, hw, hMw, hs⟩ := Reduction.subset_kernel hne (hW z)
    refine ⟨1, le_rfl, hk, fun _ => w, mem_filter.mpr ⟨mem_univ _, ?_, Or.inl ⟨rfl, fun _ => ?_⟩⟩,
      fun _ => hMw⟩
    · exact linearIndependent_unique_iff.mpr hw
    · refine le_trans ?_ hwt
      exact_mod_cast card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hs i (mem_filter.mp hi).2⟩
  push Not at hshort
  obtain ⟨w, hw, hcard⟩ := popular V hu (by omega) hv hN hshort hS
  set t := w/2^42 with ht
  have hwt : w < 2^42*(t+1) := by rw [ht]; omega
  have hNw : 2^62*(u:ℝ) ≤ w := by
    refine le_trans ?_ hw.le
    rw [le_div_iff₀ (by positivity)]
    have : 2^64*(u:ℝ)^2*v ≤ N := by exact_mod_cast hN
    nlinarith
  have hNw' : 2^62*u ≤ w := by exact_mod_cast hNw
  have htu : 2^20*u ≤ t := by rw [ht]; omega
  obtain ⟨Y, hY, hYp⟩ := digits 16 _ (fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2.2) hcard
  -- as words
  let toLow (y : Host J k) : Witness.low (Host J k) 1 :=
    if h : (2^1 : ℕ) • y = 0 then ⟨y, h⟩ else 0
  have hlow {y} (hy : y ∈ Y) : (toLow y).val = y := by
    have h : (2^1 : ℕ) • y = 0 := by rw [pow_one]; exact (hYp y hy).1
    simp only [toLow, dite_eq_left h]
  let Y' : Finset (Vec N) := Y.image fun y => word hJ V (toLow y)
  have hY' : #Y' = #Y := by
    apply card_image_of_injOn
    intro x hx y hy he
    have := congrArg Subtype.val (word_injective hJ V hp he)
    rwa [hlow hx, hlow hy] at this
  have hmem : ∀ x ∈ Y', x ∈ words hJ V ∧ (weight x : ℝ) ≤ 2*w := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    refine ⟨⟨toLow y, rfl⟩, ?_⟩
    rw [word_weight, hlow hy]
    obtain ⟨-, z, hz, z', hz', i, rfl⟩ := hYp y hy
    have := wt_sub V z z' i
    rw [(mem_filter.mp hz).2, (mem_filter.mp hz').2] at this
    exact_mod_cast this.trans_eq (two_mul w).symm
  have htk : t ≤ k := by
    have h1 : #Y' ≤ 2^k := by
      refine le_trans ?_ (words_card hJ V)
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_le_card_of_injective (fun x : Y' => (⟨x.val, (hmem x.val x.property).1⟩ : words hJ V))
        fun x y h => Subtype.ext (congrArg (fun a => a.val) h)
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp ((hY.le.trans hY'.ge).trans h1)
  obtain ⟨I, x, hI, hli, hx⟩ := common_support (words hJ V) (words_finrank hJ V) htk (by omega) Y'
    hmem (hY.le.trans hY'.ge)
  have hwR : (w:ℝ) ≤ 2^42*(t+1) := by exact_mod_cast hwt.le
  have hd2 : (t:ℝ) ≤ 2*((t/2 : ℕ):ℝ) + 1 := by exact_mod_cast (show t ≤ 2*(t/2)+1 by omega)
  have hd3 : 2*((t/2 : ℕ):ℝ) ≤ t := by exact_mod_cast (show 2*(t/2) ≤ t by omega)
  have hd1 : (1:ℝ) ≤ ((t/2 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ t/2 by omega)
  refine ⟨t/2, by omega, by omega, x, mem_filter.mpr ⟨mem_univ _, hli, Or.inr ⟨by omega, I, ?_,
    fun j => ⟨(hx j).2.1, ?_⟩⟩⟩, fun j => ?_⟩
  · have ht0 : (2:ℝ) ≤ t := by linarith
    have h1 : (#I : ℝ)*t^2 ≤ 2^51*k^2*(t+1) := by
      refine hI.trans ?_
      have := mul_le_mul_of_nonneg_left hwR (by positivity : 0 ≤ 512*(k:ℝ)^2)
      linarith
    have h2 : ((t/2 : ℕ):ℝ)*(t+1) ≤ t^2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg #I : (0:ℝ) ≤ #I)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < t+1 by linarith)
    linarith
  · linarith [(hx j).2.2]
  · obtain ⟨y, hy⟩ := (hx j).1
    rw [← hy]
    exact word_kills hJ V hW y

end CorankFast
