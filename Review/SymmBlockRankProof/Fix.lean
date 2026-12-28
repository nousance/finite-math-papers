module

public import Review.SymmBlockRankProof.Pieces

@[expose] public section

/-! # Appendix A.5: fixing the projected columns -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount FiniteMath.SymmName
open scoped Classical

variable {s : ℕ}

theorem peel {t a : ℝ} {H P : ℕ} (h1 : (2:ℝ)^t ≤ H) (h2 : (H:ℝ) ≤ (2:ℝ)^a * P) : (2:ℝ)^(t-a) ≤ P := by
  rw [Real.rpow_sub two_pos, div_le_iff₀ (by positivity), mul_comm]
  exact h1.trans h2

theorem seed_count {R L : ℕ} (hL : 1 ≤ L) :
    (((univ : Finset (Finset (Fin R) × (Fin R → Cube s))).filter fun p =>
      L * p.1.card ≤ s ∧ ∀ i ∉ p.1, p.2 i = fun _ => false).card : ℝ) ≤ (2:ℝ)^((R:ℝ) + s*((s:ℝ)/L)) := by
  have L0 : (0:ℝ) < L := by exact_mod_cast hL
  let 𝒮 : Finset (Finset (Fin R)) := univ.filter fun S => L * S.card ≤ s
  let Y : Finset (Fin R) → Finset (Fin R → Cube s) := fun S =>
    Fintype.piFinset fun i => if i ∈ S then univ else {fun _ => false}
  have cY : ∀ S, (Y S).card = (2^s)^S.card := by
    intro S
    rw [Fintype.card_piFinset]
    have : ∀ i, (if i ∈ S then (univ : Finset (Cube s)) else {fun _ => false}).card = if i ∈ S then 2^s else 1 := by
      intro i; split_ifs <;> simp
    rw [prod_congr rfl fun i _ => this i, prod_ite_mem, univ_inter, prod_const]
  have cov : ((univ : Finset (Finset (Fin R) × (Fin R → Cube s))).filter fun p =>
      L * p.1.card ≤ s ∧ ∀ i ∉ p.1, p.2 i = fun _ => false) ⊆ 𝒮.biUnion fun S => {S} ×ˢ Y S := by
    rintro ⟨S, y⟩ h
    obtain ⟨-, h1, h2⟩ := mem_filter.1 h
    refine mem_biUnion.2 ⟨S, mem_filter.2 ⟨mem_univ _, h1⟩, mem_product.2 ⟨mem_singleton_self _, ?_⟩⟩
    refine Fintype.mem_piFinset.2 fun i => ?_
    split_ifs with hi
    · exact mem_univ _
    · exact mem_singleton.2 (h2 i hi)
  calc _ ≤ ((∑ S ∈ 𝒮, ({S} ×ˢ Y S).card : ℕ) : ℝ) := Nat.cast_le.2 ((card_le_card cov).trans card_biUnion_le)
    _ ≤ ∑ _S ∈ 𝒮, (2:ℝ)^((s:ℝ)*((s:ℝ)/L)) := by
        push_cast
        refine sum_le_sum fun S hS => ?_
        rw [card_product, card_singleton, one_mul, cY]
        have h1 : L * S.card ≤ s := (mem_filter.1 hS).2
        have h2 : (S.card:ℝ) ≤ s/L := by rw [le_div_iff₀ L0, mul_comm]; exact_mod_cast h1
        push_cast
        rw [← pow_mul, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast; gcongr
    _ ≤ (2:ℝ)^(R:ℝ) * (2:ℝ)^((s:ℝ)*((s:ℝ)/L)) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        have := card_le_univ 𝒮
        rw [Fintype.card_finset, Fintype.card_fin] at this
        rw [Real.rpow_natCast]; exact_mod_cast this
    _ = _ := (Real.rpow_add two_pos _ _).symm

set_option maxHeartbeats 1000000 in
theorem fix_projection {β B : ℝ} (hs : 1 ≤ s) {R L : ℕ} (hL : 1 ≤ L) (hRL : s + L < L*R)
    (hRect : RectangleAt β 869 B s) (hη : (s:ℝ)^(-β) ≤ (2:ℝ)⁻¹^L/4) (hB : 0 ≤ B) {U : Board s}
    (hU : U ∈ pivots s) {e : ℝ} (e0 : 0 ≤ e) (hr : Restricted e U) (𝒵 : Finset (Fin R → Cube s))
    (hz : ∀ z ∈ 𝒵, ∀ i j, i < j → Compatible U (z i) (z j)) {e₁ : ℝ} (e10 : 0 ≤ e₁)
    (h𝒵 : (2:ℝ)^((R:ℝ)*(s/2) - e₁) ≤ 𝒵.card) {a e₂ z₀ : ℝ} (ha : a = B*(s:ℝ)^(1-β))
    (he₂ : e₂ = e₁ + R + s*((s:ℝ)/L) + R*(a + scaleT s)) (hz₀ : z₀ = e₂/R + a + e/s) :
    ∃ (g : Frame s) (W : Fin R → Fin s → ℚ), Tight U z₀ g ∧ ∃ 𝒵' ⊆ 𝒵,
      (∀ z ∈ 𝒵', ∀ i, (mat g)ᵀ *ᵥ value (z i) = W i) ∧
      (2:ℝ)^((R:ℝ)*(s/2) - e₂ - 1300000*(R*(z₀+a) + e₂)) ≤ 𝒵'.card := by
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have L0 : (0:ℝ) < L := by exact_mod_cast hL
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h] at hRL; omega
    · exact h
  have R0 : (0:ℝ) < R := by exact_mod_cast hR1
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have e20 : 0 ≤ e₂ := by rw [he₂]; positivity
  have ze : 0 ≤ e₂/R := by positivity
  have zs : 0 ≤ e/s := by positivity
  have z00 : 0 ≤ z₀ := by rw [hz₀]; positivity
  have ne𝒵 : 𝒵.Nonempty := by
    have : (0:ℝ) < 𝒵.card := lt_of_lt_of_le (by positivity) h𝒵
    exact card_pos.1 (by exact_mod_cast this)
  -- seeds
  have hS : ∀ z : Fin R → Cube s, ∃ S : Finset (Fin R), z ∈ 𝒵 → L * S.card ≤ s ∧
      ∀ i ∉ S, z i ∈ heavy U L (cand U S z) := by
    intro z
    by_cases h : z ∈ 𝒵
    · obtain ⟨S, h1⟩ := seeds hL hRL hU z (hz z h); exact ⟨S, fun _ => h1⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S hS using hS
  obtain ⟨⟨S₀, y⟩, -, 𝒵₁, sub₁, eq₁, ne₁, c1⟩ := pigeon 𝒵 ne𝒵 _ (fun z => (S z, fun i => if i ∈ S z then z i else fun _ => false))
    (fun z hz' => mem_filter.2 ⟨mem_univ _, (hS z hz').1, fun i hi => if_neg hi⟩) (seed_count (s := s) (R := R) hL)
  set X := cand U S₀ y with hX
  set H := heavy U L X with hH
  have in1 : ∀ z ∈ 𝒵₁, (∀ i ∈ S₀, z i = y i) ∧ ∀ i ∉ S₀, z i ∈ H := by
    intro z hz'
    have h1 := sub₁ hz'
    have h2 := eq₁ z hz'
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    simp only at h3 h4
    have h5 : ∀ i ∈ S₀, z i = y i := fun i hi => by
      have := congrFun h4 i; rw [h3, if_pos hi] at this; exact this
    refine ⟨h5, fun i hi => ?_⟩
    have := (hS z h1).2 i (by rw [h3]; exact hi)
    have e : cand U (S z) z = X := by
      rw [h3, hX]
      exact filter_congr fun x _ => forall₂_congr fun i hi => by rw [h5 i hi]
    rwa [e] at this
  have hS₀ : L * S₀.card ≤ s := by
    obtain ⟨z, hz'⟩ := ne₁
    have h1 := sub₁ hz'
    have h2 := eq₁ z hz'
    have := (Prod.ext_iff.1 h2).1
    simp only at this
    rw [← this]; exact (hS z h1).1
  obtain ⟨i₀, hi₀⟩ : ∃ i, i ∉ S₀ := by
    by_contra h
    push Not at h
    have h1 : S₀ = univ := eq_univ_iff_forall.2 h
    rw [h1, card_univ, Fintype.card_fin] at hS₀; omega
  have neH : H.Nonempty := by obtain ⟨z, hz'⟩ := ne₁; exact ⟨z i₀, (in1 z hz').2 i₀ hi₀⟩
  have H0 : (0:ℝ) < H.card := by exact_mod_cast neH.card_pos
  have HX : (H.card:ℝ) ≤ X.card := by exact_mod_cast card_le_card (filter_subset _ _)
  -- pieces
  obtain ⟨F, F1, F2, F3⟩ := pieces_cover hs a0 U X H fun Y hY hn => by
    have := part_piece hs hRect L hη U hU X Y hY hn; rwa [← ha] at this
  have hκ : ∀ (z : Fin R → Cube s) (i : Fin R), ∃ P : Finset (Cube s), P ∈ insert ∅ F ∧
      (z ∈ 𝒵₁ → i ∉ S₀ → P ∈ F ∧ z i ∈ P) := by
    intro z i
    by_cases h : z ∈ 𝒵₁ ∧ i ∉ S₀
    · obtain ⟨P, p1, p2⟩ := mem_biUnion.1 (F3 ((in1 z h.1).2 i h.2))
      exact ⟨P, mem_insert_of_mem p1, fun _ _ => ⟨p1, p2⟩⟩
    · exact ⟨∅, mem_insert_self _ _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose K hK1 hK2 using hκ
  have cT2 : ((Fintype.piFinset fun _ : Fin R => insert ∅ F).card : ℝ) ≤ (2:ℝ)^((R:ℝ)*(a+scaleT s)) := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    push_cast
    rw [mul_comm (R:ℝ), Real.rpow_mul two_pos.le, Real.rpow_natCast]
    gcongr
    have p1 : 1 ≤ (2:ℝ)^a := Real.one_le_rpow one_le_two a0
    have h1 : ((insert ∅ F).card : ℝ) ≤ F.card + 1 := by exact_mod_cast card_insert_le _ _
    rw [Real.rpow_add two_pos, scaleT, Real.rpow_logb two_pos (by norm_num) (by linarith)]
    nlinarith
  obtain ⟨κ, -, 𝒵₂, sub₂, eq₂, ne₂, c2⟩ := pigeon 𝒵₁ ne₁ _ K (fun z _ => Fintype.mem_piFinset.2 fun i => hK1 z i) cT2
  have in2 : ∀ z ∈ 𝒵₂, ∀ i ∉ S₀, κ i ∈ F ∧ z i ∈ κ i := by
    intro z hz' i hi
    rw [← eq₂ z hz']; exact hK2 z i (sub₂ hz') hi
  have hκF : ∀ i ∉ S₀, κ i ∈ F := by obtain ⟨z, hz'⟩ := ne₂; exact fun i hi => (in2 z hz' i hi).1
  have low2 : (2:ℝ)^((R:ℝ)*(s/2) - e₂) ≤ 𝒵₂.card := by
    have h1 : (𝒵.card:ℝ) ≤ (2:ℝ)^(e₂ - e₁) * 𝒵₂.card := by
      calc (𝒵.card:ℝ) ≤ (2:ℝ)^((R:ℝ) + s*((s:ℝ)/L)) * ((2:ℝ)^((R:ℝ)*(a+scaleT s)) * 𝒵₂.card) :=
            c1.trans (mul_le_mul_of_nonneg_left c2 (by positivity))
        _ = _ := by rw [← mul_assoc, ← Real.rpow_add two_pos]; congr 2; rw [he₂]; ring
    have := peel h𝒵 h1
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  -- logarithmic sizes
  let ℓ : Fin R → ℝ := fun i => if i ∈ S₀ then 0 else Real.logb 2 (κ i).card
  have posκ : ∀ i ∉ S₀, (0:ℝ) < (κ i).card := fun i hi => by
    exact_mod_cast (F2 _ (hκF i hi)).2.1.card_pos
  have prodκ : ((𝒵₂.card : ℕ) : ℝ) ≤ (2:ℝ)^(∑ i, ℓ i) := by
    have h1 : 𝒵₂.card ≤ (Fintype.piFinset fun i => if i ∈ S₀ then {y i} else κ i).card :=
      card_le_card fun z hz' => Fintype.mem_piFinset.2 fun i => by
        split_ifs with hi
        · exact mem_singleton.2 ((in1 z (sub₂ hz')).1 i hi)
        · exact (in2 z hz' i hi).2
    refine (Nat.cast_le.2 h1).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Real.rpow_sum_of_pos two_pos]
    push_cast
    refine prod_congr rfl fun i _ => ?_
    simp only [ℓ]
    split_ifs with hi
    · simp
    · rw [Real.rpow_logb two_pos (by norm_num) (posκ i hi)]
  have sumℓ : (R:ℝ)*(s/2) - e₂ ≤ ∑ i, ℓ i := (Real.rpow_le_rpow_left_iff one_lt_two).1 (low2.trans prodκ)
  set h := Real.logb 2 H.card with hh
  have hpow : (2:ℝ)^h = H.card := Real.rpow_logb two_pos (by norm_num) H0
  have h0 : 0 ≤ h := Real.logb_nonneg one_lt_two (by exact_mod_cast neH.card_pos)
  have hup : h ≤ s/2 + a := by rw [ha]; exact heavy_half hs hRect L hη U hU X h (le_of_eq hpow)
  have ℓh : ∀ i, ℓ i ≤ h := by
    intro i; simp only [ℓ]; split_ifs with hi
    · exact h0
    · exact Real.logb_le_logb_of_le one_lt_two (posκ i hi) (by exact_mod_cast card_le_card (F2 _ (hκF i hi)).1)
  have hlow : (s:ℝ)/2 - e₂/R ≤ h := by
    have h1 : ∑ i, ℓ i ≤ R*h := by
      refine (sum_le_sum fun i _ => ℓh i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (R:ℝ)*(s/2) - e₂ ≤ R*h := sumℓ.trans h1
    have h3 : (R:ℝ)*(s/2 - e₂/R) = R*(s/2) - e₂ := by field_simp
    rw [← h3] at h2
    exact le_of_mul_le_mul_left h2 R0
  have Hbig : (2:ℝ)^((s:ℝ)/2 - e₂/R) ≤ H.card := by
    rw [← hpow]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hlow
  -- the first frame
  have heq : e = s*(e/s) := by field_simp
  have hez : ∀ z, z₀ ≤ z → e ≤ s*z := by
    intro z hz'
    calc e = s*(e/s) := heq
      _ ≤ s*z := by gcongr; linarith
  obtain ⟨P, p1, ⟨p2, Q, q1, q2, q3⟩, p3⟩ := part_piece hs hRect L hη U hU X H le_rfl neH
  rw [← ha] at q2 p3
  obtain ⟨g, hg, -⟩ := tight_pair hs hU hr p2 q1 q3 z00 (hez _ le_rfl)
    ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans (peel Hbig p3))
    ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans (peel (Hbig.trans HX) q2))
  -- all projections
  let ζ : Fin R → ℝ := fun i => if i ∈ S₀ then 0 else 1300000*(s/2 + (z₀+a) - ℓ i)
  let 𝒯 : Finset (Fin R → Fin s → ℚ) := Fintype.piFinset fun i => if i ∈ S₀ then {(mat g)ᵀ *ᵥ value (y i)} else
    (κ i).image fun x => (mat g)ᵀ *ᵥ value x
  have cT3 : (𝒯.card : ℝ) ≤ (2:ℝ)^(1300000*(R*(z₀+a) + e₂)) := by
    have h1 : (𝒯.card : ℝ) ≤ (2:ℝ)^(∑ i, ζ i) := by
      simp only [𝒯]
      rw [Fintype.card_piFinset, Real.rpow_sum_of_pos two_pos]
      push_cast
      refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
      simp only [ζ]
      split_ifs with hi
      · simp
      · have hPi := (F2 _ (hκF i hi)).2
        obtain ⟨n1, Q', n2, l1, l2⟩ := hPi
        have ℓi : ℓ i = Real.logb 2 (κ i).card := if_neg hi
        have powi : (2:ℝ)^(ℓ i) = (κ i).card := by rw [ℓi]; exact Real.rpow_logb two_pos (by norm_num) (posκ i hi)
        have zi : z₀ ≤ s/2 + (z₀+a) - ℓ i := by linarith [ℓh i]
        refine project_all hs hU hr n1 n2 l2 (z00.trans zi) (hez _ zi) ?_ ?_ g (hg.mono zi)
        · rw [← powi]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        · exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans (peel (Hbig.trans HX) l1)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have h2 : ∑ i, ζ i ≤ ∑ i, 1300000*(s/2 + (z₀+a) - ℓ i) := by
      refine sum_le_sum fun i _ => ?_
      simp only [ζ]; split_ifs with hi
      · have : ℓ i = 0 := if_pos hi
        rw [this, sub_zero]; positivity
      · exact le_rfl
    refine h2.trans ?_
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  obtain ⟨W, -, 𝒵₃, sub₃, eq₃, -, c3⟩ := pigeon 𝒵₂ ne₂ 𝒯 (fun z i => (mat g)ᵀ *ᵥ value (z i)) (fun z hz' =>
    Fintype.mem_piFinset.2 fun i => by
      split_ifs with hi
      · rw [(in1 z (sub₂ hz')).1 i hi]; exact mem_singleton_self _
      · exact mem_image_of_mem _ (in2 z hz' i hi).2) cT3
  exact ⟨g, W, hg, 𝒵₃, sub₃.trans (sub₂.trans sub₁), fun z hz' i => congrFun (eq₃ z hz') i, peel low2 c3⟩

end FiniteMath.SymmBlockRank
