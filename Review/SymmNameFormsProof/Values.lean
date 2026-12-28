module

public import Review.SymmNameFormsProof.Rect
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Constant rectangles by repeated splitting of the value set -/

noncomputable section
namespace FiniteMath.SymmForms
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

theorem Fac.mono {n m : ℕ} {F : I → J → ℝ} (h : Fac n F) (hnm : n ≤ m) : Fac m F := by
  obtain ⟨κ, i, a, b, hc, hF⟩ := h; exact ⟨κ, i, a, b, hc.trans hnm, hF⟩

theorem Fac.smul {n : ℕ} {F : I → J → ℝ} (h : Fac n F) (c : ℝ) : Fac n fun i j => c * F i j := by
  obtain ⟨κ, i, a, b, hc, hF⟩ := h
  refine ⟨κ, i, fun i k => c * a i k, b, hc, fun i j => ?_⟩
  dsimp only
  rw [hF, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem Fac.sub {I' J' : Type} [Fintype I'] [Fintype J'] {n : ℕ} {F : I → J → ℝ} (h : Fac n F) (u : I' → I) (v : J' → J) :
    Fac n fun i j => F (u i) (v j) := by
  obtain ⟨κ, i, a, b, hc, hF⟩ := h
  exact ⟨κ, i, fun i => a (u i), fun k j => b k (v j), hc, fun i j => hF _ _⟩

theorem rank_of_fac {n : ℕ} {F : I → J → ℝ} (h : Fac n F) : (Matrix.of F).rank ≤ n := by
  classical
  obtain ⟨κ, _, a, b, hc, hF⟩ := h
  have : Matrix.of F = Matrix.of a * Matrix.of b := by
    ext i j; rw [Matrix.mul_apply]; exact hF i j
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans hc)

theorem rank_pos (M : Matrix I J ℝ) (i : I) (j : J) (h : M i j ≠ 0) : 0 < M.rank := by
  by_contra h0
  obtain ⟨κ, _, a, b, hc, hF⟩ := fac_of_rank M
  have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (by omega)
  exact h (by rw [hF]; simp)

/-- The cost of one split. -/
theorem split_size (n : ℕ) {c : ℝ} (hc : 0 < c) (R : ℕ) (hR : 1 ≤ R) (ρ : ℕ) (hρ0 : 0 < ρ) (hρ : ρ ≤ R + 1) :
    ∃ m : ℕ, Real.log (16*(((R+1)^n : ℕ):ℝ)) ≤ m * (Real.exp (-1) * (c / Real.sqrt ρ)) ∧
      8 * (4:ℝ)^m ≤ 2^((5 + 12*(3+n)/c) * Real.sqrt R * Real.logb 2 (R+1)) := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hs1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.2 hR'
  set ℓ := Real.logb 2 ((R:ℝ)+1) with hℓ
  have hl : 1 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  have hρs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 (by exact_mod_cast hρ0)
  have hρ2 : Real.sqrt ρ ≤ 2 * Real.sqrt R := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have : (ρ:ℝ) ≤ R + 1 := by exact_mod_cast hρ
    linarith
  have hlog : Real.log (16*(((R+1)^n : ℕ):ℝ)) ≤ (3+n) * ℓ := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, show (16:ℝ) = 2^(4:ℕ) by norm_num, Real.log_pow]
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log ((R:ℝ)+1) ≤ ℓ := by
      rw [hℓ, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      have : 0 ≤ Real.log ((R:ℝ)+1) := Real.log_nonneg (by linarith)
      nlinarith
    push_cast
    have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hlog0 : 0 ≤ Real.log (16*(((R+1)^n : ℕ):ℝ)) := Real.log_nonneg (by
    have : (1:ℝ) ≤ ((R+1)^n : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    linarith)
  set κ := Real.exp (-1) * (c / Real.sqrt ρ) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨⌈Real.log (16*(((R+1)^n : ℕ):ℝ)) / κ⌉₊, ?_, ?_⟩
  · rw [← div_le_iff₀ hκ0]; exact Nat.le_ceil _
  · set m := ⌈Real.log (16*(((R+1)^n : ℕ):ℝ)) / κ⌉₊
    have h1 : (m:ℝ) < Real.log (16*(((R+1)^n : ℕ):ℝ)) / κ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1/κ ≤ 6 * Real.sqrt R / c := by
      have e1 : 1/κ = Real.exp 1 * Real.sqrt ρ / c := by
        rw [hκ, Real.exp_neg]; field_simp
      rw [e1]
      have := Real.exp_one_lt_d9
      refine div_le_div_of_nonneg_right ?_ hc.le
      calc Real.exp 1 * Real.sqrt ρ ≤ 3 * (2 * Real.sqrt R) := mul_le_mul (by linarith) hρ2 hρs.le (by norm_num)
        _ = _ := by ring
    have h3 : Real.log (16*(((R+1)^n : ℕ):ℝ)) / κ ≤ (3+n) * ℓ * (6 * Real.sqrt R / c) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hlog h2 (by positivity) (by positivity)
    have h4 : (3:ℝ) + 2*m ≤ (5 + 12*(3+n)/c) * Real.sqrt R * ℓ := by
      have a1 : 1 ≤ Real.sqrt R * ℓ := one_le_mul_of_one_le_of_one_le hs1 hl
      have a2 : (5 + 12*(3+n)/c) * Real.sqrt R * ℓ = 5 * (Real.sqrt R * ℓ) + 2 * ((3+n) * ℓ * (6 * Real.sqrt R / c)) := by ring
      rw [a2]; linarith
    have h5 : 8 * (4:ℝ)^m = 2^((3:ℝ) + 2*m) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
    rw [h5]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h4

theorem finite_rect (n : ℕ) : ∀ T : Finset ℝ, T.card = n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) (R : ℕ), 1 ≤ R →
      M.rank ≤ R → (∀ i j, M i j ∈ T) → ∃ (A : Finset I) (B : Finset J) (v : ℝ),
        (Fintype.card I : ℝ) ≤ 2^(C * Real.sqrt R * Real.logb 2 (R+1)) * A.card ∧
        (Fintype.card J : ℝ) ≤ 2^(C * Real.sqrt R * Real.logb 2 (R+1)) * B.card ∧
        ∀ i ∈ A, ∀ j ∈ B, M i j = v := by
  classical
  induction n with
  | zero =>
    intro T hT
    refine ⟨0, le_rfl, ?_⟩
    intro I J _ _ _ _ M R _ _ hM
    rw [card_eq_zero.1 hT] at hM
    exact absurd (hM (Classical.arbitrary I) (Classical.arbitrary J)) (by simp)
  | succ n ih =>
    intro T hT
    have hTn : T.Nonempty := card_pos.1 (by omega)
    set a := T.max' hTn with ha
    set T₂ := T.erase a with hT₂
    have haT : a ∈ T := T.max'_mem hTn
    have hcard : T₂.card = n := by rw [hT₂, card_erase_of_mem haT, hT]; rfl
    obtain ⟨C₂, hC₂, hind⟩ := ih T₂ hcard
    rcases T₂.eq_empty_or_nonempty with h0 | hT₂n
    · refine ⟨0, le_rfl, ?_⟩
      intro I J _ _ _ _ M R _ _ hM
      refine ⟨univ, univ, a, by simp, by simp, fun i _ j _ => ?_⟩
      by_contra h
      have : M i j ∈ T₂ := mem_erase.2 ⟨h, hM i j⟩
      rw [h0] at this; simp at this
    set b := T₂.max' hT₂n with hb
    have hbT : b ∈ T₂ := T₂.max'_mem hT₂n
    have hba : b < a := lt_of_le_of_ne (T.le_max' b (mem_of_mem_erase hbT)) (ne_of_mem_erase hbT)
    let μ := (a+b)/2
    let Δ := ∑ t ∈ T, |t - μ|
    have hΔ : ∀ t ∈ T, |t - μ| ≤ Δ := fun t ht => single_le_sum (f := fun t => |t - μ|) (fun _ _ => abs_nonneg _) ht
    have hΔ0 : 0 < Δ := by
      refine lt_of_lt_of_le ?_ (hΔ a haT)
      rw [abs_pos]; simp only [μ]; intro h; linarith
    let c := (a-b)/2/Δ
    have hc0 : 0 < c := div_pos (by linarith) hΔ0
    refine ⟨(5 + 12*(3+(n+1:ℕ))/c) + C₂, by positivity, ?_⟩
    intro I J _ _ _ _ M R hR hrk hM
    have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
    have hℓ : 0 ≤ Real.logb 2 ((R:ℝ)+1) := Real.logb_nonneg (by norm_num) (by linarith)
    have hfac : Fac R M := (fac_of_rank M).mono hrk
    have hfull : ∀ (Q : I → J → ℝ) (s : ℝ), (s = 1 ∨ s = -1) → Fac ((R+1)^(n+1)) Q →
        (∀ i j, Q i j = 0 → (a-b)/2 ≤ s * (M i j - μ)) → (∀ i j, Q i j ≠ 0 → s * (M i j - μ) ≤ -((a-b)/2)) →
        Fintype.card I * Fintype.card J ≤ 2 * ((univ ×ˢ univ).filter fun p : I × J => Q p.1 p.2 = 0).card →
        ∃ (A : Finset I) (B : Finset J),
          (Fintype.card I : ℝ) ≤ 2^((5 + 12*(3+(n+1:ℕ))/c) * Real.sqrt R * Real.logb 2 (R+1)) * A.card ∧
          (Fintype.card J : ℝ) ≤ 2^((5 + 12*(3+(n+1:ℕ))/c) * Real.sqrt R * Real.logb 2 (R+1)) * B.card ∧
          ∀ i ∈ A, ∀ j ∈ B, Q i j = 0 := by
      intro Q s hs hQ h1 h2 hhalf
      let M' : Matrix I J ℝ := Matrix.of fun i j => (s/Δ) * (M i j - μ)
      have hM'e : ∀ i j, M' i j = s * (M i j - μ) / Δ := fun i j => by
        change (s/Δ) * (M i j - μ) = _; ring
      have hM' : ∀ i j, |M' i j| ≤ 1 := by
        intro i j
        rw [hM'e, abs_div, abs_of_pos hΔ0, div_le_one hΔ0, abs_mul]
        have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
        rw [this, one_mul]; exact hΔ _ (hM i j)
      have g1 : ∀ i j, Q i j = 0 → c ≤ M' i j := fun i j h => by
        rw [hM'e]; exact div_le_div_of_nonneg_right (h1 i j h) hΔ0.le
      have g2 : ∀ i j, Q i j ≠ 0 → M' i j ≤ -c := fun i j h => by
        rw [hM'e, ← neg_div]; exact div_le_div_of_nonneg_right (h2 i j h) hΔ0.le
      have hrk' : M'.rank ≤ R + 1 := rank_of_fac ((hfac.sub_const μ).smul (s/Δ))
      have hpos : 0 < M'.rank := by
        refine rank_pos M' (Classical.arbitrary I) (Classical.arbitrary J) fun h => ?_
        by_cases hq : Q (Classical.arbitrary I) (Classical.arbitrary J) = 0
        · have := g1 _ _ hq; linarith
        · have := g2 _ _ hq; linarith
      obtain ⟨m, hm1, hm2⟩ := split_size (n+1) hc0 R hR M'.rank hpos hrk'
      obtain ⟨A, B, hA, hB, hz⟩ := split M' hM' hpos hc0 Q (by positivity) hQ g1 g2 hhalf m hm1
      exact ⟨A, B, hA.trans (mul_le_mul_of_nonneg_right hm2 (Nat.cast_nonneg _)),
        hB.trans (mul_le_mul_of_nonneg_right hm2 (Nat.cast_nonneg _)), hz⟩
    have hval : ∀ i j, M i j ≠ a → M i j ≤ b := fun i j h => T₂.le_max' _ (mem_erase.2 ⟨h, hM i j⟩)
    set E := 5 + 12*(3+((n+1:ℕ):ℝ))/c with hE
    have hE0 : 0 ≤ E := by positivity
    have hexp : (2:ℝ)^((E + C₂) * Real.sqrt R * Real.logb 2 (R+1)) =
        2^(E * Real.sqrt R * Real.logb 2 (R+1)) * 2^(C₂ * Real.sqrt R * Real.logb 2 (R+1)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hone : (1:ℝ) ≤ 2^(C₂ * Real.sqrt R * Real.logb 2 (R+1)) := Real.one_le_rpow (by norm_num) (by positivity)
    let g := ((univ ×ˢ univ).filter fun p : I × J => M p.1 p.2 = a).card
    by_cases hg : Fintype.card I * Fintype.card J ≤ 2 * g
    · -- the largest value is marked
      have hiff : ∀ i j, M i j - a = 0 ↔ M i j = a := fun i j => sub_eq_zero
      obtain ⟨A, B, hA, hB, hz⟩ := hfull (fun i j => M i j - a) 1 (Or.inl rfl)
        ((hfac.sub_const a).mono (by
          calc R + 1 = (R+1)^1 := (pow_one _).symm
            _ ≤ (R+1)^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)))
        (fun i j h => by rw [(hiff i j).1 h]; simp only [μ]; linarith)
        (fun i j h => by
          have := hval i j fun h' => h ((hiff i j).2 h')
          simp only [μ]; linarith)
        (by simp only [hiff]; exact hg)
      refine ⟨A, B, a, ?_, ?_, fun i hi j hj => (hiff i j).1 (hz i hi j hj)⟩
      · refine hA.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        rw [hexp]; exact le_mul_of_one_le_right (by positivity) hone
      · refine hB.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        rw [hexp]; exact le_mul_of_one_le_right (by positivity) hone
    · have hiff : ∀ i j, ∏ t ∈ T₂, (M i j - t) = 0 ↔ M i j ≠ a := by
        intro i j
        rw [prod_eq_zero_iff]
        constructor
        · rintro ⟨t, ht, h⟩
          rw [sub_eq_zero.1 h]; exact ne_of_mem_erase ht
        · intro h; exact ⟨M i j, mem_erase.2 ⟨h, hM i j⟩, sub_self _⟩
      obtain ⟨A, B, hA, hB, hz⟩ := hfull (fun i j => ∏ t ∈ T₂, (M i j - t)) (-1) (Or.inr rfl)
        ((hfac.poly T₂).mono (by
          rw [hcard]; exact Nat.pow_le_pow_right (by omega) (by omega)))
        (fun i j h => by
          have := hval i j ((hiff i j).1 h)
          simp only [μ]; linarith)
        (fun i j h => by
          have : M i j = a := by by_contra h'; exact h ((hiff i j).2 h')
          rw [this]; simp only [μ]; linarith)
        (by
          simp only [hiff]
          have := card_filter_add_card_filter_not (s := (univ ×ˢ univ : Finset (I × J))) (fun p => M p.1 p.2 = a)
          rw [card_product, card_univ, card_univ] at this
          simp only [Ne]; omega)
      have hAn : A.Nonempty := by
        rw [nonempty_iff_ne_empty]; rintro rfl
        have : 0 < Fintype.card I := Fintype.card_pos
        have : (0:ℝ) < Fintype.card I := by exact_mod_cast this
        simp at hA
      have hBn : B.Nonempty := by
        rw [nonempty_iff_ne_empty]; rintro rfl
        have : 0 < Fintype.card J := Fintype.card_pos
        have : (0:ℝ) < Fintype.card J := by exact_mod_cast this
        simp at hB
      have := hAn.to_subtype
      have := hBn.to_subtype
      obtain ⟨A₁, B₁, v, hA₁, hB₁, hv⟩ := hind A B (Matrix.of fun i j => M i j) R hR
        (rank_of_fac (hfac.sub Subtype.val Subtype.val))
        (fun i j => mem_erase.2 ⟨(hiff i j).1 (hz i i.2 j j.2), hM i j⟩)
      rw [Fintype.card_coe] at hA₁ hB₁
      refine ⟨A₁.map (Function.Embedding.subtype _), B₁.map (Function.Embedding.subtype _), v, ?_, ?_, ?_⟩
      · rw [card_map, hexp, mul_assoc]
        exact hA.trans (mul_le_mul_of_nonneg_left hA₁ (by positivity))
      · rw [card_map, hexp, mul_assoc]
        exact hB.trans (mul_le_mul_of_nonneg_left hB₁ (by positivity))
      · intro i hi j hj
        obtain ⟨i', hi', rfl⟩ := mem_map.1 hi
        obtain ⟨j', hj', rfl⟩ := mem_map.1 hj
        exact hv i' hi' j' hj'

end FiniteMath.SymmForms
