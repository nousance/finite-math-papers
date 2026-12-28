module

public import Review.SymmCountControlProof.Tuples
public import Review.SymmCountPivotProof.Factor

@[expose] public section

/-! # The quantitative named-pivot count -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

/-- The arithmetic of the families: all losses are of order `s^2 / log s`. -/
theorem tuple_exponent {β B η x τ L s b0 R g : ℝ} (hs : 1 ≤ s) (β0 : 0 < β) (hB : 0 ≤ B)
    (hx : x = s^β) (τ1 : 1 ≤ τ) (hτx : τ^2 ≤ x) (hτs : τ^2 ≤ s) (hsτ : Real.logb 2 s ≤ τ)
    (hη : η = 4/x) (hL : L = Real.logb 2 (1/η)) (hL2 : β/4*τ ≤ L) (l : ℕ)
    (hl : (l:ℝ) ≤ (2*s+1)/L + 1) (R0 : 0 ≤ R) (Rs : R ≤ s) (g0 : 0 ≤ g) (gs : g ≤ s) :
    R + R/2*(Real.logb 2 (2*s/η) + (b0 + 2*(B*s^(1-β)))) + g*l ≤
      R*b0/2 + (3 + β + B + 12/β) * (s^2/τ) := by
  have s0 : 0 < s := by linarith
  have τ0 : 0 < τ := by linarith
  have x0 : 0 < x := by nlinarith
  have x1 : 1 ≤ x := by nlinarith
  set U := s^2/τ with hU
  have U0 : 0 < U := by positivity
  have sU : s*τ ≤ U := by
    rw [hU, le_div_iff₀ τ0]; nlinarith
  have sU' : s ≤ U := by nlinarith
  have lx : Real.logb 2 x = β * Real.logb 2 s := by
    rw [hx, Real.logb_rpow_eq_mul_logb_of_pos s0]
  have ls : 0 ≤ Real.logb 2 s := Real.logb_nonneg one_lt_two hs
  have e1 : Real.logb 2 (2*s/η) ≤ (1+β)*τ := by
    have h : 2*s/η ≤ s*x := by
      rw [hη]
      have : 2*s/(4/x) = s*x/2 := by field_simp; norm_num
      rw [this]; have := mul_pos s0 x0; linarith
    have ηp : 0 < η := by rw [hη]; positivity
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity) h).trans ?_
    rw [Real.logb_mul s0.ne' x0.ne', lx]
    nlinarith
  have e2 : s * s^(1-β) ≤ U := by
    have : s * s^(1-β) = s^2/x := by
      rw [hx, Real.rpow_sub s0, Real.rpow_one]; ring
    rw [this, hU]
    have : τ ≤ x := by nlinarith
    gcongr
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) hL2
  have e3 : (l:ℝ) ≤ 12*s/(β*τ) + 1 := by
    refine hl.trans ?_
    have : (2*s+1)/L ≤ (3*s)/(β/4*τ) := by
      gcongr; linarith
    have e : (3*s)/(β/4*τ) = 12*s/(β*τ) := by field_simp; norm_num
    linarith
  have e4 : g*l ≤ 12/β*U + s := by
    calc g*l ≤ s*(12*s/(β*τ)+1) := by gcongr
      _ = _ := by rw [hU]; field_simp
  have e5 : R/2*Real.logb 2 (2*s/η) ≤ (1+β)*U := by
    calc R/2*Real.logb 2 (2*s/η) ≤ R/2*((1+β)*τ) := by gcongr
      _ ≤ s*((1+β)*τ) := by gcongr; linarith
      _ = (1+β)*(s*τ) := by ring
      _ ≤ _ := by gcongr
  have e6 : R*(B*s^(1-β)) ≤ B*U := by
    have : 0 ≤ s^(1-β) := by positivity
    calc R*(B*s^(1-β)) ≤ s*(B*s^(1-β)) := by gcongr
      _ = B*(s*s^(1-β)) := by ring
      _ ≤ _ := by gcongr
  nlinarith

/-- For `s` large, the families cost half of `|T| b₀` bits, up to `O(s^2/log s)`. -/
theorem tuple_cost {c : ℕ} {p : ℕ} [Fact p.Prime] (hc : CharBound p c) :
    ∃ (E : ℝ) (s₀ : ℕ), 0 ≤ E ∧ 1 ≤ s₀ ∧ ∀ (s d : ℕ), s₀ ≤ s → 2*d ≤ s →
      ∀ (U : Matrix (Fin s) (Fin s) ℚ), IntB (s+2) U → ∀ (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ),
      Tame (s+2) (2*s) Λ₁ → Tame (s+2) (2*s) Λ₂ →
      ∀ (A T Δ₂ Δ₁ : Finset (Fin s)), Δ₂ ⊆ A \ T → Δ₁ ⊆ Aᶜ \ T →
      ∀ (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ),
      core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 → P * core U Λ₁ Λ₂ T Δ₂ Δ₁ = 1 →
      (((univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 → Fits U Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')).card : ℝ) ≤
      (2:ℝ)^((T.card : ℝ) * (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ)/2 +
        E * ((s:ℝ)^2/Real.logb 2 (s+2))) := by
  obtain ⟨β, β0, hrect⟩ := rectangle_of_charBound hc
  obtain ⟨B₁, s₁, hR₁⟩ := hrect 869 (by norm_num)
  set B := max B₁ 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  have hR : ∀ s : ℕ, s₁ ≤ s → RectangleAt β 869 B s := by
    intro s hs X Y _ _ _ _ C h1 h2 E h3 δ h4 h5
    obtain ⟨X', Y', a1, a2, a3, a4, a5, a6⟩ := hR₁ s hs X Y C h1 h2 E h3 δ h4 h5
    have : B₁ * (s:ℝ)^(1-β) ≤ B * (s:ℝ)^(1-β) := by gcongr; exact le_max_left _ _
    exact ⟨X', Y', a1, a2, a3, a4, a5.trans this, a6.trans this⟩
  obtain ⟨s₂, h₂1, hs₂⟩ := eventually_scale β 256 β0
  obtain ⟨s₃, h₃1, hs₃⟩ := eventually_scale 1 2 one_pos
  refine ⟨3+β+B+12/β, max s₁ (max s₂ s₃), by positivity, le_max_of_le_right (le_max_of_le_left h₂1), ?_⟩
  intro s d hs hd U hU Λ₁ Λ₂ t₁ t₂ A T Δ₂ Δ₁ hΔ₂ hΔ₁ P p1 p2
  have hsR := hR s ((le_max_left _ _).trans hs)
  obtain ⟨x256, hτx⟩ := hs₂ s ((le_max_left _ _).trans ((le_max_right _ _).trans hs))
  obtain ⟨s2, hτs⟩ := hs₃ s ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  rw [Real.rpow_one] at s2 hτs
  set τ := Real.logb 2 ((s:ℝ)+2) with hτ
  set x := (s:ℝ)^β with hx
  have s0 : (0:ℝ) < s := by linarith
  have x0 : 0 < x := by linarith
  have τ1 : 1 ≤ τ := by
    rw [hτ, Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith
  have lsτ : Real.logb 2 s ≤ τ := Real.logb_le_logb_of_le one_lt_two s0 (by linarith)
  have τls : τ ≤ 2*Real.logb 2 s := by
    have : Real.logb 2 ((s:ℝ)^2) = 2*Real.logb 2 s := by rw [Real.logb_pow]; norm_num
    rw [← this]; exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
  have lx : Real.logb 2 x = β * Real.logb 2 s := Real.logb_rpow_eq_mul_logb_of_pos s0
  have l4 : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have lx8 : 8 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le one_lt_two x0]
    calc (2:ℝ)^(8:ℝ) = 256 := by rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ x := x256
  set η := 4/x with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one x0]; linarith
  set L := Real.logb 2 (1/η) with hL
  have Leq : L = Real.logb 2 x - 2 := by
    rw [hL, hη, one_div_div, Real.logb_div x0.ne' (by norm_num), l4]
  have L0 : 0 < L := by linarith
  have hL2 : β/4*τ ≤ L := by
    have : β*τ ≤ β*(2*Real.logb 2 s) := by gcongr
    rw [Leq]; rw [lx] at lx8 ⊢; linarith
  set l : ℕ := ⌈(2*(s:ℝ)+1)/L⌉₊ with hl
  have l1 : (l:ℝ) ≤ (2*s+1)/L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have l2 : (2*(s:ℝ)+1) ≤ L*l := by
    have := Nat.le_ceil ((2*(s:ℝ)+1)/L)
    rw [div_le_iff₀ L0] at this; linarith
  have ηL : η = (2:ℝ)^(-L) := by
    rw [hL, one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) η0]
  set g := (kept A T Δ₂ Δ₁).card with hg
  have gs : g ≤ s := by have := card_le_univ (kept A T Δ₂ Δ₁); rwa [Fintype.card_fin] at this
  have Ts : T.card ≤ s := by have := card_le_univ T; rwa [Fintype.card_fin] at this
  have gsR : (g:ℝ) ≤ s := by exact_mod_cast gs
  have small : (s:ℝ) * 2^g * η^l < 1 := by
    have e1 : (s:ℝ) ≤ (2:ℝ)^(s:ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
    have e2 : (2:ℝ)^g = (2:ℝ)^(g:ℝ) := (Real.rpow_natCast _ _).symm
    have e3 : η^l = (2:ℝ)^(-L*l) := by rw [ηL, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    calc (s:ℝ) * 2^g * η^l ≤ (2:ℝ)^(s:ℝ) * (2:ℝ)^(g:ℝ) * (2:ℝ)^(-L*l) := by rw [e2, e3]; gcongr
      _ = (2:ℝ)^((s:ℝ)+g+(-L*l)) := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have key := tuple_card (β := β) (B := B) (η := η) (by exact_mod_cast (by linarith : (1:ℝ) ≤ s)) hd hsR hB
    η0 η1 (by
      rw [hη, Real.rpow_neg s0.le, ← hx]; rw [div_div, mul_comm, ← div_div]; norm_num) U hU Λ₁ Λ₂ t₁ t₂
    A T Δ₂ Δ₁ hΔ₂ hΔ₁ P p1 p2 l small
  refine key.trans ?_
  set b0 : ℝ := (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) with hb0
  have q0 : 0 < 2*(s:ℝ)/η := by positivity
  have ex := tuple_exponent (b0 := b0) (R := T.card) (g := g) (by linarith : (1:ℝ) ≤ s) β0 hB hx τ1 hτx hτs lsτ
    hη hL hL2 l l1 (by positivity) (by exact_mod_cast Ts) (by positivity) gsR
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le one_le_two ex)
  have f1 : 2*(s:ℝ)/η * (2:ℝ)^(b0 + 2*(B*(s:ℝ)^(1-β))) =
      (2:ℝ)^(Real.logb 2 (2*s/η) + (b0 + 2*(B*(s:ℝ)^(1-β)))) := by
    rw [Real.rpow_add two_pos (Real.logb 2 (2*s/η)), Real.rpow_logb two_pos (by norm_num) q0]
  have f2 : Real.sqrt (2*(s:ℝ)/η * (2:ℝ)^(b0 + 2*(B*(s:ℝ)^(1-β))))^T.card =
      (2:ℝ)^((T.card:ℝ)/2*(Real.logb 2 (2*s/η) + (b0 + 2*(B*(s:ℝ)^(1-β))))) := by
    rw [f1, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1; ring
  have f3 : ((2:ℝ)^g)^l = (2:ℝ)^((g:ℝ)*l) := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast]
  have f4 : (2:ℝ)^T.card = (2:ℝ)^(T.card:ℝ) := (Real.rpow_natCast _ _).symm
  rw [f2, f3, f4, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]

theorem rank_sum_le {a b : Type} [Fintype a] [Fintype b] (M N : Matrix a b ℚ) :
    (M + N).rank ≤ M.rank + N.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  have : LinearMap.range (M+N).mulVecLin ≤ LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono this).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- An invertible pivot whose cross pairing has rank `r` gives a bordered matrix of rank at most `s+r`. -/
theorem bordered_rank {s d : ℕ} (U : Matrix (Fin s) (Fin s) ℚ) (hU : IsUnit U.det)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ) :
    (bordered U Λ₁ Λ₂).rank ≤ s + (Λ₁ᵀ * U⁻¹ * Λ₂).rank := by
  let E₂ : Matrix (Fin s ⊕ Fin d) (Fin d) ℚ := fromRows 0 1
  have e : bordered U Λ₁ Λ₂ = fromRows U Λ₁ᵀ * fromCols 1 (U⁻¹ * Λ₂) +
      E₂ * (Λ₁ᵀ * U⁻¹ * Λ₂) * (-E₂ᵀ) := by
    simp only [E₂, transpose_fromRows, fromRows_mul, mul_fromCols, bordered, Matrix.mul_neg]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, ← Matrix.mul_assoc]
    ext (i | i) (j | j) <;> simp
  rw [e]
  refine (rank_sum_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
    rw [Fintype.card_fin]
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The count of pivots by the rank of their pairing on two names. -/
theorem named_count {c : ℕ} {p : ℕ} [Fact p.Prime] (hc : CharBound p c) :
    ∃ E : ℝ, ∀ (s d r : ℕ), 2*d ≤ s → ∀ (m₁ m₂ : ℕ) (H₁ : Matrix (Fin m₁) (Fin s) ℤ)
      (H₂ : Matrix (Fin m₂) (Fin s) ℤ), (∀ i j, |H₁ i j| ≤ s) → (∀ i j, |H₂ i j| ≤ s) →
      ∀ (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ), Λ₁.rank = d → Λ₂.rank = d →
      LinearMap.range Λ₁.mulVecLin = LinearMap.ker (H₁.map (Int.cast : ℤ → ℚ)).mulVecLin →
      LinearMap.range Λ₂.mulVecLin = LinearMap.ker (H₂.map (Int.cast : ℤ → ℚ)).mulVecLin →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ IsUnit (entries ℚ U).det ∧
          (Λ₁ᵀ * (entries ℚ U)⁻¹ * Λ₂).rank ≤ r).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + E*((s:ℝ)^2/Real.logb 2 (s+2))) := by
  obtain ⟨E, s₀, hE, hs₀, hcost⟩ := tuple_cost hc
  have T0 : ∀ s : ℕ, 1 ≤ Real.logb 2 ((s:ℝ)+2) := fun s => by
    have : (0:ℝ) ≤ s := Nat.cast_nonneg s
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith
  set C := E + 10 + Real.logb 2 ((s₀:ℝ)+2) with hC
  refine ⟨C, fun s d r hd m₁ m₂ H₁ H₂ hH₁ hH₂ Λ₁ Λ₂ r₁ r₂ k₁ k₂ => ?_⟩
  have hτ := T0 s
  set τ := Real.logb 2 ((s:ℝ)+2) with hτd
  have τ0 : 0 < τ := by linarith
  have hds : 2*(d:ℝ) ≤ s := by exact_mod_cast hd
  have sn : (0:ℝ) ≤ s := Nat.cast_nonneg s
  rcases lt_or_ge s s₀ with hlt | hge
  · -- all tables
    have h1 : (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ IsUnit (entries ℚ U).det ∧
          (Λ₁ᵀ * (entries ℚ U)⁻¹ * Λ₂).rank ≤ r).card : ℝ) ≤ (2:ℝ)^((s:ℝ)^2) := by
      have h2 : (univ : Finset (Fin s → Fin s → Bool)).card = 2^(s*s) := by
        rw [card_univ]; simp [← pow_mul]
      have h3 : (2:ℝ)^((s:ℝ)^2) = ((2^(s*s) : ℕ) : ℝ) := by
        rw [show (s:ℝ)^2 = ((s*s : ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]; push_cast; rfl
      rw [h3, ← h2]; exact_mod_cast card_filter_le _ _
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have h4 : τ ≤ C := by
      have : τ ≤ Real.logb 2 ((s₀:ℝ)+2) := Real.logb_le_logb_of_le one_lt_two (by linarith)
        (by have : (s:ℝ) ≤ s₀ := by exact_mod_cast hlt.le
            linarith)
      linarith
    have h5 : (s:ℝ)^2 ≤ C*((s:ℝ)^2/τ) := by
      rw [← mul_div_assoc, le_div_iff₀ τ0]; nlinarith [sq_nonneg (s:ℝ)]
    have h6 : 0 ≤ (r:ℝ)*s/2 := by positivity
    nlinarith
  · have s1 : 1 ≤ s := hs₀.trans hge
    have s1R : (1:ℝ) ≤ s := by exact_mod_cast s1
    -- replace the bases by tame ones
    have rebase : ∀ {m : ℕ} (H : Matrix (Fin m) (Fin s) ℤ), (∀ i j, |H i j| ≤ s) →
        ∀ (Λ : Matrix (Fin s) (Fin d) ℚ), Λ.rank = d →
        LinearMap.range Λ.mulVecLin = LinearMap.ker (H.map (Int.cast : ℤ → ℚ)).mulVecLin →
        ∃ (Λ' G : Matrix (Fin s) (Fin d) ℚ) (_ : Λ'.rank = d) (_ : Tame (s+2) (2*s) Λ')
          (G : Matrix (Fin d) (Fin d) ℚ), Λ' = Λ * G := by
      intro m H hH Λ hr hk
      set h := H.map (Int.cast : ℤ → ℚ) with hh
      have dim : h.rank + d = s := by
        have := LinearMap.finrank_range_add_finrank_ker h.mulVecLin
        rw [← hk, Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, hr,
          Module.finrank_fin_fun] at this
        exact this
      have h0 : h * Λ = 0 := by
        ext i j
        have h1 : Λ.mulVec (Pi.single j 1) ∈ LinearMap.ker h.mulVecLin := by
          rw [← hk]; exact ⟨_, rfl⟩
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h1
        exact congrFun h1 i
      obtain ⟨Λ', a1, a2, a3⟩ := tame_basis (B := s+2) (by omega) h
        (fun i j => ⟨H i j, rfl, (hH i j).trans (by push_cast; omega)⟩) dim
      obtain ⟨G, hG⟩ := basis_change h dim Λ' Λ a2 h0 hr
      exact ⟨Λ', Λ', a1, a3, G, hG⟩
    obtain ⟨Λ₁', -, a₁, t₁, G₁, e₁⟩ := rebase H₁ hH₁ Λ₁ r₁ k₁
    obtain ⟨Λ₂', -, a₂, t₂, G₂, e₂⟩ := rebase H₂ hH₂ Λ₂ r₂ k₂
    have main := bordered_count (K := ℚ) Λ₁' Λ₂' a₁ a₂ hd r (E*((s:ℝ)^2/τ)) (by
      intro A T Δ₂ Δ₁ κ δ h2 h1 c2 c1 hT hκ hk U _ P p1 p2
      have hu : IntB (s+2) (entries ℚ U) := IntB.bool (by omega) fun i j => U i j = true
      refine (hcost s d hge hd (entries ℚ U) hu Λ₁' Λ₂' t₁ t₂ A T Δ₂ Δ₁ h2 h1 P p1 p2).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hdis : Disjoint T Δ₁ := Finset.disjoint_left.2 fun i hi hi' =>
        (Finset.mem_sdiff.1 (h1 hi')).2 hi
      have cc : Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) + κ = s + d := by
        have := Finset.card_add_card_compl (T ∪ Δ₁)
        rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at this
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
      have cc' : (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) = s - κ + d := by
        have : (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) + κ = s + d := by exact_mod_cast cc
        linarith
      have cT : (T.card : ℝ) = κ - δ := by
        have : (T.card : ℝ) + δ = κ := by exact_mod_cast hT
        linarith
      rw [cc', cT])
    refine le_trans ?_ (main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
    · refine Nat.cast_le.2 (card_le_card fun U hU => ?_)
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hU
      refine mem_filter.2 ⟨mem_univ _, h1, (bordered_rank _ h2 _ _).trans (Nat.add_le_add_left ?_ _)⟩
      have e : Λ₁'ᵀ * (entries ℚ U)⁻¹ * Λ₂' = G₁ᵀ * (Λ₁ᵀ * (entries ℚ U)⁻¹ * Λ₂) * G₂ := by
        rw [e₁, e₂, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [e]
      exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans h3
    · have h7 : (s:ℝ) ≤ 2*((s:ℝ)^2/τ) := by
        have h9 : τ ≤ 2*s := by
          rw [hτd, Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
          have h10 : s + 2 ≤ 2^(2*s) := by
            have : s < 2^s := Nat.lt_two_pow_self
            rw [pow_mul', sq]; nlinarith
          have h11 : (2:ℝ)^(2*(s:ℝ)) = ((2^(2*s) : ℕ) : ℝ) := by
            rw [show 2*(s:ℝ) = ((2*s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; push_cast; rfl
          rw [h11]; exact_mod_cast h10
        rw [← mul_div_assoc, le_div_iff₀ τ0]; nlinarith
      have h8 : 0 ≤ Real.logb 2 ((s₀:ℝ)+2) * ((s:ℝ)^2/τ) :=
        mul_nonneg (by linarith [T0 s₀]) (by positivity)
      rw [hC]; nlinarith

end FiniteMath.SymmCount
