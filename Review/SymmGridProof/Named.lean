module

public import Review.SymmGridProof.Tuples
public import Review.SymmWeightProof.Named

@[expose] public section

/-! # The weighted count of pivots with named borders, over a finite pool -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when loss loss_nonneg Regime dens lights costC rectangle_mono pow_two
  costC_nonneg exists_regime)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {s d q n₀ c₀ : ℕ}
  {β B κ : ℝ}

/-- What is used of large `s`, for one pool. -/
structure Reg (b : Module.Basis (Fin l) ℚ K) (Γ : Pool K) (β B : ℝ) (n₀ c₀ q s : ℕ) : Prop where
  base : Regime β (B+2*q) s
  B1 : 0 ≤ B
  log : loss β B (dens β s/2) s ≤ (2:ℝ)^((5+B)*(s/scaleT s))
  rect : RectK b β (tableA n₀ c₀ l) B Γ.size s
  q1 : 1 ≤ q
  size : Γ.size ≤ 2^q
  c1 : 1 ≤ c₀
  n1 : l ≤ n₀
  int : Γ.Int b c₀

theorem Regime.mono_B {β B B' : ℝ} {s : ℕ} (h : Regime β B s) (hB : B ≤ B') : Regime β B' s :=
  ⟨h.β0, h.β1, h.B0.trans hB, h.hs, by
    intro X Y _ _ _ _ C h1 h2 E h3 δ h4 h5
    obtain ⟨X', Y', a1, a2, a3, a4, a5, a6⟩ := h.rect X Y C h1 h2 E h3 δ h4 h5
    have : B * (s:ℝ)^(1-β) ≤ B' * (s:ℝ)^(1-β) := by gcongr
    exact ⟨X', Y', a1, a2, a3, a4, a5.trans this, a6.trans this⟩, h.large, h.sq⟩

theorem exists_reg {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) (b : Module.Basis (Fin l) ℚ K) (Γ : Pool K)
    (n₀ : ℕ) (hn : l ≤ n₀) (c₀ : ℕ) (c1 : 1 ≤ c₀) (hΓ : Γ.Int b c₀) :
    ∃ (β B : ℝ) (q s₀ : ℕ), 0 < β ∧ 0 ≤ B ∧ 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → Reg b Γ β B n₀ c₀ q s := by
  obtain ⟨β₁, β10, hrect⟩ := rectangle_of_charBound hc
  set β := min β₁ 1 / 2 with hβ
  have m0 : 0 < min β₁ 1 := lt_min β10 one_pos
  have β0 : 0 < β := by positivity
  have βlt : β < β₁ := by have := min_le_left β₁ 1; linarith
  have β1 : β ≤ 1 := by have := min_le_right β₁ 1; linarith
  have l0 : 0 < l := by
    have := b.index_nonempty; exact Fin.pos_iff_nonempty.2 this
  have A1 : 1 ≤ tableA n₀ c₀ l := by
    unfold tableA
    exact_mod_cast (by omega : 1 ≤ (62*n₀+3*l)*(62*n₀+3*l+6*c₀+2) + 3*l)
  obtain ⟨B₁, s₁, hR₁⟩ := hrect 869 (by norm_num)
  obtain ⟨B₂, s₂, hR₂⟩ := hrect _ A1
  obtain ⟨s₃, h31, hs₃⟩ := eventually_scale β 4096 β0
  obtain ⟨s₄, h41, hs₄⟩ := eventually_scale (β₁-β) (Γ.size * 2^l) (by linarith)
  set B := max (max B₁ 0) (l * max B₂ 0) with hB
  have hB0 : 0 ≤ B := (le_max_right B₁ 0).trans (le_max_left _ _)
  have up : ∀ {A B B' : ℝ} {s : ℕ}, B ≤ B' → RectangleAt β₁ A B s → RectangleAt β₁ A B' s := by
    intro A B B' s hB h X Y _ _ _ _ C h1 h2 E h3 δ h4 h5
    obtain ⟨X', Y', a1, a2, a3, a4, a5, a6⟩ := h X Y C h1 h2 E h3 δ h4 h5
    have : B * (s:ℝ)^(1-β₁) ≤ B' * (s:ℝ)^(1-β₁) := by gcongr
    exact ⟨X', Y', a1, a2, a3, a4, a5.trans this, a6.trans this⟩
  refine ⟨β, B, Γ.size, max (max s₁ s₂) (max s₃ s₄), β0, hB0, le_max_of_le_right (le_max_of_le_left h31), fun s hs => ?_⟩
  have e1 := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have e2 := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have e3 := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have e4 := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hs1 : 1 ≤ s := h31.trans e3
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs1
  obtain ⟨a1, a2⟩ := hs₃ s e3
  obtain ⟨a3, -⟩ := hs₄ s e4
  have base : Regime β B s := ⟨β0, β1, hB0, hs1, rectangle_mono hs1 βlt.le hB0
    (up ((le_max_left _ _).trans (le_max_left _ _)) (hR₁ s e1)), a1, a2⟩
  refine ⟨Regime.mono_B base (by have : (0:ℝ) ≤ Γ.size := Nat.cast_nonneg _; linarith), hB0, base.log_loss, ?_, Γ.size_pos, Nat.lt_two_pow_self.le, c1, hn, hΓ⟩
  have z0 : (0:ℝ) < Γ.size := by exact_mod_cast Γ.size_pos
  have rk := rectK (b := b) (β' := β) (Q := Γ.size) hs1 (le_max_right B₂ 0) z0 βlt.le (up (le_max_left _ _) (hR₂ s e2)) (by
    have s0 : (0:ℝ) < s := by linarith
    calc Γ.size * 2^l * (s:ℝ)^(-β₁) ≤ (s:ℝ)^(β₁-β) * (s:ℝ)^(-β₁) := by gcongr
      _ = _ := by rw [← Real.rpow_add s0]; congr 1; ring)
  intro X Y _ _ _ _ C h1 E h3 δ h4 h5
  obtain ⟨X', Y', a1, a2, a3, a5, a6⟩ := rk X Y C h1 E h3 δ h4 h5
  have : (2:ℝ)^(l * max B₂ 0 * (s:ℝ)^(1-β)) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    gcongr; exact le_max_right _ _
  exact ⟨X', Y', a1, a2, a3, a5.trans (by gcongr), a6.trans (by gcongr)⟩

namespace Reg
variable (r : Reg b Γ β B n₀ c₀ q s)
include r

theorem log_lossK : lossK q β B (dens β s/2) s ≤ (2:ℝ)^((5+(B+2*q))*(s/scaleT s)) := by
  have Q1 := r.base.one_le_quot
  have q0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : (q:ℝ)^2 ≤ (2:ℝ)^(2*q*((s:ℝ)/scaleT s)) := by
    have h2 : (q:ℝ) ≤ (2:ℝ)^(q:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
    calc (q:ℝ)^2 ≤ ((2:ℝ)^(q:ℝ))^2 := by gcongr
      _ = (2:ℝ)^(2*(q:ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (le_mul_of_one_le_right (by positivity) Q1)
  have h3 := loss_nonneg (β := β) (B := B) (s := s) (half_pos r.base.dens_pos)
  calc lossK q β B (dens β s/2) s ≤ (2:ℝ)^(2*q*((s:ℝ)/scaleT s)) * (2:ℝ)^((5+B)*(s/scaleT s)) :=
        mul_le_mul h1 r.log h3 (by positivity)
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring

/-- One heavy choice costs `b/2` positions, up to `O(s/T_s)` bits. -/
theorem heavy_cost {κ : ℝ} (m : ℕ) :
    Real.sqrt (2*s/dens β s * (lossK q β B (dens β s/2) s ^ 2 * ((2:ℝ)^κ)^m)) ≤
      (2:ℝ)^(κ*m/2 + (6+(B+2*q))*(s/scaleT s)) := by
  have h := r.base
  have s1 := h.sR
  have s0 : (0:ℝ) < s := by linarith
  have x0 : 0 < (s:ℝ)^β := by linarith [h.large]
  have p1 : (s:ℝ)+2 = (2:ℝ)^(scaleT s) := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
  have e1 : 2*(s:ℝ)/dens β s ≤ (2:ℝ)^(2*(s/scaleT s)) := by
    have : 2*(s:ℝ)/dens β s = (1/32)*(s*(s:ℝ)^β) := by unfold FiniteMath.SymmWeight.dens; field_simp; ring
    rw [this]
    calc (1/32)*(s*(s:ℝ)^β) ≤ (1/32)*(s*s) := by gcongr; exact h.xs
      _ ≤ ((s:ℝ)+2)^2 := by nlinarith
      _ = (2:ℝ)^(2*scaleT s) := by
          rw [p1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by have := h.scale_le_quot; linarith)
  have l0 := lossK_nonneg (q := q) (β := β) (B := B) (s := s) (half_pos r.base.dens_pos)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ (2:ℝ)^(2*(s/scaleT s)) * (((2:ℝ)^((5+(B+2*q))*(s/scaleT s)))^2 * ((2:ℝ)^κ)^m) := by
        have := h.dens_pos
        gcongr; exact r.log_lossK
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring

end Reg

/-- Weighted lists cost half of `|T| b` positions. -/
theorem tuple_bits (r : Reg b Γ β B n₀ c₀ q s) (κ0 : 0 ≤ κ) (hd : 2*d ≤ s)
    (U : Matrix (Fin s) (Fin s) K) (hU : IntK b (c₀*(s+2)) U)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (t₁ : TameK b (c₀*(s+2)) (n₀*s) Λ₁) (t₂ : TameK b (c₀*(s+2)) (n₀*s) Λ₂)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (hΔ₂ : Δ₂ ⊆ A \ T) (hΔ₁ : Δ₁ ⊆ Aᶜ \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (p1 : core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (p2 : P * core U Λ₁ Λ₂ T Δ₂ Δ₁ = 1)
    (u : Fin s → ↥(kept A T Δ₂ Δ₁) → Γ.Sym → ℝ) (hu : ∀ c, c ∈ T → IsGrid ((2:ℝ)^κ) (u c)) :
    (∑ x ∈ (univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Γ.Sym)).filter (fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 → Fits Γ U Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')),
        ∏ c : ↥T, wgt (u c.1) (x c)) ≤
      (2:ℝ)^(κ*(T.card * (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d):ℝ)/2) + costC β (B+2*q) κ * ((s:ℝ)^2/scaleT s)) := by
  have h := r.base
  have a1 : (1:ℝ) ≤ (2:ℝ)^κ := Real.one_le_rpow one_le_two κ0
  -- the weights of other labels do not matter
  let u' : Fin s → ↥(kept A T Δ₂ Δ₁) → Γ.Sym → ℝ := fun c => if c ∈ T then u c else fun _ => dot Γ.zero
  have hu' : ∀ c, IsGrid ((2:ℝ)^κ) (u' c) := by
    intro c
    by_cases hc : c ∈ T
    · simp only [u', hc, if_true]; exact hu c hc
    · simp only [u', hc, if_false]
      exact dot_grid a1 _
  have eu : ∀ c : ↥T, u' c.1 = u c.1 := fun c => ite_eq_left c.2
  have gs : (kept A T Δ₂ Δ₁).card ≤ s := by
    have := card_le_univ (kept A T Δ₂ Δ₁); rwa [Fintype.card_fin] at this
  have Ts : T.card ≤ s := by have := card_le_univ T; rwa [Fintype.card_fin] at this
  have key := tuple_mass (η := dens β s) h.hs hd r.q1 r.size r.rect r.n1 r.c1 r.int a1 r.B1 h.dens_pos h.dens_le h.rpow_neg.le
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left s r.q1)).trans h.tiny) U hU
    Λ₁ Λ₂ t₁ t₂ A T Δ₂ Δ₁ hΔ₂ hΔ₁ P p1 p2 u' hu' (lights β κ s) (h.lights_small κ0 gs)
  simp only [eu] at key
  refine key.trans ?_
  set m := Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d)
  set g := (kept A T Δ₂ Δ₁).card
  set L := lights β κ s
  set Q := (s:ℝ)/scaleT s with hq
  have hc := r.heavy_cost (κ := κ) m
  calc _ ≤ (2:ℝ)^T.card * ((2:ℝ)^(κ*m/2 + (6+(B+2*q))*Q))^T.card * (((2:ℝ)^κ)^g)^L := by gcongr
    _ = (2:ℝ)^((T.card:ℝ) + (κ*m/2 + (6+(B+2*q))*Q)*T.card + κ*g*L) := by
        rw [pow_two, pow_two, pow_two, ← Real.rpow_natCast 2 T.card, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos]
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have Q1 := h.one_le_quot
        have ll := h.lights_le κ0
        have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
        have T1 : (T.card:ℝ) ≤ s := by exact_mod_cast Ts
        have g1 : (g:ℝ) ≤ s := by exact_mod_cast gs
        have B0 := r.B1
        have q0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
        have b0 := h.β0
        have e : (s:ℝ)^2/scaleT s = s*Q := by rw [hq]; ring
        have e1 : (T.card:ℝ) ≤ s*Q := T1.trans (le_mul_of_one_le_right s0 Q1)
        have e2 : (6+(B+2*q))*Q*T.card ≤ (6+(B+2*q))*(s*Q) := by
          calc (6+(B+2*q))*Q*T.card ≤ (6+(B+2*q))*Q*s := by gcongr
            _ = _ := by ring
        have e3 : κ*g*L ≤ κ*(4*(κ+1)/β+1)*(s*Q) := by
          calc κ*g*L ≤ κ*s*((4*(κ+1)/β+1)*Q) := by gcongr
            _ = _ := by ring
        rw [e]; unfold costC
        linarith

theorem rank_sum_le {a b : Type} [Fintype a] [Fintype b] (M N : Matrix a b K) :
    (M + N).rank ≤ M.rank + N.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  have : LinearMap.range (M+N).mulVecLin ≤ LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono this).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- An invertible pivot whose cross pairing has rank `r` gives a bordered matrix of rank at most `s+r`. -/
theorem bordered_rank {s d : ℕ} (U : Matrix (Fin s) (Fin s) K) (hU : IsUnit U.det)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) :
    (bordered U Λ₁ Λ₂).rank ≤ s + (Λ₁ᵀ * U⁻¹ * Λ₂).rank := by
  let E₂ : Matrix (Fin s ⊕ Fin d) (Fin d) K := fromRows 0 1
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

/-- The total weight of the pivots with prescribed names, against `s²/2 - ds/4 + rs/2` positions. -/
def NamedMass (b : Module.Basis (Fin l) ℚ K) (Γ : Pool K) (n₀ c₀ s : ℕ) (κ : ℝ) (σ : Fin s → Fin s → Γ.Sym → ℝ)
    (Q : ℝ) : Prop :=
  ∀ (d r : ℕ), 2*d ≤ s → ∀ (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K), Λ₁.rank = d → Λ₂.rank = d →
      TameK b (c₀*(s+2)) (n₀*s) Λ₁ → TameK b (c₀*(s+2)) (n₀*s) Λ₂ →
      (∑ U ∈ (univ : Finset (Fin s → Fin s → Γ.Sym)).filter (fun U =>
        (∀ i j, U i j = Γ.opp (U j i)) ∧ IsUnit (entries Γ U).det ∧
          (Λ₁ᵀ * (entries Γ U)⁻¹ * Λ₂).rank ≤ r), bwt σ U) ≤
        (2:ℝ)^(κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + Q)

/-- The constant of the named pivots, per `s²/T_s`. -/
def namedC (Γ : Pool K) (β B κ : ℝ) (q : ℕ) : ℝ := costC β (B+2*q) κ + κ + Γ.bits + 4

theorem named_mass (r₀ : Reg b Γ β B n₀ c₀ q s) (κ0 : 0 ≤ κ) {σ : Fin s → Fin s → Γ.Sym → ℝ}
    (hσ : IsSym Γ ((2:ℝ)^κ) σ) :
    NamedMass b Γ n₀ c₀ s κ σ (namedC Γ β B κ q * ((s:ℝ)^2/scaleT s)) := by
  intro d r hd Λ₁' Λ₂' a₁ a₂ t₁ t₂
  have h := r₀.base
  have s1 := h.hs
  have main := bordered_mass s1 κ0 hσ Λ₁' Λ₂' a₁ a₂ hd r (costC β (B+2*q) κ * ((s:ℝ)^2/scaleT s)) (by
    intro A T Δ₂ Δ₁ k δ h2 h1 c2 c1 hT hκ hk U _ P p1 p2
    have hu : IntK b (c₀*(s+2)) (entries Γ U) := fun i j => (r₀.int.1 (U i j)).mono (Nat.le_mul_of_pos_right _ (by omega))
    refine (tuple_bits r₀ κ0 hd (entries Γ U) hu Λ₁' Λ₂' t₁ t₂ A T Δ₂ Δ₁ h2 h1 P p1 p2
      (fun c => rowGrid σ (kept A T Δ₂ Δ₁) c) (fun c hc => hσ.row fun hc' => ?_)).trans ?_
    · rw [kept, mem_union] at hc'
      rcases hc' with hi | hi <;> exact (mem_sdiff.1 hi).2 (mem_union_left _ hc)
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hdis : Disjoint T Δ₁ := Finset.disjoint_left.2 fun i hi hi' =>
      (Finset.mem_sdiff.1 (h1 hi')).2 hi
    have cc : Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) + k = s + d := by
      have := Finset.card_add_card_compl (T ∪ Δ₁)
      rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at this
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
    have cc' : (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) = s - k + d := by
      have : (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) + k = s + d := by exact_mod_cast cc
      linarith
    have cT : (T.card : ℝ) = k - δ := by
      have : (T.card : ℝ) + δ = k := by exact_mod_cast hT
      linarith
    rw [cc', cT])
  refine le_trans ?_ (main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  · refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hσ.bwt_nonneg U
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hU
    refine mem_filter.2 ⟨mem_univ _, h1, (bordered_rank _ h2 _ _).trans (Nat.add_le_add_left h3 _)⟩
  · have bb := Γ.bits_nonneg
    have q1 := h.one_le_quot
    have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have e : (s:ℝ)^2/scaleT s = s*((s:ℝ)/scaleT s) := by ring
    have : (κ+Γ.bits+4)*(s:ℝ) ≤ (κ+Γ.bits+4)*((s:ℝ)^2/scaleT s) := by
      rw [e]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right s0 q1) (by positivity)
    unfold namedC
    linarith

end FiniteMath.SymmGrid
