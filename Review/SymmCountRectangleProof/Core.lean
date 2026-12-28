module

public import Review.SymmCountRectangleProof.Padic

@[expose] public section

/-! # The rectangle with explicit parameters -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {p : ℕ} [Fact p.Prime]

/-- The part of a side kept by a sampling step. -/
def keepEnd (δ : ℝ) (m : ℕ) : ℝ := (δ/16) * (δ/4)^⌈2*m/(δ/16)⌉₊ / 2

/-- The part of a side kept by one digit. -/
def keepDigit (δ b K : ℝ) (k r d : ℕ) : ℝ :=
  b * (δ/4)^⌈2*d/b⌉₊ / 2 * (b * (2:ℝ)^(-((k:ℝ)*r) / K))

theorem nonempty_of_le {Z : Type} {S S' : Finset Z} {t : ℝ} (ht : 0 < t) (hS : S.Nonempty)
    (h : t * S.card ≤ S'.card) : S'.Nonempty := card_pos.1 (by
  have : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have : (0:ℝ) < S'.card := lt_of_lt_of_le (by positivity) h
  exact_mod_cast this)

/-- Iterating the digit step. -/
theorem digits_down {c : ℕ} (hc : CharBound p c) (C : X → Y → ℚ_[p]) (r : ℕ)
    (hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → n ≤ r) {k : ℕ} (hk : k ≠ 0)
    (K : ℝ) (hK : 1 ≤ K) (E : Finset (X × Y)) (hE : ∀ q ∈ E, C q.1 q.2 = 0)
    (S : Finset X) (T : Finset Y) (hS : S.Nonempty) (hT : T.Nonempty) (e : ℤ)
    (he : ∀ x ∈ S, ∀ y ∈ T, ‖C x y‖ ≤ (p:ℝ)^e) (δ a b : ℝ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (b0 : 0 < b) (hb : b ≤ δ/64)
    (hq : 6/δ ≤ (p:ℝ)^k) (h : Dense E a S T) (d : ℕ)
    (hD : 4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (6/δ) + k * (2*K)^c) + 2 ≤ d)
    (j : ℕ) (ha : δ/2 + 4*b*j ≤ a) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      keepDigit δ b K k r d ^ j * S.card ≤ S'.card ∧ keepDigit δ b K k r d ^ j * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', ‖C x y‖ ≤ (p:ℝ)^(e-j)) ∧ Dense E (a-4*b*j) S' T' := by
  have t0 : 0 < keepDigit δ b K k r d := by unfold keepDigit; positivity
  induction j with
  | zero => exact ⟨S, subset_rfl, T, subset_rfl, by simp, by simp, by simpa using he, by simpa using h⟩
  | succ j ih =>
    push_cast at ha
    obtain ⟨S₁, hS₁, T₁, hT₁, h1, h2, h3, h4⟩ := ih (by linarith)
    have n1 := nonempty_of_le (by positivity) hS h1
    have n2 := nonempty_of_le (by positivity) hT h2
    obtain ⟨S₂, hS₂, T₂, hT₂, h5, h6, h7, h8⟩ := lower_step hc C r hr hk K hK E hE S₁ T₁ n1 n2
      (e-j) h3 δ (a-4*b*j) b δ0 δ1 (by linarith) b0 hb hq h4 d hD
    refine ⟨S₂, hS₂.trans hS₁, T₂, hT₂.trans hT₁, ?_, ?_, ?_, ?_⟩
    · refine le_trans ?_ h5
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left h1 t0.le
    · refine le_trans ?_ h6
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left h2 t0.le
    · have : e - ((j+1 : ℕ) : ℤ) = e - j - 1 := by push_cast; ring
      rw [this]; exact h7
    · have : a - 4*b*((j+1 : ℕ) : ℝ) = a - 4*b*j - 4*b := by push_cast; ring
      rw [this]; exact h8

/-- All three stages. -/
theorem rectangle_core {c : ℕ} (hc : CharBound p c) (C : X → Y → ℚ_[p]) (r : ℕ)
    (hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → n ≤ r) (M : ℝ)
    (hM₁ : ∀ n (I : Fin n → X) (J : Fin n → Y), ‖minor C I J‖ ≤ (p:ℝ)^M)
    (hM₂ : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → (p:ℝ)^(-M) ≤ ‖minor C I J‖)
    (E : Finset (X × Y)) (hE : ∀ q ∈ E, C q.1 q.2 = 0) (S : Finset X) (T : Finset Y)
    (hS : S.Nonempty) (hT : T.Nonempty) (δ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (h : Dense E δ S T)
    (L m : ℕ) (hL : 1 ≤ L) (hm : ∀ n : ℕ, (n:ℝ) * L ≤ M → n ≤ m)
    {k : ℕ} (hk : k ≠ 0) (hq : 6/δ ≤ (p:ℝ)^k) (K : ℝ) (hK : 1 ≤ K) (d : ℕ)
    (hD : 4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (6/δ) + k * (2*K)^c) + 2 ≤ d) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      keepEnd δ m ^ 2 * keepDigit δ (δ/(64*L)) K k r d ^ (2*L) * S.card ≤ S'.card ∧
      keepEnd δ m ^ 2 * keepDigit δ (δ/(64*L)) K k r d ^ (2*L) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', C x y = 0) ∧ Dense E (δ/2) S' T' := by
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  set b := δ/(64*L) with hbdef
  have b0 : 0 < b := by positivity
  have hb : b ≤ δ/64 := by rw [hbdef]; gcongr; linarith
  have hbL : 4*b*((2*L : ℕ):ℝ) = δ/8 := by rw [hbdef]; push_cast; field_simp; norm_num
  set t := keepDigit δ b K k r d with ht
  have t0 : 0 < t := by rw [ht]; unfold keepDigit; positivity
  set v := keepEnd δ m with hv
  have v0 : 0 < v := by rw [hv]; unfold keepEnd; positivity
  -- comparison of the fractions kept
  have cmp : ∀ a, δ/2 ≤ a → v ≤ (δ/16) * (a - δ/16)^⌈2*m/(δ/16)⌉₊ / 2 := by
    intro a ha
    have : (δ/4)^⌈2*m/(δ/16)⌉₊ ≤ (a - δ/16)^⌈2*m/(δ/16)⌉₊ :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [hv]; unfold keepEnd; gcongr
  have cmp2 : ∀ a, 3*δ/4 ≤ a → v ≤ a - 2*(δ/16) := by
    intro a ha
    have : (δ/4)^⌈2*m/(δ/16)⌉₊ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [hv]; unfold keepEnd; nlinarith
  obtain ⟨S₁, hS₁, T₁, hT₁, a1, a2, a3, a4⟩ := denominator_step C r hr M hM₁ L m hm E hE S T hS hT
    δ (δ/16) (by positivity) (by linarith) δ1 h
  replace a1 := (mul_le_mul_of_nonneg_right (cmp δ (by linarith)) (Nat.cast_nonneg _)).trans a1
  replace a2 := (mul_le_mul_of_nonneg_right (cmp2 δ (by linarith)) (Nat.cast_nonneg _)).trans a2
  obtain ⟨S₂, hS₂, T₂, hT₂, b1, b2, b3, b4⟩ := digits_down hc C r hr hk K hK E hE S₁ T₁
    (nonempty_of_le v0 hS a1) (nonempty_of_le v0 hT a2) L a3 δ _ b δ0 δ1 b0 hb hq a4 d hD (2*L)
    (by rw [hbL]; linarith)
  rw [hbL] at b4
  have n1 := nonempty_of_le (by positivity) (nonempty_of_le v0 hS a1) b1
  have n2 := nonempty_of_le (by positivity) (nonempty_of_le v0 hT a2) b2
  obtain ⟨S₃, hS₃, T₃, hT₃, c1, c2, c3, c4⟩ := final_step C r hr M hM₂ L m hm E hE S₂ T₂ n1 n2
    _ (δ/16) (by positivity) (by linarith) b4 (fun x hx y hy => by
      have := b3 x hx y hy
      have e : (L:ℤ) - ((2*L : ℕ):ℤ) = -(L:ℤ) := by push_cast; ring
      rwa [e] at this)
  replace c1 := (mul_le_mul_of_nonneg_right (cmp _ (by linarith)) (Nat.cast_nonneg _)).trans c1
  replace c2 := (mul_le_mul_of_nonneg_right (cmp2 _ (by linarith)) (Nat.cast_nonneg _)).trans c2
  have join : ∀ {x₀ x₁ x₂ x₃ : ℝ}, v * x₀ ≤ x₁ → t^(2*L) * x₁ ≤ x₂ → v * x₂ ≤ x₃ →
      v^2 * t^(2*L) * x₀ ≤ x₃ := by
    intro x₀ x₁ x₂ x₃ h1 h2 h3
    have t1 : 0 < t^(2*L) := by positivity
    calc v^2 * t^(2*L) * x₀ = v * (t^(2*L) * (v * x₀)) := by ring
      _ ≤ v * (t^(2*L) * x₁) := by gcongr
      _ ≤ v * x₂ := by gcongr
      _ ≤ x₃ := h3
  exact ⟨S₃, (hS₃.trans hS₂).trans hS₁, T₃, (hT₃.trans hT₂).trans hT₁, join a1 b1 c1, join a2 b2 c2,
    c3, c4.mono (by linarith)⟩

end FiniteMath.SymmCount
