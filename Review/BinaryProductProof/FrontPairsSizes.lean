module

public import Review.BinaryProductProof.FrontConfig
public import Review.BinaryProductProof.FrontPairs

@[expose] public section

/-! # The sizes of pairs of sets

The bounds for configurations, in terms of two sets of vectors with products zero or one. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {A B : Set (Fin m → ℝ)}

/-- The text is that of the statement files. -/
def Binary (A B : Set (Fin m → ℝ)) : Prop :=
  A.Finite ∧ B.Finite ∧ 0 ∈ A ∧ 0 ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

theorem Binary.swap (p : Binary A B) : Binary B A :=
  ⟨p.2.1, p.1, p.2.2.2.1, p.2.2.1, fun y hy x hx => by
    rw [dotProduct_comm]; exact p.2.2.2.2 x hx y hy⟩

theorem ncard_card [Fintype A] : A.ncard = Fintype.card A := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem below_of_flag (pair : Binary A B) (spanA : Submodule.span ℝ A = ⊤)
    (spanB : Submodule.span ℝ B = ⊤)
    (h : ∀ _ : Fintype A, ∃ φ : Fin m → A → ℝ, Flag (ofPair A B) φ) :
    Below m (A.ncard, B.ncard) := by
  obtain ⟨fA, fB, zA, zB, bin⟩ := pair
  have : Fintype A := fA.fintype
  obtain ⟨φ, f⟩ := h this
  obtain ⟨b, hb, below⟩ := (pair_config zA zB bin spanB).below f
  rw [pair_ncard zA fB bin spanA] at hb
  rwa [ncard_card, show B.ncard = b by omega]

/-- Proposition 12. -/
theorem pair_below (pair : Binary A B) {x y : Fin m → Fin m → ℝ} (hx : ∀ i, x i ∈ A)
    (hy : ∀ j, y j ∈ B) (low : ∀ i j, j < i → x i ⬝ᵥ y j = 0) (diag : ∀ i, x i ⬝ᵥ y i = 1) :
    Below m (A.ncard, B.ncard) := by
  obtain ⟨f, spanA, spanB⟩ := pair_flag pair.2.2.1 hx hy low diag
  exact below_of_flag pair spanA spanB fun _ => ⟨_, f⟩

theorem large_first (pair : Binary A B) (spanA : Submodule.span ℝ A = ⊤)
    (spanB : Submodule.span ℝ B = ⊤) (test : 2^m < 2*A.ncard) : Below m (A.ncard, B.ncard) :=
  below_of_flag pair spanA spanB fun _ =>
    (pair_config pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2 spanB).large (by rwa [ncard_card] at test)

/-- Proposition 14. -/
theorem pair_large (pair : Binary A B) (spanA : Submodule.span ℝ A = ⊤)
    (spanB : Submodule.span ℝ B = ⊤) (test : 2^m < 2*A.ncard ∨ 2^m < 2*B.ncard) :
    Below m (A.ncard, B.ncard) := by
  rcases test with test | test
  · exact large_first pair spanA spanB test
  · exact below_swap (large_first pair.swap spanB spanA test)

/-- Up to dimension four both sets need only span, l. 760. -/
theorem pair_small (pair : Binary A B) (spanA : Submodule.span ℝ A = ⊤)
    (spanB : Submodule.span ℝ B = ⊤) (le : m ≤ 4) : Below m (A.ncard, B.ncard) := by
  by_cases test : 2^m < 2*A.ncard ∨ 2^m < 2*B.ncard
  · exact pair_large pair spanA spanB test
  · have pos : 1 ≤ m := by
      by_contra c
      have := (ncard_pos pair.1).2 ⟨0, pair.2.2.1⟩
      have one : 2^m = 1 := by rw [show m = 0 by omega, pow_zero]
      omega
    have two : 2^m = 2*2^(m-1) := by rw [← pow_succ', Nat.sub_add_cancel pos]
    exact (below_half pos le).mono (Prod.mk_le_mk.2 ⟨by omega, by omega⟩)

/-- The inequality of l. 754 for spanning sets. -/
theorem pair_spanning (pair : Binary A B) (spanA : Submodule.span ℝ A = ⊤)
    (spanB : Submodule.span ℝ B = ⊤) :
    (A.ncard : ℝ) ≤ (2 : ℝ)^((m : ℤ)-1) + (2 : ℝ)^(2*(m : ℤ)-(B.ncard : ℤ)) := by
  have pos : (0 : ℝ) < (2 : ℝ)^(2*(m : ℤ)-(B.ncard : ℤ)) := by positivity
  have half : (2 : ℝ)^((m : ℤ)-1) = 2^m/2 := by rw [zpow_sub_one₀ two_ne_zero, zpow_natCast]; ring
  rw [half]
  by_cases test : 2^m < 2*A.ncard
  · obtain ⟨⟨a, b⟩, hq, le⟩ := large_first pair spanA spanB test
    have ha : A.ncard ≤ a := le.1
    have hb : B.ncard ≤ b := le.2
    have bound : (2*a*2^b : ℝ) ≤ 2^m*2^b + 2*2^(2*m) := by exact_mod_cast (front_reach hq).bound
    have pb : (0 : ℝ) < 2^b := by positivity
    have mono : (2 : ℝ)^(2*(m : ℤ)-(b : ℤ)) ≤ (2 : ℝ)^(2*(m : ℤ)-(B.ncard : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have value : (2 : ℝ)^(2*(m : ℤ)-(b : ℤ)) * 2^b = 2^(2*m) := by
      rw [← zpow_natCast (2 : ℝ) b, ← zpow_add₀ two_ne_zero, ← zpow_natCast]
      congr 1; push_cast; ring
    have ha' : (A.ncard : ℝ) ≤ a := by exact_mod_cast ha
    have : (a : ℝ) ≤ 2^m/2 + (2 : ℝ)^(2*(m : ℤ)-(b : ℤ)) := by
      rw [← mul_le_mul_iff_left₀ pb, add_mul, value]; linarith
    linarith
  · have : (2*A.ncard : ℝ) ≤ 2^m := by exact_mod_cast not_lt.1 test
    linarith

end SignProjection.Front
