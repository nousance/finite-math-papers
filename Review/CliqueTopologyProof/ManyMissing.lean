module

public import Review.CliqueTopologyProof.HandAll
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

/-! # Many clique counts that no topology has -/

noncomputable section
namespace CliqueTopology

open Finset Filter
open scoped Classical Topology

theorem missing_1066 {n : ℕ} (hn : 1066 ≤ n) :
    2^(n-3) + 2^167 + 2^140 + 2^113 + 2^86 + 1 ∈ CliqueCounts.spectrum n ∧
    2^(n-3) + 2^167 + 2^140 + 2^113 + 2^86 + 1 ∉ T n := by
  have h := hand_graph (m := n-3) (a₁ := 167) (a₂ := 140) (a₃ := 113) (a₄ := 86) (by omega) (by omega)
    (by omega) (by omega)
  have h' := hand_not (m := n-3) (a₁ := 167) (a₂ := 140) (a₃ := 113) (a₄ := 86) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show n-3+3 = n by omega] at h h'
  exact ⟨h, h'⟩

/-- The set of the places of the digits one determines the number. -/
lemma six_inj {m a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ} (_ : a₁ < m) (h₂ : a₂ < a₁) (h₃ : a₃ < a₂) (h₄ : a₄ < a₃)
    (h₅ : 0 < a₄) (_ : b₁ < m) (k₂ : b₂ < b₁) (k₃ : b₃ < b₂) (k₄ : b₄ < b₃) (k₅ : 0 < b₄)
    (h : 2^m + 2^a₁ + 2^a₂ + 2^a₃ + 2^a₄ + 1 = 2^m + 2^b₁ + 2^b₂ + 2^b₃ + 2^b₄ + 1) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have up {x y : ℕ} (h : x < y) : 2*2^x ≤ 2^y := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) h
  have top {x y r s : ℕ} (hr : r < 2^x) (hs : s < 2^y) (h : 2^x + r = 2^y + s) : x = y := by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · have := up h1; omega
    · exact h1
    · have := up h1; omega
  have p₄ := up h₅
  have p₃ := up h₄
  have p₂ := up h₃
  have p₁ := up h₂
  have q₄ := up k₅
  have q₃ := up k₄
  have q₂ := up k₃
  have q₁ := up k₂
  have e₁ : a₁ = b₁ := top (r := 2^a₂+2^a₃+2^a₄) (s := 2^b₂+2^b₃+2^b₄) (by omega) (by omega) (by omega)
  subst e₁
  have e₂ : a₂ = b₂ := top (r := 2^a₃+2^a₄) (s := 2^b₃+2^b₄) (by omega) (by omega) (by omega)
  subst e₂
  have e₃ : a₃ = b₃ := top (r := 2^a₄) (s := 2^b₄) (by omega) (by omega) (by omega)
  subst e₃
  exact ⟨rfl, rfl, rfl, Nat.pow_right_injective le_rfl (by simpa using h)⟩

/-- The number for four places below `K` in increasing order and a digit `β`. -/
def sixDigits (m β x₀ x₁ x₂ x₃ : ℕ) : ℕ :=
  2^m + 2^(2*x₃+β+162) + 2^(x₃+x₂+136) + 2^(x₃+x₁+110) + 2^(x₃+x₀+84) + 1

/-- The number for a set of four places. -/
def ofSet (m : ℕ) (A : Finset ℕ × ℕ) : ℕ :=
  if h : #A.1 = 4 then
    let x := A.1.orderEmbOfFin h
    sixDigits m A.2 (x 0) (x 1) (x 2) (x 3)
  else 0

/-- There are at least `2·C(K,4)` such numbers. -/
theorem choose_le {m K : ℕ} (hm : 1792 ≤ m) (hK : 4*K + 323 ≤ m) :
    2 * K.choose 4 ≤ ((CliqueCounts.spectrum (m+3) : Set ℕ) \ T (m+3)).ncard := by
  have hx (A : Finset ℕ) (hA : A ∈ (range K).powersetCard 4) : ∃ h : #A = 4,
      (A.orderEmbOfFin h 0 < A.orderEmbOfFin h 1) ∧ (A.orderEmbOfFin h 1 < A.orderEmbOfFin h 2) ∧
      (A.orderEmbOfFin h 2 < A.orderEmbOfFin h 3) ∧ A.orderEmbOfFin h 3 < K := by
    obtain ⟨hs, h⟩ := mem_powersetCard.mp hA
    exact ⟨h, (A.orderEmbOfFin h).strictMono (by decide), (A.orderEmbOfFin h).strictMono (by decide),
      (A.orderEmbOfFin h).strictMono (by decide), mem_range.mp (hs (orderEmbOfFin_mem A h 3))⟩
  have count : #((range K).powersetCard 4 ×ˢ range 2) = 2 * K.choose 4 := by
    rw [card_product, card_powersetCard, card_range, card_range, mul_comm]
  have inj : Set.InjOn (ofSet m) ((range K).powersetCard 4 ×ˢ range 2 : Finset _) := by
    rintro ⟨A, β⟩ hA ⟨B, γ⟩ hB he
    obtain ⟨hA, hβ⟩ := mem_product.mp (mem_coe.mp hA)
    obtain ⟨hB, hγ⟩ := mem_product.mp (mem_coe.mp hB)
    rw [mem_range] at hβ hγ
    dsimp only at hA hB hβ hγ
    obtain ⟨h, h1, h2, h3, h4⟩ := hx A hA
    obtain ⟨h', h1', h2', h3', h4'⟩ := hx B hB
    simp only [ofSet, dite_eq_left h, dite_eq_left h', sixDigits] at he
    obtain ⟨e1, e2, e3, e4⟩ := six_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) he
    have hb : β = γ := by omega
    have e : ∀ i, A.orderEmbOfFin h i = B.orderEmbOfFin h' i := by
      intro i
      fin_cases i
      · change A.orderEmbOfFin h 0 = B.orderEmbOfFin h' 0; omega
      · change A.orderEmbOfFin h 1 = B.orderEmbOfFin h' 1; omega
      · change A.orderEmbOfFin h 2 = B.orderEmbOfFin h' 2; omega
      · change A.orderEmbOfFin h 3 = B.orderEmbOfFin h' 3; omega
    have hAB : A = B := by
      apply coe_injective
      rw [← range_orderEmbOfFin A h, ← range_orderEmbOfFin B h']
      exact congrArg Set.range (funext e)
    rw [hAB, hb]
  rw [← count, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (ofSet m) ?_ inj ((finite_toSet _).subset Set.sdiff_subset)
  rintro ⟨A, β⟩ hA
  obtain ⟨hA, hβ⟩ := mem_product.mp (mem_coe.mp hA)
  rw [mem_range] at hβ
  dsimp only at hA hβ
  obtain ⟨h, h1, h2, h3, h4⟩ := hx A hA
  simp only [ofSet, dite_eq_left h, sixDigits]
  exact ⟨mem_coe.mpr (hand_graph (by omega) (by omega) (by omega) (by omega)),
    hand_not (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

theorem many : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1/3072 - ε) * (n:ℝ)^4 ≤ ((CliqueCounts.spectrum n : Set ℕ) \ T n).ncard := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1795, eventually_ge_atTop ⌈1/ε⌉₊] with n hn hn'
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  have h1 := choose_le (m := m) (K := (m-323)/4) (by omega) (by omega)
  have h2 := Nat.pow_sub_le_descFactorial ((m-323)/4) 4
  rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 4 = 24 by rfl] at h2
  have h3 : ((m+3 : ℕ) : ℝ) - 341 ≤ 4 * (((m-323)/4+1-4 : ℕ) : ℝ) := by
    have : m+3 ≤ 4*((m-323)/4+1-4) + 341 := by omega
    have : ((m+3 : ℕ) : ℝ) ≤ ((4*((m-323)/4+1-4) + 341 : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast at this ⊢
    linarith
  have h1' : (2 * ((m-323)/4).choose 4 : ℝ) ≤ ((CliqueCounts.spectrum (m+3) : Set ℕ) \ T (m+3)).ncard := by
    exact_mod_cast h1
  have h2' : ((((m-323)/4+1-4 : ℕ) : ℝ))^4 ≤ 24 * ((m-323)/4).choose 4 := by exact_mod_cast h2
  refine le_trans ?_ h1'
  have hx : (1795:ℝ) ≤ ((m+3 : ℕ) : ℝ) := by exact_mod_cast hn
  have he : 1 ≤ ε * ((m+3 : ℕ) : ℝ) := by
    have h := (Nat.le_ceil (1/ε)).trans (Nat.cast_le.mpr hn')
    rw [div_le_iff₀ hε] at h
    linarith
  generalize ((m+3 : ℕ) : ℝ) = x at *
  generalize (((m-323)/4+1-4 : ℕ) : ℝ) = y at *
  have h4 : (x-341)^4 ≤ (4*y)^4 := pow_le_pow_left₀ (by linarith) h3 4
  have h5 : x^4 - 1364*x^3 ≤ (x-341)^4 := by
    have h : (x-341)^4 = x^4 - 1364*x^3 + 116281*(x*(6*x - 1364) + 116281) := by ring
    have h' : 0 ≤ x*(6*x - 1364) := mul_nonneg (by linarith) (by linarith)
    rw [h]
    linarith
  have h6 : x^3 ≤ ε*x*x^3 := le_mul_of_one_le_left (by positivity) he
  have h7 : (4*y)^4 = 256*y^4 := by ring
  have h8 : ε*x*x^3 = ε*x^4 := by ring
  have h9 : 0 ≤ x^3 := by positivity
  rw [sub_mul]
  linarith

end CliqueTopology
