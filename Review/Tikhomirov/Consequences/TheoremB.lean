module

public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Corollary43.Main
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Theorem B from Corollary 4.3

Theorem B (TeX 267-284) is announced as "a corollary of the main technical
result of this paper, Theorem 4.2"; the paper gives no proof of it. It is the
special case of Corollary 4.3 (TeX 607-620) for the box

`𝒜 = {-2N, …, -N-1, N+1, …, 2N}^{⌊δn⌋} × {-N, …, N}^{n-⌊δn⌋}`.

* `admissible_theoremBBox`: for `n ≥ 3` and `N ≥ 1` this box is
  `(N, n, 3, δ)`-admissible, for every real `δ`. The index conventions agree
  (`lt_floor_iff`): `(i : ℕ) < ⌊δ n⌋₊`, which selects the punctured factors in
  `Statements.theoremBBox`, is the condition `i + 1 ≤ δ n` of `Admissible`
  (the paper's "`i ≤ δ n`" for the 1-based index). `K = 3` because the factors
  have `2N` and `2N + 1 ≤ 3N` elements; `n ≥ 3` because the fifth condition
  `max A_i < n N` reads `2N < n N`.
* `prob_unifBox_lt_le_of_card_filter_le`: the passage from the counting form
  of Corollary 4.3 (`≥ L/N`, a proportion of `𝒜`) to the probability form of
  Theorem B (`> L/N`, the law of a uniform point of `𝒜`).
* `theoremBAt_of_anticoncentrationAt`: at fixed `(δ, p, ε)`, with no hypothesis
  on their ranges, the body of Theorem B follows from the body of
  Corollary 4.3 at `(δ, ε, p, K = 3)`, with the same `L` and with threshold
  `max(n₀, 3)`.
* `theoremB_of_anticoncentration :
  Statements.anticoncentration → Statements.theoremB`.

The value of `δ` is the same on both sides: Theorem B at `δ = 1` is deduced
from Corollary 4.3 at `δ = 1` and from nothing else. For `δ = 1` all factors
of the box are punctured, so the box is `(N, n, K, δ')`-admissible for no
`δ' < 1` and no `K` (`not_admissible_theoremBBox_one`: the last factor, of
index `n > δ' n`, would have to have at least `2N + 1` elements).
-/

namespace Tikhomirov.Consequences

open Finset

noncomputable section

/-! ## The two kinds of factors -/

/-- The punctured factor `{-2N, …, -N-1, N+1, …, 2N}` of the box of Theorem B. -/
def outer (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * N : ℤ)) (-(N : ℤ) - 1) ∪ Finset.Icc ((N : ℤ) + 1) (2 * N)

/-- The full factor `{-N, …, N}` of the box of Theorem B. -/
def inner (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

theorem mem_outer {N : ℕ} {a : ℤ} :
    a ∈ outer N ↔ (-(2 * N : ℤ) ≤ a ∧ a ≤ -(N : ℤ) - 1) ∨ ((N : ℤ) + 1 ≤ a ∧ a ≤ 2 * N) := by
  unfold outer
  rw [mem_union, mem_Icc, mem_Icc]

theorem mem_inner {N : ℕ} {a : ℤ} : a ∈ inner N ↔ -(N : ℤ) ≤ a ∧ a ≤ N := by
  unfold inner
  rw [mem_Icc]

theorem card_outer (N : ℕ) : (outer N).card = 2 * N := by
  unfold outer
  rw [card_union_of_disjoint, Int.card_Icc, Int.card_Icc]
  · omega
  · refine disjoint_left.mpr fun a ha hb => ?_
    rw [mem_Icc] at ha hb
    omega

theorem card_inner (N : ℕ) : (inner N).card = 2 * N + 1 := by
  unfold inner
  rw [Int.card_Icc]
  omega

/-- The index conventions of `Statements.theoremBBox` and of `Admissible`
agree: for a 0-based index `i`, `i < ⌊r⌋₊` iff `i + 1 ≤ r`. -/
theorem lt_floor_iff (r : ℝ) (i : ℕ) : i < ⌊r⌋₊ ↔ (i : ℝ) + 1 ≤ r := by
  have h : i + 1 ≤ ⌊r⌋₊ ↔ ((i + 1 : ℕ) : ℝ) ≤ r := Nat.le_floor_iff' (Nat.succ_ne_zero i)
  rw [Nat.cast_add, Nat.cast_one] at h
  exact Nat.lt_iff_add_one_le.trans h

/-- The factors of the box of Theorem B, with the index condition of
`Admissible`. -/
theorem theoremBBox_eq (n N : ℕ) (δ : ℝ) (i : Fin n) :
    Statements.theoremBBox n N δ i = if (i : ℝ) + 1 ≤ δ * n then outer N else inner N := by
  unfold Statements.theoremBBox outer inner
  by_cases h : (i : ℝ) + 1 ≤ δ * n
  · rw [ite_eq_left h, ite_eq_left ((lt_floor_iff _ _).mpr h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((lt_floor_iff _ _).mp h')]

theorem theoremBBox_of_le {n N : ℕ} {δ : ℝ} {i : Fin n} (h : (i : ℝ) + 1 ≤ δ * n) :
    Statements.theoremBBox n N δ i = outer N := by
  rw [theoremBBox_eq, ite_eq_left h]

theorem theoremBBox_of_lt {n N : ℕ} {δ : ℝ} {i : Fin n} (h : δ * n < (i : ℝ) + 1) :
    Statements.theoremBBox n N δ i = inner N := by
  rw [theoremBBox_eq, ite_eq_right (not_le.mpr h)]

theorem card_theoremBBox_le {n N : ℕ} (hN : 1 ≤ N) (δ : ℝ) (i : Fin n) :
    (Statements.theoremBBox n N δ i).card ≤ 3 * N := by
  rw [theoremBBox_eq]
  split_ifs
  · rw [card_outer]
    omega
  · rw [card_inner]
    omega

theorem theoremBBox_nonempty {n N : ℕ} (hN : 1 ≤ N) (δ : ℝ) (i : Fin n) :
    (Statements.theoremBBox n N δ i).Nonempty := by
  refine card_pos.mp ?_
  rw [theoremBBox_eq]
  split_ifs
  · rw [card_outer]
    omega
  · rw [card_inner]
    omega

theorem le_two_mul_of_mem_theoremBBox {n N : ℕ} {δ : ℝ} {i : Fin n} {a : ℤ}
    (ha : a ∈ Statements.theoremBBox n N δ i) : a ≤ 2 * (N : ℤ) := by
  rw [theoremBBox_eq] at ha
  split_ifs at ha
  · rw [mem_outer] at ha
    omega
  · rw [mem_inner] at ha
    omega

/-! ## Admissibility -/

/-- The box of Theorem B is `(N, n, 3, δ)`-admissible for `n ≥ 3`, `N ≥ 1` and
every real `δ` (TeX 527-537 for TeX 275-276). -/
theorem admissible_theoremBBox {n N : ℕ} (hn : 3 ≤ n) (hN : 1 ≤ N) (δ : ℝ) :
    Admissible N n 3 δ (Statements.theoremBBox n N δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i a ha
    rw [theoremBBox_eq] at ha ⊢
    split_ifs at ha ⊢
    · rw [mem_outer] at ha ⊢
      omega
    · rw [mem_inner] at ha ⊢
      omega
  · intro i h
    rw [theoremBBox_of_lt h]
    exact ⟨⟨_, _, rfl⟩, (card_inner N).ge⟩
  · intro i h
    rw [theoremBBox_of_le h]
    refine ⟨⟨_, _, _, _, rfl⟩, (card_outer N).ge, fun a ha => ?_⟩
    rw [mem_outer] at ha
    rw [mem_Icc]
    omega
  · have hcard : ∀ i : Fin n, ((Statements.theoremBBox n N δ i).card : ℝ) ≤ 3 * (N : ℝ) := by
      intro i
      exact_mod_cast card_theoremBBox_le hN δ i
    calc ∏ i, ((Statements.theoremBBox n N δ i).card : ℝ)
        ≤ ∏ _i : Fin n, (3 * (N : ℝ)) :=
          prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hcard i)
      _ = (3 * (N : ℝ)) ^ n := by rw [prod_const, card_univ, Fintype.card_fin]
  · intro i a ha
    have ha2 := le_two_mul_of_mem_theoremBBox ha
    have h3 : (3 : ℤ) * N ≤ (n : ℤ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    linarith

/-- For `δ = 1` the box of Theorem B (all of whose factors are punctured) is
not `(N, n, K, δ')`-admissible for any `δ' < 1`, whatever `K`: its last factor
has index `n > δ' n` and only `2N` elements. So Theorem B at `δ = 1` cannot be
obtained from Corollary 4.3 at a smaller `δ` by way of this box. -/
theorem not_admissible_theoremBBox_one {n N : ℕ} (hn : 1 ≤ n) {K δ' : ℝ} (hδ' : δ' < 1) :
    ¬ Admissible N n K δ' (Statements.theoremBBox n N 1) := by
  intro h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = n := ⟨⟨n - 1, by omega⟩, Nat.sub_add_cancel hn⟩
  have hi' : ((i : ℕ) : ℝ) + 1 = n := by exact_mod_cast hi
  have h1 : δ' * n < ((i : ℕ) : ℝ) + 1 := by
    rw [hi']
    nlinarith
  have h2 := (h.interval i h1).2
  have h3 : Statements.theoremBBox n N 1 i = outer N := theoremBBox_of_le (by rw [hi', one_mul])
  rw [h3, card_outer] at h2
  omega

/-! ## From the counting form to the probability form -/

open Classical in
/-- If at most the proportion `B` of the points `x` of a nonempty box `𝒜`
satisfy `c ≤ g x`, then `P{c < g(X)} ≤ B` for `X` uniform on `𝒜`. -/
theorem prob_unifBox_lt_le_of_card_filter_le {n : ℕ} (A : Fin n → Finset ℤ)
    (hA : ∀ i, (A i).Nonempty) (g : (Fin n → ℤ) → ℝ) (c B : ℝ)
    (h : (((Fintype.piFinset A).filter fun x : Fin n → ℤ => c ≤ g x).card : ℝ)
      ≤ B * ((Fintype.piFinset A).card : ℝ)) :
    prob (unifBox A) (fun X => c < g fun i => (X i : ℤ)) ≤ B := by
  have hpos : (0 : ℝ) < ((Fintype.piFinset A).card : ℝ) := by
    rw [Fintype.card_piFinset]
    exact Nat.cast_pos.mpr (prod_pos fun i _ => (hA i).card_pos)
  have hE := Corollary43.prob_unifBox_mul_card A (fun x : Fin n → ℤ => c < g x)
  refine le_of_mul_le_mul_right
    (le_of_eq_of_le hE (le_trans (Nat.cast_le.mpr (card_le_card ?_)) h)) hpos
  exact monotone_filter_right _ fun x _ hx => le_of_lt hx

/-! ## Theorem B -/

/-- The body of `Statements.theoremB` at fixed `δ, p, ε`. No range of the
parameters is assumed. -/
def TheoremBAt (δ p ε : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M →
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹ →
        prob (unifBox (Statements.theoremBBox n N δ))
            (fun X => L / N < bernLevy p (fun i => ((X i : ℤ) : ℝ)) (Real.sqrt n))
          ≤ Real.exp (-(M * n))

/-- `Statements.theoremB` is `TheoremBAt` on the range of Theorem B. -/
theorem theoremB_iff :
    Statements.theoremB ↔
      ∀ δ p ε : ℝ, 0 < δ → δ ≤ 1 → 0 < p → p ≤ 1 / 2 → 0 < ε → ε < p → TheoremBAt δ p ε :=
  Iff.rfl

/-- **Theorem B at fixed `(δ, p, ε)`** from Corollary 4.3 at `(δ, ε, p, K = 3)`.
The constant `L_B` is the constant `L` of the corollary and the threshold is
`max(n₀, 3)`. No hypothesis on the ranges of `δ, p, ε` is used. -/
theorem theoremBAt_of_anticoncentrationAt {δ p ε : ℝ}
    (h : Corollary43.AnticoncentrationAt δ ε p 3) : TheoremBAt δ p ε := by
  obtain ⟨L, hL, hM⟩ := h
  refine ⟨L, hL, fun M hM1 => ?_⟩
  obtain ⟨n₀, hn₀, hbound⟩ := hM M hM1
  refine ⟨max n₀ 3, le_trans hn₀ (le_max_left _ _), fun n N hn hN hNle => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hcount := hbound n N hn0 hN hNle _ (admissible_theoremBBox hn3 hN δ)
  exact prob_unifBox_lt_le_of_card_filter_le (Statements.theoremBBox n N δ)
    (theoremBBox_nonempty hN δ)
    (fun x => bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n)) (L / N) (Real.exp (-(M * n)))
    hcount

/-- **Theorem B** (TeX 267-284) from Corollary 4.3 (TeX 607-620). -/
theorem theoremB_of_anticoncentration (h : Statements.anticoncentration) : Statements.theoremB :=
  theoremB_iff.mpr fun δ p ε hδ0 hδ1 hp0 hp1 hε0 hεp =>
    theoremBAt_of_anticoncentrationAt
      (Corollary43.anticoncentration_iff.mp h δ ε p 3 hδ0 hδ1 hε0 (by linarith) hp0 hp1
        (by norm_num))

end

end Tikhomirov.Consequences
