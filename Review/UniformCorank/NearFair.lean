module

public import Review.UniformCorank.DeletedRow
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Deterministic steps of the near-fair proof

Deterministic statements used in
`docs/review-deliverables/2026-12-17/near-fair-crossover/proof.md` (cited as
P), in `docs/review-deliverables/2026-12-17/near-fair-crossover/bits.md`, and
in `docs/review-deliverables/2026-12-17/uniform-corank-target/proof.md` (cited
as UC). Nothing here is probabilistic.

* **Row-space covering** (P §5, Lemma 5.2): if `z ᵥ* W` is a combination of
  fixed vectors `g l` and `z k ≠ 0`, then row `k` of `W` is orthogonal to
  every vector that is killed by the other rows of `W` and is orthogonal to
  every `g l`. This is the inclusion "the event lies in
  `⋃_k {⟨r′_k, X_k⟩ = 0}`" of that proof, without the choice of `X_k` and
  without any probability.
* **Two-valued sums in a short interval** (P §5, Proposition 5.3, Cases A and
  B; bits.md, Proposition 5.3-bit): the case analysis on the numbers
  `α ε + β ε′` with `ε, ε′ ∈ {−1, 1}` or `ε, ε′ ∈ {0, 1}` that lie in one
  interval of length at most `1/10`, when `α ≥ 17/25`.
* **Rank drop when a column is deleted** (UC §5, Lemma 3): "Then e_{n′+1} is
  in the row space of W, so rank B = rank W − 1".

In the second part the numbers `ε, ε′` are elements of the ordered field,
constrained by hypotheses such as `ε' = 1 ∨ ε' = -1` (signs) or
`ε' = 0 ∨ ε' = 1` (bits). "The value lies in the interval `[lo, hi]`" is
written `… ∈ Set.Icc lo hi`. The second part is stated over any linearly
ordered field, in particular over `ℝ`. The sources also assume `α ≥ |β|`;
no statement below needs it, only its consequence `α ≥ 17/25` (the sources'
`α ≥ 0.68`).
-/

namespace UniformCorank

open Matrix Module

/-! ## 1. Row-space covering (P, Lemma 5.2) -/

section RowSpaceCovering

variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Core of the row-space covering. If `z k ≠ 0`, the vector `x` is orthogonal
to every row of `W` other than row `k`, and `x` is orthogonal to the
combination `z ᵥ* W` of the rows, then `x` is orthogonal to row `k`.

With `z ᵥ* W = 0` this is `deleted_row_dotProduct_eq_zero`. -/
theorem row_dotProduct_eq_zero_of_vecMul_dotProduct (W : Matrix m n K) (z : m → K)
    {k : m} (hk : z k ≠ 0) (x : n → K) (hx : ∀ i, i ≠ k → W i ⬝ᵥ x = 0)
    (h : (z ᵥ* W) ⬝ᵥ x = 0) : W k ⬝ᵥ x = 0 := by
  classical
  have h0 : z ⬝ᵥ (W *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, h]
  have h1 : z ⬝ᵥ (W *ᵥ x) = z k * (W k ⬝ᵥ x) := by
    rw [dotProduct, Finset.sum_eq_single k]
    · rfl
    · intro i _ hi
      have : (W *ᵥ x) i = 0 := hx i hi
      rw [this, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ k) h'
  rw [h1] at h0
  exact (mul_eq_zero.mp h0).resolve_left hk

/-- **Row-space covering, a family of fixed vectors, pointwise form.** If
`z ᵥ* W = ∑ l, c l • g l` and `z k ≠ 0`, then every `x` orthogonal to all rows
of `W` other than row `k` and to every `g l` is orthogonal to row `k`. -/
theorem row_space_covering_sum_of_rows {ι : Type*} [Fintype ι] (W : Matrix m n K)
    (g : ι → n → K) (z : m → K) (c : ι → K) (hz : z ᵥ* W = ∑ l, c l • g l)
    {k : m} (hk : z k ≠ 0) (x : n → K) (hx : ∀ i, i ≠ k → W i ⬝ᵥ x = 0)
    (hg : ∀ l, g l ⬝ᵥ x = 0) : W k ⬝ᵥ x = 0 := by
  refine row_dotProduct_eq_zero_of_vecMul_dotProduct W z hk x hx ?_
  rw [hz, sum_dotProduct]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [smul_dotProduct, hg l, smul_zero]

/-- **Row-space covering, a family of fixed vectors.** If
`z ᵥ* W = ∑ l, c l • g l` and `z k ≠ 0`, then every `x` in the kernel of `W`
with row `k` removed that is orthogonal to every `g l` is orthogonal to row
`k` of `W`.

Supports P §5, Lemma 5.2: "V_k = ker W′_k ∩ g_1^⊥ ∩ ⋯ ∩ g_i^⊥ … r′_k is
orthogonal to V_k because r′_k lies in the span of the other rows and the
g_l". -/
theorem row_space_covering_sum {ι : Type*} [Fintype ι] (W : Matrix m n K)
    (g : ι → n → K) (z : m → K) (c : ι → K) (hz : z ᵥ* W = ∑ l, c l • g l)
    {k : m} (hk : z k ≠ 0) (x : n → K)
    (hx : (W.submatrix (Subtype.val : {i // i ≠ k} → m) id) *ᵥ x = 0)
    (hg : ∀ l, g l ⬝ᵥ x = 0) : W k ⬝ᵥ x = 0 :=
  row_space_covering_sum_of_rows W g z c hz hk x (fun i hi => congrFun hx ⟨i, hi⟩) hg

/-- **Row-space covering, one fixed vector** (P §5, Lemma 5.2 with `i = 1`).
If `z ᵥ* W = c • g` and `z k ≠ 0`, then every `x` in the kernel of `W` with
row `k` removed that is orthogonal to `g` is orthogonal to row `k` of `W`. -/
theorem row_space_covering_one (W : Matrix m n K) (g : n → K) (z : m → K) (c : K)
    (hz : z ᵥ* W = c • g) {k : m} (hk : z k ≠ 0) (x : n → K)
    (hx : (W.submatrix (Subtype.val : {i // i ≠ k} → m) id) *ᵥ x = 0)
    (hg : g ⬝ᵥ x = 0) : W k ⬝ᵥ x = 0 := by
  refine row_dotProduct_eq_zero_of_vecMul_dotProduct W z hk x
    (fun i hi => congrFun hx ⟨i, hi⟩) ?_
  rw [hz, smul_dotProduct, hg, smul_zero]

/-- **Row-space covering, two fixed vectors** (P §5, Lemma 5.2 with `i = 2`).
If `z ᵥ* W = c₁ • g₁ + c₂ • g₂` and `z k ≠ 0`, then every `x` in the kernel of
`W` with row `k` removed that is orthogonal to `g₁` and to `g₂` is orthogonal
to row `k` of `W`. -/
theorem row_space_covering_two (W : Matrix m n K) (g₁ g₂ : n → K) (z : m → K)
    (c₁ c₂ : K) (hz : z ᵥ* W = c₁ • g₁ + c₂ • g₂) {k : m} (hk : z k ≠ 0) (x : n → K)
    (hx : (W.submatrix (Subtype.val : {i // i ≠ k} → m) id) *ᵥ x = 0)
    (hg₁ : g₁ ⬝ᵥ x = 0) (hg₂ : g₂ ⬝ᵥ x = 0) : W k ⬝ᵥ x = 0 := by
  refine row_dotProduct_eq_zero_of_vecMul_dotProduct W z hk x
    (fun i hi => congrFun hx ⟨i, hi⟩) ?_
  rw [hz, add_dotProduct, smul_dotProduct, smul_dotProduct, hg₁, hg₂, smul_zero, smul_zero,
    add_zero]

omit [Fintype n] in
/-- If the `g l` are linearly independent and `z ᵥ* W = ∑ l, c l • g l` with
`z`, `c` not both zero, then `z` has a nonzero coordinate.

Supports P §5, Lemma 5.2: "Since the g_l are independent, z ≠ 0; fix k with
z_k ≠ 0." -/
theorem exists_ne_zero_of_vecMul_eq_sum {ι : Type*} [Fintype ι] (W : Matrix m n K)
    (g : ι → n → K) (hg : LinearIndependent K g) (z : m → K) (c : ι → K)
    (hz : z ᵥ* W = ∑ l, c l • g l) (hzc : z ≠ 0 ∨ c ≠ 0) : ∃ k, z k ≠ 0 := by
  by_contra hne
  have hz0 : z = 0 := by
    funext k
    by_contra hk
    exact hne ⟨k, hk⟩
  rw [hz0, zero_vecMul] at hz
  have hc : c = 0 := by
    funext l
    exact Fintype.linearIndependent_iff.mp hg c hz.symm l
  rcases hzc with h | h
  · exact h hz0
  · exact h hc

/-- **Row-space covering, as used in P §5, Lemma 5.2.** Let the `g l` be
linearly independent, and suppose the span of the `g l` meets the row space
of `W` in the sense that `z ᵥ* W = ∑ l, c l • g l` with `z`, `c` not both
zero. Then there is a row index `k` such that row `k` is orthogonal to every
vector of `ker W_k ∩ ⋂_l (g l)^⊥`, where `W_k` is `W` with row `k` removed.

This is the inclusion of the event of Lemma 5.2 in `⋃_k {⟨r′_k, X_k⟩ = 0}`,
for any choice of `X_k` in `V_k`. That `V_k ≠ 0` is a dimension count which
is not formalized here. -/
theorem row_space_covering {ι : Type*} [Fintype ι] (W : Matrix m n K)
    (g : ι → n → K) (hg : LinearIndependent K g) (z : m → K) (c : ι → K)
    (hz : z ᵥ* W = ∑ l, c l • g l) (hzc : z ≠ 0 ∨ c ≠ 0) :
    ∃ k : m, ∀ x : n → K,
      (W.submatrix (Subtype.val : {i // i ≠ k} → m) id) *ᵥ x = 0 →
      (∀ l, g l ⬝ᵥ x = 0) → W k ⬝ᵥ x = 0 := by
  obtain ⟨k, hk⟩ := exists_ne_zero_of_vecMul_eq_sum W g hg z c hz hzc
  exact ⟨k, fun x hx hgx => row_space_covering_sum W g z c hz hk x hx hgx⟩

end RowSpaceCovering

/-! ## 2. Two-valued sums in a short interval (P, Proposition 5.3) -/

section TwoValued

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ### Signs -/

/-- **(a), signs.** If `α ≥ 17/25`, `|β| ≤ 1/10` and the interval `[lo, hi]`
has length at most `1/10`, then it does not contain both a value
`α + β ε′` and a value `−α + β ε″` with `ε′, ε″ ∈ {1, −1}`.

Supports P §5, Proposition 5.3, Case A: "v_j has the sign of W_{uj} and
|v_j| ≥ α − |β| ≥ 0.58. The interval I cannot contain both a number ≥ 0.58
and a number ≤ −0.58." -/
theorem sign_pair_not_both_of_abs_le {α β lo hi ε' ε'' : F}
    (hα : 17 / 25 ≤ α) (hlen : hi - lo ≤ 1 / 10) (hβ : |β| ≤ 1 / 10)
    (hε' : ε' = 1 ∨ ε' = -1) (hε'' : ε'' = 1 ∨ ε'' = -1) :
    ¬ (α + β * ε' ∈ Set.Icc lo hi ∧ -α + β * ε'' ∈ Set.Icc lo hi) := by
  rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  obtain ⟨hb1, hb2⟩ := abs_le.mp hβ
  rcases hε' with rfl | rfl <;> rcases hε'' with rfl | rfl <;> linarith

/-- **(b), signs.** If `2 |β|` exceeds the length of `[lo, hi]`, then for a
given first term `α ε` at most one `ε′ ∈ {1, −1}` puts `α ε + β ε′` in the
interval. Here `ε` is any element of the field.

Supports P §5, Proposition 5.3, Case B: "The two candidates differ by
2|β| > 2κ₁, so |Φ(ε)| ≤ 1." -/
theorem sign_second_unique {α β lo hi ε ε₁ ε₂ : F} (hβ : hi - lo < 2 * |β|)
    (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hI₁ : α * ε + β * ε₁ ∈ Set.Icc lo hi) (hI₂ : α * ε + β * ε₂ ∈ Set.Icc lo hi) :
    ε₁ = ε₂ := by
  obtain ⟨a1, a2⟩ := hI₁
  obtain ⟨b1, b2⟩ := hI₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · exfalso
    have hb : |β| ≤ (hi - lo) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · exfalso
    have hb : |β| ≤ (hi - lo) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rfl

/-- **(c), signs.** If `α ≥ 17/25` and `[lo, hi]` has length at most `1/10`,
and both `α + β σ` and `−α + β σ′` lie in the interval with
`σ, σ′ ∈ {1, −1}`, then `σ′ = −σ`.

Supports P §5, Proposition 5.3, Case B, second and third bullets: the case
`Φ(1) = Φ(−1)` "cannot in fact occur, since it would require 2α ≤ 2κ₁", and
"Otherwise Φ(1) = {σ} and Φ(−1) = {σ′} with σ′ ≠ σ, so σ′ = −σ". -/
theorem sign_opposite_of_both {α β lo hi σ σ' : F}
    (hα : 17 / 25 ≤ α) (hlen : hi - lo ≤ 1 / 10)
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (h₁ : α + β * σ ∈ Set.Icc lo hi) (h₂ : -α + β * σ' ∈ Set.Icc lo hi) :
    σ' = -σ := by
  obtain ⟨_, a2⟩ := h₁
  obtain ⟨b1, _⟩ := h₂
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  · exfalso
    linarith
  · rfl
  · exact (neg_neg (1 : F)).symm
  · exfalso
    linarith

/-- **Proposition 5.3 of P, the case analysis for two rows of signs.** Let
`a`, `b` take the values `1`, `−1` on a set `G` of indices, and suppose all
the numbers `α a j + β b j`, `j ∈ G`, lie in one interval of length at most
`1/10`, with `α ≥ 17/25`. Then `a` is constant on `G`, or `β ≠ 0` and there
is a sign `σ` with `b j = σ a j` for all `j ∈ G`.

This is the conclusion "r_u ∈ 𝒮" or "r_v ∈ 𝒮(r_u)" of Cases A and B of P §5,
Proposition 5.3, with `G` the set of good columns; the sets `𝒮`, `𝒮(g)` and
their cardinalities are not formalized. -/
theorem sign_rows_constant_or_proportional {ι : Type*} (G : Set ι) (a b : ι → F)
    {α β lo hi : F} (hα : 17 / 25 ≤ α) (hlen : hi - lo ≤ 1 / 10)
    (ha : ∀ j ∈ G, a j = 1 ∨ a j = -1) (hb : ∀ j ∈ G, b j = 1 ∨ b j = -1)
    (hI : ∀ j ∈ G, α * a j + β * b j ∈ Set.Icc lo hi) :
    (∀ j ∈ G, ∀ j' ∈ G, a j = a j') ∨
      (β ≠ 0 ∧ ∃ σ : F, (σ = 1 ∨ σ = -1) ∧ ∀ j ∈ G, b j = σ * a j) := by
  -- the two forms of the hypothesis `hI`, according to the value of `a j`
  have hpos : ∀ j ∈ G, a j = 1 → α + β * b j ∈ Set.Icc lo hi := by
    intro j hj h
    have := hI j hj
    rw [h, mul_one] at this
    exact this
  have hneg : ∀ j ∈ G, a j = -1 → -α + β * b j ∈ Set.Icc lo hi := by
    intro j hj h
    have := hI j hj
    rw [h, mul_neg, mul_one] at this
    exact this
  by_cases hβ : |β| ≤ 1 / 10
  · -- Case A
    left
    intro j hj j' hj'
    rcases ha j hj with h | h <;> rcases ha j' hj' with h' | h'
    · rw [h, h']
    · exact absurd ⟨hpos j hj h, hneg j' hj' h'⟩
        (sign_pair_not_both_of_abs_le hα hlen hβ (hb j hj) (hb j' hj'))
    · exact absurd ⟨hpos j' hj' h', hneg j hj h⟩
        (sign_pair_not_both_of_abs_le hα hlen hβ (hb j' hj') (hb j hj))
    · rw [h, h']
  · -- Case B
    have hβ' : 1 / 10 < |β| := not_le.mp hβ
    have hβ2 : hi - lo < 2 * |β| := by linarith
    have hβ0 : β ≠ 0 := abs_pos.mp (by linarith)
    by_cases hconst : ∀ j ∈ G, ∀ j' ∈ G, a j = a j'
    · exact Or.inl hconst
    · right
      refine ⟨hβ0, ?_⟩
      -- an index with `a = 1` and an index with `a = -1`
      have hex : ∃ j₁ ∈ G, ∃ j₂ ∈ G, a j₁ = 1 ∧ a j₂ = -1 := by
        by_contra hno
        apply hconst
        intro j hj j' hj'
        rcases ha j hj with h | h <;> rcases ha j' hj' with h' | h'
        · rw [h, h']
        · exact absurd ⟨j, hj, j', hj', h, h'⟩ hno
        · exact absurd ⟨j', hj', j, hj, h', h⟩ hno
        · rw [h, h']
      obtain ⟨j₁, hj₁, j₂, hj₂, h1, h2⟩ := hex
      have hopp : b j₂ = -b j₁ :=
        sign_opposite_of_both hα hlen (hb j₁ hj₁) (hb j₂ hj₂) (hpos j₁ hj₁ h1)
          (hneg j₂ hj₂ h2)
      refine ⟨b j₁, hb j₁ hj₁, ?_⟩
      intro j hj
      rcases ha j hj with h | h
      · have hI₁ := hI j hj
        have hI₂ := hI j₁ hj₁
        rw [h] at hI₁
        rw [h1] at hI₂
        rw [h, mul_one]
        exact sign_second_unique hβ2 (hb j hj) (hb j₁ hj₁) hI₁ hI₂
      · have hI₁ := hI j hj
        have hI₂ := hI j₂ hj₂
        rw [h] at hI₁
        rw [h2] at hI₂
        rw [h, mul_neg, mul_one, ← hopp]
        exact sign_second_unique hβ2 (hb j hj) (hb j₂ hj₂) hI₁ hI₂

/-! ### Bits -/

/-- **(a′), bits.** If `α ≥ 17/25`, `|β| ≤ 1/10` and the interval `[lo, hi]`
has length at most `1/10`, then it does not contain both a value `β ε′`
(first bit `0`) and a value `α + β ε″` (first bit `1`) with
`ε′, ε″ ∈ {0, 1}`.

Supports bits.md, Proposition 5.3-bit, Case A: "If W_{uj} = 0 then
|v_j| ≤ 1/10; if W_{uj} = 1 then v_j ≥ α − 1/10 ≥ 0.58. An interval of length
1/10 does not contain numbers of both kinds". -/
theorem bit_pair_not_both_of_abs_le {α β lo hi ε' ε'' : F}
    (hα : 17 / 25 ≤ α) (hlen : hi - lo ≤ 1 / 10) (hβ : |β| ≤ 1 / 10)
    (hε' : ε' = 0 ∨ ε' = 1) (hε'' : ε'' = 0 ∨ ε'' = 1) :
    ¬ (β * ε' ∈ Set.Icc lo hi ∧ α + β * ε'' ∈ Set.Icc lo hi) := by
  rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
  obtain ⟨hb1, hb2⟩ := abs_le.mp hβ
  rcases hε' with rfl | rfl <;> rcases hε'' with rfl | rfl <;> linarith

/-- **(b′), bits.** If `|β|` exceeds the length of `[lo, hi]`, then for a
given first term `α ε` at most one `ε′ ∈ {0, 1}` puts `α ε + β ε′` in the
interval. Here `ε` is any element of the field.

Supports bits.md, Proposition 5.3-bit, Case B: "The two candidates differ by
|β| > 2κ₁, so |Φ(ε)| ≤ 1". -/
theorem bit_second_unique {α β lo hi ε ε₁ ε₂ : F} (hβ : hi - lo < |β|)
    (h₁ : ε₁ = 0 ∨ ε₁ = 1) (h₂ : ε₂ = 0 ∨ ε₂ = 1)
    (hI₁ : α * ε + β * ε₁ ∈ Set.Icc lo hi) (hI₂ : α * ε + β * ε₂ ∈ Set.Icc lo hi) :
    ε₁ = ε₂ := by
  obtain ⟨a1, a2⟩ := hI₁
  obtain ⟨b1, b2⟩ := hI₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · exfalso
    have hb : |β| ≤ hi - lo := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · exfalso
    have hb : |β| ≤ hi - lo := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rfl

/-- **(c′), bits.** If `α ≥ 17/25` and `[lo, hi]` has length at most `1/10`,
and both `β σ` (first bit `0`) and `α + β σ′` (first bit `1`) lie in the
interval, then `σ′ ≠ σ`. No hypothesis on `σ`, `σ′` is needed.

Supports bits.md, Proposition 5.3-bit, Case B: "Φ(0) = Φ(1) is impossible,
since βε′ and α + βε′ differ by α ≥ 0.68." -/
theorem bit_ne_of_both {α β lo hi σ σ' : F}
    (hα : 17 / 25 ≤ α) (hlen : hi - lo ≤ 1 / 10)
    (h₁ : β * σ ∈ Set.Icc lo hi) (h₂ : α + β * σ' ∈ Set.Icc lo hi) :
    σ' ≠ σ := by
  rintro rfl
  obtain ⟨a1, _⟩ := h₁
  obtain ⟨_, b2⟩ := h₂
  linarith

/-- **(c′), bits, complement form.** With `σ, σ′ ∈ {0, 1}` in addition,
`σ′ = 1 − σ`.

Supports bits.md, Proposition 5.3-bit, Case B: "Otherwise Φ(0) = {σ},
Φ(1) = {1 − σ}". -/
theorem bit_complement_of_both {α β lo hi σ σ' : F}
    (hα : 17 / 25 ≤ α) (hlen : hi - lo ≤ 1 / 10)
    (hσ : σ = 0 ∨ σ = 1) (hσ' : σ' = 0 ∨ σ' = 1)
    (h₁ : β * σ ∈ Set.Icc lo hi) (h₂ : α + β * σ' ∈ Set.Icc lo hi) :
    σ' = 1 - σ := by
  have hne := bit_ne_of_both hα hlen h₁ h₂
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  · exact absurd rfl hne
  · exact (sub_zero (1 : F)).symm
  · exact (sub_self (1 : F)).symm
  · exact absurd rfl hne

/-- **Proposition 5.3-bit of bits.md, the case analysis for two rows of
bits.** Let `a`, `b` take the values `0`, `1` on a set `G` of indices, and
suppose all the numbers `α a j + β b j`, `j ∈ G`, lie in one interval of
length at most `1/10`, with `α ≥ 17/25`. Then `a` is constant on `G`, or
`β ≠ 0` and either `b j = a j` for all `j ∈ G` or `b j = 1 − a j` for all
`j ∈ G`.

This is the conclusion "r_u ∈ 𝒮" or "r_v ∈ 𝒮(r_u)" of Cases A and B of
Proposition 5.3-bit; the sets `𝒮`, `𝒮(g)` and their cardinalities are not
formalized. -/
theorem bit_rows_constant_or_equal_or_complement {ι : Type*} (G : Set ι) (a b : ι → F)
    {α β lo hi : F} (hα : 17 / 25 ≤ α) (hlen : hi - lo ≤ 1 / 10)
    (ha : ∀ j ∈ G, a j = 0 ∨ a j = 1) (hb : ∀ j ∈ G, b j = 0 ∨ b j = 1)
    (hI : ∀ j ∈ G, α * a j + β * b j ∈ Set.Icc lo hi) :
    (∀ j ∈ G, ∀ j' ∈ G, a j = a j') ∨
      (β ≠ 0 ∧ ((∀ j ∈ G, b j = a j) ∨ (∀ j ∈ G, b j = 1 - a j))) := by
  -- the two forms of the hypothesis `hI`, according to the value of `a j`
  have hzero : ∀ j ∈ G, a j = 0 → β * b j ∈ Set.Icc lo hi := by
    intro j hj h
    have := hI j hj
    rw [h, mul_zero, zero_add] at this
    exact this
  have hone : ∀ j ∈ G, a j = 1 → α + β * b j ∈ Set.Icc lo hi := by
    intro j hj h
    have := hI j hj
    rw [h, mul_one] at this
    exact this
  by_cases hβ : |β| ≤ 1 / 10
  · -- Case A
    left
    intro j hj j' hj'
    rcases ha j hj with h | h <;> rcases ha j' hj' with h' | h'
    · rw [h, h']
    · exact absurd ⟨hzero j hj h, hone j' hj' h'⟩
        (bit_pair_not_both_of_abs_le hα hlen hβ (hb j hj) (hb j' hj'))
    · exact absurd ⟨hzero j' hj' h', hone j hj h⟩
        (bit_pair_not_both_of_abs_le hα hlen hβ (hb j' hj') (hb j hj))
    · rw [h, h']
  · -- Case B
    have hβ' : 1 / 10 < |β| := not_le.mp hβ
    have hβ1 : hi - lo < |β| := by linarith
    have hβ0 : β ≠ 0 := abs_pos.mp (by linarith)
    by_cases hconst : ∀ j ∈ G, ∀ j' ∈ G, a j = a j'
    · exact Or.inl hconst
    · right
      refine ⟨hβ0, ?_⟩
      -- an index with `a = 0` and an index with `a = 1`
      have hex : ∃ j₀ ∈ G, ∃ j₁ ∈ G, a j₀ = 0 ∧ a j₁ = 1 := by
        by_contra hno
        apply hconst
        intro j hj j' hj'
        rcases ha j hj with h | h <;> rcases ha j' hj' with h' | h'
        · rw [h, h']
        · exact absurd ⟨j, hj, j', hj', h, h'⟩ hno
        · exact absurd ⟨j', hj', j, hj, h', h⟩ hno
        · rw [h, h']
      obtain ⟨j₀, hj₀, j₁, hj₁, h0, h1⟩ := hex
      have hcompl : b j₁ = 1 - b j₀ :=
        bit_complement_of_both hα hlen (hb j₀ hj₀) (hb j₁ hj₁) (hzero j₀ hj₀ h0)
          (hone j₁ hj₁ h1)
      -- `b` is determined by `a` on `G`
      have hb0 : ∀ j ∈ G, a j = 0 → b j = b j₀ := by
        intro j hj h
        have hI₁ := hI j hj
        have hI₂ := hI j₀ hj₀
        rw [h] at hI₁
        rw [h0] at hI₂
        exact bit_second_unique hβ1 (hb j hj) (hb j₀ hj₀) hI₁ hI₂
      have hb1 : ∀ j ∈ G, a j = 1 → b j = b j₁ := by
        intro j hj h
        have hI₁ := hI j hj
        have hI₂ := hI j₁ hj₁
        rw [h] at hI₁
        rw [h1] at hI₂
        exact bit_second_unique hβ1 (hb j hj) (hb j₁ hj₁) hI₁ hI₂
      rcases hb j₀ hj₀ with hσ | hσ
      · -- `Φ(0) = {0}`, `Φ(1) = {1}`: equal rows on `G`
        left
        intro j hj
        rcases ha j hj with h | h
        · rw [hb0 j hj h, hσ, h]
        · rw [hb1 j hj h, hcompl, hσ, h, sub_zero]
      · -- `Φ(0) = {1}`, `Φ(1) = {0}`: complementary rows on `G`
        right
        intro j hj
        rcases ha j hj with h | h
        · rw [hb0 j hj h, hσ, h, sub_zero]
        · rw [hb1 j hj h, hcompl, hσ, h]

end TwoValued

/-! ## 3. Rank drop when a column is deleted (UC, Lemma 3) -/

section RankDrop

variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Rank drop.** If the standard basis vector `e_j` lies in the row space
of `W`, that is `y ᵥ* W = Pi.single j 1` for some `y`, then deleting column
`j` lowers the rank by exactly one.

Supports UC §5, Lemma 3: "Then e_{n′+1} is in the row space of W, so
rank B = rank W − 1". -/
theorem rank_eq_rank_deleted_col_add_one (W : Matrix m n K) (y : m → K) {j : n}
    (hy : y ᵥ* W = Pi.single j 1) :
    W.rank = (W.submatrix id (Subtype.val : {l // l ≠ j} → n)).rank + 1 := by
  -- kernel vectors of `W` vanish at `j`
  have hxj : ∀ x : n → K, W *ᵥ x = 0 → x j = 0 := by
    intro x hx
    have h : (y ᵥ* W) ⬝ᵥ x = 0 := by
      rw [← dotProduct_mulVec, hx, dotProduct_zero]
    rw [hy, single_one_dotProduct] at h
    exact h
  -- split off column `j`
  have hsplit : ∀ x : n → K, W *ᵥ x =
      x j • (fun i => W i j) +
        (W.submatrix id (Subtype.val : {l // l ≠ j} → n)) *ᵥ (fun l => x l.1) := by
    intro x
    funext i
    change ∑ l, W i l * x l = x j * W i j + ∑ l : {l // l ≠ j}, W i l.1 * x l.1
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, mul_comm]
  -- extension by zero at `j`
  let e : ({l // l ≠ j} → K) →ₗ[K] (n → K) :=
    { toFun := fun x' l => if h : l = j then 0 else x' ⟨l, h⟩
      map_add' := fun u v => by
        funext l
        by_cases h : l = j <;> simp [h]
      map_smul' := fun c u => by
        funext l
        by_cases h : l = j <;> simp [h] }
  have he_j : ∀ x', e x' j = 0 := fun x' => by simp [e]
  have he_val : ∀ x' (l : {l // l ≠ j}), e x' l.1 = x' l := fun x' l => by simp [e, l.2]
  have hWe : ∀ x', W *ᵥ (e x') = (W.submatrix id (Subtype.val : {l // l ≠ j} → n)) *ᵥ x' := by
    intro x'
    rw [hsplit, he_j, zero_smul, zero_add]
    congr 1
    funext l
    exact he_val x' l
  have he_inj : Function.Injective e := by
    intro u v huv
    funext l
    have := congrFun huv l.1
    rwa [he_val, he_val] at this
  -- the kernel of `W` is the image of the kernel of the smaller matrix
  have hker : LinearMap.ker W.mulVecLin =
      (LinearMap.ker (W.submatrix id (Subtype.val : {l // l ≠ j} → n)).mulVecLin).map e := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hx
      have hj := hxj x hx
      refine ⟨fun l => x l.1, ?_, ?_⟩
      · have h := hsplit x
        rw [hx, hj, zero_smul, zero_add] at h
        exact h.symm
      · funext l
        by_cases h : l = j
        · rw [h, he_j, hj]
        · exact he_val (fun l => x l.1) ⟨l, h⟩
    · rintro ⟨x', hx', rfl⟩
      rw [hWe]
      exact hx'
  have hdim : finrank K (LinearMap.ker W.mulVecLin) =
      finrank K
        (LinearMap.ker (W.submatrix id (Subtype.val : {l // l ≠ j} → n)).mulVecLin) := by
    rw [hker]
    exact (Submodule.equivMapOfInjective e he_inj _).finrank_eq.symm
  have h1 := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (W.submatrix id (Subtype.val : {l // l ≠ j} → n)).mulVecLin
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h1 h2
  have hc : Fintype.card {l // l ≠ j} = Fintype.card n - 1 := by
    rw [Fintype.card_subtype_compl (fun l => l = j), Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨j⟩
  omega

/-- **Rank drop, in the form used in UC §5, Lemma 3.** Let `B` be `W` with
column `j` deleted. If `y ᵥ* B = 0` and `y ᵥ* W ≠ 0`, then
`rank W = rank B + 1`.

Supports UC §5, Lemma 3: "some elementary y has yB = 0 and yW ≠ 0, so yW is
a nonzero multiple of e_{n′+1}. Then e_{n′+1} is in the row space of W, so
rank B = rank W − 1". -/
theorem rank_eq_rank_deleted_col_add_one_of_vecMul (W : Matrix m n K) (y : m → K) {j : n}
    (hB : y ᵥ* (W.submatrix id (Subtype.val : {l // l ≠ j} → n)) = 0)
    (hW : y ᵥ* W ≠ 0) :
    W.rank = (W.submatrix id (Subtype.val : {l // l ≠ j} → n)).rank + 1 := by
  have hoff : ∀ l, l ≠ j → (y ᵥ* W) l = 0 := fun l hl => congrFun hB ⟨l, hl⟩
  have hc : (y ᵥ* W) j ≠ 0 := by
    intro h
    apply hW
    funext l
    by_cases hl : l = j
    · rw [hl, h]
      rfl
    · exact hoff l hl
  refine rank_eq_rank_deleted_col_add_one W (((y ᵥ* W) j)⁻¹ • y) ?_
  rw [smul_vecMul]
  funext l
  by_cases hl : l = j
  · rw [hl, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc, Pi.single_eq_same]
  · rw [Pi.smul_apply, hoff l hl, smul_zero, Pi.single_eq_of_ne hl]

/-- **Lemma 3 of UC, the deterministic chain.** Let `B` be `W` with column
`j` deleted and `B′` be `B` with row `i` deleted. If `y ᵥ* B = 0`,
`y ᵥ* W ≠ 0` and `y i ≠ 0`, then `rank W = rank B′ + 1`.

Supports UC §5, Lemma 3: "so rank B = rank W − 1 ≤ m − d − 1. Delete from B
one row in the support of y; the remaining (m−1) × n′ matrix B′ has the same
rank as B". -/
theorem rank_eq_rank_deleted_row_col_add_one [DecidableEq m] (W : Matrix m n K)
    (y : m → K) {j : n} {i : m}
    (hB : y ᵥ* (W.submatrix id (Subtype.val : {l // l ≠ j} → n)) = 0)
    (hW : y ᵥ* W ≠ 0) (hi : y i ≠ 0) :
    W.rank =
      ((W.submatrix id (Subtype.val : {l // l ≠ j} → n)).submatrix
        (Subtype.val : {k // k ≠ i} → m) id).rank + 1 := by
  rw [deleted_row_rank_eq _ y hB hi]
  exact rank_eq_rank_deleted_col_add_one_of_vecMul W y hB hW

end RankDrop

end UniformCorank
