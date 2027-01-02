module

public import Review.UniformCorank.BitsSigns
public import Review.UniformCorank.SignScaling
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Bits and signs: the exact counting identity

`docs/review-deliverables/2026-12-17/uniform-corank-target/proof.md`, §8,
**Corollary (fair bits)**: "If B_n has independent uniform entries in {0,1},
then P(corank B_n ≥ k) = P(corank M_{n+1} ≥ k) exactly."

Model. A sign matrix is a Boolean matrix `S : ι → κ → Bool` read through
`signMatrix S`, the rational matrix with entry `1` where `S i j = true` and
`-1` where `S i j = false`. A bit matrix is a Boolean matrix `B` read through
`bitMatrix B`, with entry `1` for `true` and `0` for `false`. Ranks are ranks
over `ℚ`. "Uniform" is modelled by counting: the probability of a set of
`n × n` Boolean matrices is its cardinality divided by `2 ^ (n ^ 2)`.

Main statements.

* `signsEquiv n`: every sign matrix of side `n + 1` is obtained in exactly
  one way from row signs `ρ : Fin (n + 1) → Bool`, column signs
  `γ : Fin n → Bool` and a bit matrix `B` of side `n`.
* `rank_signMatrix_assembleSigns`: along that bijection,
  `rank (signMatrix S) = rank (bitMatrix B) + 1`.
* `card_signMatrix_rank_le`: for all `n` and `r`,
  `#{S | rank S ≤ r + 1} = 2 ^ (2 n + 1) * #{B | rank B ≤ r}`.
* `card_signMatrix_corank_ge`: for all `n` and `k`,
  `#{S | rank S + k ≤ n + 1} = 2 ^ (2 n + 1) * #{B | rank B + k ≤ n}`;
  `card_signMatrix_corank_ge_sub` is the same with `k ≤ n + 1 − rank S` and
  `k ≤ n − rank B`.
* `sign_corank_prob_eq_bit_corank_prob`: the same as an equality of
  probabilities in `ℚ`.
-/

namespace UniformCorank

open Matrix

/-- The rational sign of a Boolean: `true ↦ 1`, `false ↦ −1`. -/
def signOf (b : Bool) : ℚ := if b then 1 else -1

/-- The rational bit of a Boolean: `true ↦ 1`, `false ↦ 0`. -/
def bitOf (b : Bool) : ℚ := if b then 1 else 0

@[simp] theorem signOf_true : signOf true = 1 := rfl

@[simp] theorem signOf_false : signOf false = -1 := rfl

@[simp] theorem bitOf_true : bitOf true = 1 := rfl

@[simp] theorem bitOf_false : bitOf false = 0 := rfl

theorem signOf_ne_zero (b : Bool) : signOf b ≠ 0 := by
  cases b <;> simp

theorem signOf_eq_one_or (b : Bool) : signOf b = 1 ∨ signOf b = -1 := by
  cases b <;> simp

/-- Multiplication of signs is Boolean equality (`true` is `+1`). -/
theorem signOf_beq (a b : Bool) : signOf (a == b) = signOf a * signOf b := by
  cases a <;> cases b <;> simp

/-- `1 − 2 · bit = sign` of the negated Boolean: the entry formula of
`bitsToSigns`. -/
theorem signOf_not (b : Bool) : signOf (!b) = 1 - 2 * bitOf b := by
  cases b <;> norm_num

/-- The rational `±1` matrix of a Boolean matrix. -/
def signMatrix {ι κ : Type*} (S : ι → κ → Bool) : Matrix ι κ ℚ :=
  Matrix.of fun i j => signOf (S i j)

/-- The rational `0/1` matrix of a Boolean matrix. -/
def bitMatrix {ι κ : Type*} (B : ι → κ → Bool) : Matrix ι κ ℚ :=
  Matrix.of fun i j => bitOf (B i j)

@[simp] theorem signMatrix_apply {ι κ : Type*} (S : ι → κ → Bool) (i : ι) (j : κ) :
    signMatrix S i j = signOf (S i j) := rfl

@[simp] theorem bitMatrix_apply {ι κ : Type*} (B : ι → κ → Bool) (i : ι) (j : κ) :
    bitMatrix B i j = bitOf (B i j) := rfl

variable {n : ℕ}

/-- The normalised Boolean sign matrix of a bit matrix: first row and first
column `true` (that is `+1`), and entry `!B i j` at `(i+1, j+1)`. Its
`signMatrix` is `bitsToSigns (bitMatrix B)`. -/
def normalSigns (B : Fin n → Fin n → Bool) : Fin (n + 1) → Fin (n + 1) → Bool :=
  fun i j => Fin.cases true (fun i' => Fin.cases true (fun j' => !B i' j') j) i

@[simp] theorem normalSigns_zero_left (B : Fin n → Fin n → Bool) (j : Fin (n + 1)) :
    normalSigns B 0 j = true := rfl

@[simp] theorem normalSigns_zero_right (B : Fin n → Fin n → Bool) (i : Fin (n + 1)) :
    normalSigns B i 0 = true := by
  cases i using Fin.cases <;> rfl

@[simp] theorem normalSigns_succ_succ (B : Fin n → Fin n → Bool) (i j : Fin n) :
    normalSigns B i.succ j.succ = !B i j := rfl

/-- The normalised sign matrix is the bordered matrix of `BitsSigns.lean`. -/
theorem signMatrix_normalSigns (B : Fin n → Fin n → Bool) :
    signMatrix (normalSigns B) = bitsToSigns (bitMatrix B) := by
  ext i j
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [signOf_not]

/-- The sign matrix with row signs `ρ`, column signs `(+1, γ)` and normalised
part `normalSigns B`: entry `(i, j)` is the product of the sign `ρ i`, the
entry of `normalSigns B` and the sign of column `j`, where column `0` has
sign `+1`. Products of signs are Boolean equalities. -/
def assembleSigns (ρ : Fin (n + 1) → Bool) (γ : Fin n → Bool) (B : Fin n → Fin n → Bool) :
    Fin (n + 1) → Fin (n + 1) → Bool :=
  fun i j => (ρ i == normalSigns B i j) == (Fin.cons true γ : Fin (n + 1) → Bool) j

/-- The rational matrix of `assembleSigns ρ γ B` is `bitsToSigns (bitMatrix B)`
with row `i` multiplied by the sign `ρ i` and column `j` by the sign of
`(true, γ) j`. -/
theorem signMatrix_assembleSigns (ρ : Fin (n + 1) → Bool) (γ : Fin n → Bool)
    (B : Fin n → Fin n → Bool) :
    signMatrix (assembleSigns ρ γ B) =
      Matrix.of fun i j => signOf (ρ i) * bitsToSigns (bitMatrix B) i j *
        signOf ((Fin.cons true γ : Fin (n + 1) → Bool) j) := by
  ext i j
  rw [← signMatrix_normalSigns]
  simp [assembleSigns, signOf_beq]

/-- **B, rank along the bijection.** The sign matrix assembled from row signs
`ρ`, column signs `γ` and the bit matrix `B` has rank `rank (bitMatrix B) + 1`
over `ℚ`.

Supports proof.md §8, Corollary (fair bits). -/
theorem rank_signMatrix_assembleSigns (ρ : Fin (n + 1) → Bool) (γ : Fin n → Bool)
    (B : Fin n → Fin n → Bool) :
    (signMatrix (assembleSigns ρ γ B)).rank = (bitMatrix B).rank + 1 := by
  rw [signMatrix_assembleSigns, rank_scale_rows_cols _ _ _ (fun i => signOf_ne_zero _)
    (fun j => signOf_ne_zero _), rank_bitsToSigns_rat]

/-- **B, the bijection.** Sign matrices of side `n + 1` correspond to triples
(row signs, column signs of the last `n` columns, bit matrix of side `n`).
The inverse reads `ρ i = S i 0`, `γ j = S 0 (j+1) · S 0 0` and
`B i j = [S (i+1) (j+1) ≠ S (i+1) 0 · S 0 (j+1) · S 0 0]`, where `·` is the
product of signs.

Supports proof.md §8, Corollary (fair bits): "multiply rows and columns of the
(n+1) × (n+1) sign matrix by signs so that the first row and column are all
+1; the rest stays uniform." -/
def signsEquiv (n : ℕ) :
    (Fin (n + 1) → Bool) × (Fin n → Bool) × (Fin n → Fin n → Bool) ≃
      (Fin (n + 1) → Fin (n + 1) → Bool) where
  toFun x := assembleSigns x.1 x.2.1 x.2.2
  invFun S :=
    (fun i => S i 0,
     fun j => S 0 j.succ == S 0 0,
     fun i j => !((S i.succ j.succ == (S 0 j.succ == S 0 0)) == S i.succ 0))
  left_inv := by
    rintro ⟨ρ, γ, B⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp [assembleSigns]
    · funext j
      simp only [assembleSigns, normalSigns_zero_left, normalSigns_zero_right, Fin.cons_zero,
        Fin.cons_succ]
      generalize ρ 0 = a
      generalize γ j = g
      revert a g
      decide
    · funext i j
      simp only [assembleSigns, normalSigns_zero_left, normalSigns_zero_right,
        normalSigns_succ_succ, Fin.cons_zero, Fin.cons_succ]
      generalize ρ i.succ = a
      generalize ρ 0 = r0
      generalize γ j = g
      generalize B i j = b
      revert a r0 g b
      decide
  right_inv := by
    intro S
    funext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [assembleSigns]
      | succ j =>
        simp only [assembleSigns, normalSigns_zero_left, Fin.cons_succ]
        generalize S 0 j.succ = t
        generalize S 0 0 = s
        revert s t
        decide
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [assembleSigns]
      | succ j =>
        simp only [assembleSigns, normalSigns_succ_succ, Fin.cons_succ]
        generalize S i.succ j.succ = s
        generalize S 0 j.succ = t
        generalize S 0 0 = z
        generalize S i.succ 0 = a
        revert s t z a
        decide

@[simp] theorem signsEquiv_apply (n : ℕ)
    (x : (Fin (n + 1) → Bool) × (Fin n → Bool) × (Fin n → Fin n → Bool)) :
    signsEquiv n x = assembleSigns x.1 x.2.1 x.2.2 := rfl

/-- **B, general predicate.** For every decidable property `P` of the rank,
the number of sign matrices `S` of side `n + 1` with `P (rank S)` is
`2 ^ (2 n + 1)` times the number of bit matrices `B` of side `n` with
`P (rank B + 1)`. -/
theorem card_signMatrix_rank_pred (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        P (signMatrix S).rank).card =
      2 ^ (2 * n + 1) *
        (Finset.univ.filter fun B : Fin n → Fin n → Bool => P ((bitMatrix B).rank + 1)).card := by
  have h : ((Finset.univ : Finset (Fin (n + 1) → Bool)) ×ˢ (Finset.univ : Finset (Fin n → Bool)) ×ˢ
        (Finset.univ.filter fun B : Fin n → Fin n → Bool => P ((bitMatrix B).rank + 1))).card =
      (Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        P (signMatrix S).rank).card := by
    refine Finset.card_equiv (signsEquiv n) ?_
    rintro ⟨ρ, γ, B⟩
    simp [rank_signMatrix_assembleSigns]
  rw [← h, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- **B, main theorem (rank form).** For every `n` and every threshold `r`,
the number of sign matrices of side `n + 1` of rank at most `r + 1` is
`2 ^ (2 n + 1)` times the number of bit matrices of side `n` of rank at most
`r`. Ranks are over `ℚ`.

Supports proof.md §8, Corollary (fair bits). -/
theorem card_signMatrix_rank_le (n r : ℕ) :
    (Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        (signMatrix S).rank ≤ r + 1).card =
      2 ^ (2 * n + 1) *
        (Finset.univ.filter fun B : Fin n → Fin n → Bool => (bitMatrix B).rank ≤ r).card := by
  rw [card_signMatrix_rank_pred n (fun t => t ≤ r + 1)]
  simp only [Nat.add_le_add_iff_right]

/-- **B, exact rank.** The number of sign matrices of side `n + 1` of rank
exactly `r + 1` is `2 ^ (2 n + 1)` times the number of bit matrices of side
`n` of rank exactly `r`. -/
theorem card_signMatrix_rank_eq (n r : ℕ) :
    (Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        (signMatrix S).rank = r + 1).card =
      2 ^ (2 * n + 1) *
        (Finset.univ.filter fun B : Fin n → Fin n → Bool => (bitMatrix B).rank = r).card := by
  rw [card_signMatrix_rank_pred n (fun t => t = r + 1)]
  simp only [Nat.add_right_cancel_iff]

/-- **B, main theorem (corank form).** For every `n` and `k`, the number of
sign matrices of side `n + 1` with `rank + k ≤ n + 1` (corank at least `k`)
is `2 ^ (2 n + 1)` times the number of bit matrices of side `n` with
`rank + k ≤ n` (corank at least `k`). No truncated subtraction is used.

Supports proof.md §8, Corollary (fair bits): "P(corank B_n ≥ k) =
P(corank M_{n+1} ≥ k) exactly". -/
theorem card_signMatrix_corank_ge (n k : ℕ) :
    (Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        (signMatrix S).rank + k ≤ n + 1).card =
      2 ^ (2 * n + 1) *
        (Finset.univ.filter fun B : Fin n → Fin n → Bool =>
          (bitMatrix B).rank + k ≤ n).card := by
  rw [card_signMatrix_rank_pred n (fun t => t + k ≤ n + 1)]
  congr 2
  ext B
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- **B, corank form with truncated subtraction.** The same count with the
corank written as `n + 1 − rank` and `n − rank` in `ℕ`. Because
`rank ≤ side`, the truncated subtraction is the true corank, and this
statement is equivalent to `card_signMatrix_corank_ge`. -/
theorem card_signMatrix_corank_ge_sub (n k : ℕ) :
    (Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        k ≤ n + 1 - (signMatrix S).rank).card =
      2 ^ (2 * n + 1) *
        (Finset.univ.filter fun B : Fin n → Fin n → Bool =>
          k ≤ n - (bitMatrix B).rank).card := by
  have hS : (Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        k ≤ n + 1 - (signMatrix S).rank) =
      Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        (signMatrix S).rank + k ≤ n + 1 := by
    ext S
    have h := (signMatrix S).rank_le_height
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hB : (Finset.univ.filter fun B : Fin n → Fin n → Bool =>
        k ≤ n - (bitMatrix B).rank) =
      Finset.univ.filter fun B : Fin n → Fin n → Bool => (bitMatrix B).rank + k ≤ n := by
    ext B
    have h := (bitMatrix B).rank_le_height
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hS, hB, card_signMatrix_corank_ge]

/-- **B, probability form.** With the uniform law modelled by counting, the
probability that a sign matrix of side `n + 1` has corank at least `k` equals
the probability that a bit matrix of side `n` has corank at least `k`.

This is proof.md §8, Corollary (fair bits), first assertion:
"P(corank B_n ≥ k) = P(corank M_{n+1} ≥ k) exactly". -/
theorem sign_corank_prob_eq_bit_corank_prob (n k : ℕ) :
    ((Finset.univ.filter fun S : Fin (n + 1) → Fin (n + 1) → Bool =>
        (signMatrix S).rank + k ≤ n + 1).card : ℚ) / 2 ^ ((n + 1) ^ 2) =
      ((Finset.univ.filter fun B : Fin n → Fin n → Bool =>
        (bitMatrix B).rank + k ≤ n).card : ℚ) / 2 ^ (n ^ 2) := by
  rw [card_signMatrix_corank_ge n k]
  have h : (2 : ℚ) ^ ((n + 1) ^ 2) = 2 ^ (2 * n + 1) * 2 ^ (n ^ 2) := by
    rw [← pow_add]
    congr 1
    ring
  rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_left _ _ (by positivity)]

end UniformCorank
