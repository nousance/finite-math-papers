module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Review.LawBlocksProof.Evaluate

@[expose] public section

/-! Paper 2, Section 21: the number `B_k(m,n)` as an expected number of labelled patterns, and the examples that
follow Theorem 21.1. The proofs are in the modules of `LawBlocksProof`. This file does not import the
statement file. -/

noncomputable section
namespace FiniteMath.Verification.LawBlocks
open Finset Matrix
open scoped Classical

/-- The probability of an event for a matrix of independent letters of law `w`. -/
def prob {ι : Type} [Fintype ι] {m n : ℕ} (w : ι → ℝ) (E : Matrix (Fin m) (Fin n) ι → Prop) : ℝ :=
  ∑ X, if E X then ∏ i, ∏ j, w (X i j) else 0

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The law extended by zero to the whole field. -/
def mass (a : ι → F) (w : ι → ℝ) (y : F) : ℝ := ∑ i, if a i = y then w i else 0

/-- The set of all ratios of two nonzero letters. -/
def ratios (a : ι → F) : Finset F :=
  ((univ : Finset (ι × ι)).filter (fun p => a p.1 ≠ 0 ∧ a p.2 ≠ 0)).image (fun p => a p.1 / a p.2)

/-- The number `D_j(g)`, the probability that `j` letters are the multiples by `g` of one further letter. -/
def D (a : ι → F) (w : ι → ℝ) {j : ℕ} (g : Fin j → ratios a) : ℝ :=
  ∑ x, w x * ∏ i, mass a w ((g i : F) * a x)

/-- The number `W_j` for rows of length `n`. -/
def W (a : ι → F) (w : ι → ℝ) (n j : ℕ) : ℝ := ∑ g : Fin j → ratios a, D a w g ^ n

/-- The number `Z`, the probability that a row of length `n` vanishes. -/
def Z (a : ι → F) (w : ι → ℝ) (n : ℕ) : ℝ := mass a w 0 ^ n

/-- The number `B_k(m,n)`. The sum runs over the numbers `z` of zero rows and `l j` of blocks of size `j+2`, where
`j` runs from `0` to `k-1`, with total loss `k`. The size of a block is one more than its loss, which is `j+1`
here. -/
def B (a : ι → F) (w : ι → ℝ) (k m n : ℕ) : ℝ :=
  ∑ z ∈ range (k+1), ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
    if z + ∑ j, (j.val+1) * l j = k then
      (m.descFactorial (z + ∑ j, (j.val+2) * l j) : ℝ) /
        (z.factorial * ∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) *
        Z a w n ^ z * ∏ j, W a w n (j.val+1) ^ l j
    else 0

/-- What a labelled pattern says about one row. -/
inductive Role (a : ι → F) (m : ℕ)
  /-- The row is an anchor or belongs to no block. -/
  | free
  /-- The row vanishes. -/
  | zero
  /-- The row is the multiple by `g` of the row `r`, the anchor of its block. -/
  | copy (r : Fin m) (g : ratios a)

/-- The labelled patterns of total loss `k` on `m` rows. The anchor of a block is its first row. So a block of size
`j+1` has `j` copies, and the loss is the number of rows that are not free. -/
structure Pattern (a : ι → F) (m k : ℕ) where
  role : Fin m → Role a m
  anchor : ∀ i r g, role i = .copy r g → r < i ∧ role r = .free
  loss : #{i | role i ≠ .free} = k

variable {a : ι → F} {m n k : ℕ}

/-- A table satisfies a pattern on its rows. -/
def Pattern.Holds (p : Pattern a m k) (X : Matrix (Fin m) (Fin n) ι) : Prop :=
  ∀ i j, match p.role i with
    | .free => True
    | .zero => a (X i j) = 0
    | .copy r g => a (X i j) = (g : F) * a (X r j)

/-- There are finitely many patterns. -/
instance : Finite (Pattern a m k) := by
  have : Finite (Role a m) := Finite.of_injective
    (fun r : Role a m => (match r with
      | .free => none
      | .zero => some none
      | .copy r g => some (some (r, g)) : Option (Option (Fin m × ratios a))))
    (by rintro (_|_|_) (_|_|_) h <;> simp_all)
  exact Finite.of_injective Pattern.role (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)

instance : Fintype (Pattern a m k) := Fintype.ofFinite _

/-- A role as a mark in the proof modules. -/
def Role.toMark : Role a m → JSS.Proper.Mark (Fin m) (JSS.Moving.ratios a)
  | .free => none
  | .zero => some none
  | .copy r g => some (some (r, g))

def Role.ofMark : JSS.Proper.Mark (Fin m) (JSS.Moving.ratios a) → Role a m
  | none => .free
  | some none => .zero
  | some (some (r, g)) => .copy r g

theorem toMark_ofMark (x : JSS.Proper.Mark (Fin m) (JSS.Moving.ratios a)) :
    (Role.ofMark x : Role a m).toMark = x := by rcases x with _ | _ | ⟨_,_⟩ <;> rfl
theorem ofMark_toMark (x : Role a m) : Role.ofMark x.toMark = x := by cases x <;> rfl

/-- The patterns of the statement are those of the proof modules. -/
def patternEquiv (a : ι → F) (m k : ℕ) : Pattern a m k ≃ JSS.Proper.PatternSet a m k where
  toFun p := ⟨fun i => (p.role i).toMark, JSS.Proper.mem_patterns.mpr ⟨⟨fun i h => (h (mem_univ i)).elim,
    fun i r g h => by
      have h1 : p.role i = .copy r g := (ofMark_toMark (p.role i)).symm.trans (congrArg Role.ofMark h)
      obtain ⟨h2,h3⟩ := p.anchor i r g h1
      exact ⟨mem_univ _,h2,congrArg Role.toMark h3⟩⟩, by
      refine Eq.trans ?_ p.loss
      congr 1
      ext i
      rw [JSS.Proper.mem_marked]
      simp only [mem_filter,mem_univ,true_and]
      cases p.role i <;> simp [Role.toMark]⟩⟩
  invFun f := ⟨fun i => Role.ofMark (f.val i), fun i r g h => by
      have h1 : f.val i = some (some (r,g)) := (toMark_ofMark (f.val i)).symm.trans (congrArg Role.toMark h)
      obtain ⟨_,h2,h3⟩ := (JSS.Proper.mem_patterns.mp f.property).1.2 i r g h1
      exact ⟨h2,congrArg Role.ofMark h3⟩, by
      refine Eq.trans ?_ (JSS.Proper.mem_patterns.mp f.property).2
      congr 1
      ext i
      rw [JSS.Proper.mem_marked]
      simp only [mem_filter,mem_univ,true_and]
      rcases f.val i with _ | _ | ⟨_,_⟩ <;> simp [Role.ofMark]⟩
  left_inv p := by
    rcases p with ⟨r,_,_⟩
    simp only [ofMark_toMark]
  right_inv f := Subtype.ext (funext fun i => toMark_ofMark (f.val i))

theorem holds_iff (p : Pattern a m k) (X : Matrix (Fin m) (Fin n) ι) :
    p.Holds X ↔ JSS.Proper.Hit (patternEquiv a m k p).val X := by
  unfold Pattern.Holds JSS.Proper.Hit JSS.Proper.Sat
  rw [forall_comm]
  refine forall_congr' fun j => forall_congr' fun i => ?_
  change _ ↔ ((p.role i).toMark = some none → _) ∧ ∀ r g, (p.role i).toMark = some (some (r,g)) → _
  cases p.role i with
  | free => simp [Role.toMark]
  | zero => simp [Role.toMark]
  | copy r g =>
    simp only [Role.toMark,Option.some.injEq,reduceCtorEq,false_implies,true_and,Prod.mk.injEq]
    constructor
    · intro h _ _ e; cases e; exact h
    · intro h; exact h r g rfl

/-- The number `B_k(m,n)` is the expected number of labelled patterns. -/
theorem expected_number (a : ι → F) (w : ι → ℝ) (hs : ∑ i, w i = 1) (k m n : ℕ) :
    B a w k m n = ∑ p : Pattern a m k, prob w (fun X : Matrix (Fin m) (Fin n) ι => p.Holds X) := by
  have h (p : Pattern a m k) : prob w (fun Y : Matrix (Fin m) (Fin n) ι => p.Holds Y) =
      JSS.Sparse.mass w (fun Y : Matrix (Fin m) (Fin n) ι =>
        JSS.Proper.Hit (patternEquiv a m k p).val Y) := by
    unfold prob
    simp_rw [holds_iff]
    rfl
  simp_rw [h]
  rw [(patternEquiv a m k).sum_comp (fun f => JSS.Sparse.mass w (fun Y : Matrix (Fin m) (Fin n) ι =>
        JSS.Proper.Hit f.val Y)),JSS.Proper.expected_eq hs]
  exact (JSS.Proper.expected_explicit a w k m n).symm

theorem one_dimension (a : ι → F) (w : ι → ℝ) (m n : ℕ) :
    B a w 1 m n = m * Z a w n + m.choose 2 * W a w n 1 :=
  (JSS.Proper.expected_explicit a w 1 m n).symm.trans (JSS.Blocks.expected_one a w m n)

theorem two_dimensions (a : ι → F) (w : ι → ℝ) (m n : ℕ) :
    B a w 2 m n = m.choose 2 * Z a w n^2 + 3 * m.choose 3 * Z a w n * W a w n 1 + m.choose 3 * W a w n 2 +
      3 * m.choose 4 * W a w n 1^2 :=
  (JSS.Proper.expected_explicit a w 2 m n).symm.trans (JSS.Blocks.expected_two a w m n)

/-- For fair bits the coefficient of `2^{-nk}` is a Stirling number of the second kind. -/
theorem fair_bits (k m n : ℕ) : B (![0,1] : Fin 2 → F) (fun _ => 1/2) k m n =
    Nat.stirlingSecond (m+1) (m+1-k) * (1/2:ℝ)^(n*k) := by
  rw [pow_mul]
  exact (JSS.Proper.expected_explicit (![0,1] : Fin 2 → F) (fun _ => 1/2) k m n).symm.trans
    (JSS.Blocks.expected_bits k m n)

/-- For fair signs the coefficient is `2^k S(m,m-k)`. -/
theorem fair_signs [Algebra ℚ F] (k m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    B (![1,-1] : Fin 2 → F) (fun _ => 1/2) k m n = 2^k * Nat.stirlingSecond m (m-k) * (1/2:ℝ)^(n*k) := by
  have : CharZero F := algebraRat.charZero F
  rw [pow_mul]
  exact (JSS.Proper.expected_explicit (![1,-1] : Fin 2 → F) (fun _ => 1/2) k m n).symm.trans
    (JSS.Blocks.expected_signs two_ne_zero k hm hn)

/-- For the coin with heads probability `3/4`, where heads is the letter `1`, the ratio of the last term of `B_2` to
the triple term. -/
theorem biased_coin (m n : ℕ) (hm : 4 ≤ m) :
    (3 * m.choose 4 * W (![0,1] : Fin 2 → F) ![1/4,3/4] n 1^2) / (m.choose 3 * W (![0,1] : Fin 2 → F) ![1/4,3/4] n 2) =
      3 * ((m:ℝ) - 3) / 4 * (25/28)^n := by
  have h1 : W (![0,1] : Fin 2 → F) ![1/4,3/4] n 1 = (5/8:ℝ)^n := (JSS.Blocks.coin_blocks n).1
  have h2 : W (![0,1] : Fin 2 → F) ![1/4,3/4] n 2 = (7/16:ℝ)^n := (JSS.Blocks.coin_blocks n).2
  have h3 : (m.choose 4 : ℝ) * 4 = m.choose 3 * ((m:ℝ) - 3) := by
    have := Nat.choose_succ_right_eq m 3
    have h : ((m.choose (3+1) * (3+1) : ℕ) : ℝ) = ((m.choose 3 * (m-3) : ℕ) : ℝ) := by rw [this]
    push_cast [Nat.cast_sub (by omega : 3 ≤ m)] at h
    norm_num at h
    exact h
  have h4 : (0:ℝ) < m.choose 3 := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ m)
  have h5 : ((5/8:ℝ)^n)^2 = (25/28)^n * (7/16)^n := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
    norm_num
  rw [h1,h2,h5]
  have h6 : (0:ℝ) < (7/16)^n := by positivity
  rw [div_eq_iff (mul_pos h4 h6).ne']
  linear_combination (3/4 * (25/28:ℝ)^n * (7/16)^n) * h3

theorem biased_coin_sizes : (1:ℝ) < 3 * (20 - 3) / 4 * (25/28)^21 ∧ 3 * (20 - 3) / 4 * (25/28:ℝ)^120 < 0.00002 := by
  constructor <;> norm_num

end FiniteMath.Verification.LawBlocks
