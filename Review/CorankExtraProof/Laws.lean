module

public import Review.CorankExtraProof.Bits
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Sets of matrices and their Boolean arrays

The probabilities of the statement files are fractions of finite sets of real matrices. They
agree with the counts of Boolean arrays, for bits and for signs, and the border construction
compares the two.
-/

noncomputable section
namespace CorankExtra
open Finset Matrix
open scoped Classical

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def bits (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 0 ∨ A i j = 1}

def signs (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 1 ∨ A i j = -1}

variable {m n k : ℕ}

def prob (S : Set (Mat m n)) (E : Mat m n → Prop) : ℝ := ({A ∈ S | E A}.ncard : ℝ) / S.ncard

def exact (S : Set (Mat m n)) (k : ℕ) : ℝ := prob S fun A => A.rank + k = m

def tail (S : Set (Mat m n)) (k : ℕ) : ℝ := prob S fun A => A.rank + k ≤ m

theorem bits_event (m n : ℕ) (P : ℕ → Prop) :
    {A ∈ bits m n | P A.rank}.ncard = #(words m n P) := by
  have h : {A ∈ bits m n | P A.rank} = mat '' (words m n P : Set (Rows m n)) := by
    ext A
    constructor
    · rintro ⟨hA, hP⟩
      let x : Rows m n := fun i j => decide (A i j = 1)
      have e : mat x = A := by
        ext i j
        rcases hA i j with h | h <;> simp [mat, row, bit, x, h]
      exact ⟨x, mem_words.mpr (by rwa [e]), e⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i j => ?_, mem_words.mp hx⟩
      cases h : x i j <;> simp [mat, row, bit, h]
  rw [h, Set.ncard_image_of_injective _ mat_injective, Set.ncard_coe_finset]

theorem signs_event (m n : ℕ) (P : ℕ → Prop) :
    {A ∈ signs m n | P A.rank}.ncard = Nat.card (SignRectangle.Event ℝ m n P) :=
  (Nat.card_coe_set_eq _).symm

theorem bits_card (m n : ℕ) : (bits m n).ncard = 2 ^ (m*n) := by
  have h := bits_event m n fun _ => True
  have hw : words m n (fun _ => True) = univ := by simp [words]
  rwa [hw, card_rows, show {A ∈ bits m n | True} = bits m n by simp] at h

theorem signs_card (m n : ℕ) : (signs m n).ncard = 2 ^ (m*n) := by
  have h := signs_event m n fun _ => True
  have hw : SignRectangle.words ℝ m n (fun _ => True) = univ := by
    simp [SignRectangle.words]
  rwa [← SignRectangle.words_card, hw, SignRectangle.all_rows,
    show {A ∈ signs m n | True} = signs m n by simp] at h

theorem bits_prob (m n : ℕ) (P : ℕ → Prop) :
    prob (bits m n) (fun A => P A.rank) = (#(words m n P) : ℝ) / 2 ^ (m*n) := by
  rw [prob, bits_event, bits_card, Nat.cast_pow, Nat.cast_ofNat]

theorem signs_prob (m n : ℕ) (P : ℕ → Prop) :
    prob (signs m n) (fun A => P A.rank) = SignRectangle.fraction ℝ m n P := by
  rw [prob, signs_event, signs_card, Nat.cast_pow, Nat.cast_ofNat, SignRectangle.fraction]

theorem signs_exact (hk : k ≤ m) :
    exact (signs m n) k = SignRectangle.exactProbability ℝ m n k := by
  rw [exact, signs_prob m n fun r => r + k = m, SignRectangle.exactProbability]
  congr 1
  funext r
  exact propext (by omega)

theorem signs_tail (hk : k ≤ m) :
    tail (signs m n) k = SignRectangle.probability ℝ m n k := by
  rw [tail, signs_prob m n fun r => r + k ≤ m, SignRectangle.probability]
  congr 1
  funext r
  exact propext (by omega)

theorem bits_square (n k : ℕ) : tail (bits n n) k = Sparse.tail ℝ n k := by
  rw [tail, bits_prob n n fun r => r + k ≤ n]
  have h : (fun W : SignRank.Square n => k ≤ n - (SignRank.bits ℝ W).rank) =
      fun W : Rows n n => (mat W).rank + k ≤ n := by
    funext W
    change (k ≤ n - (mat W).rank) = _
    have := (mat W).rank_le_height
    exact propext (by omega)
  rw [Sparse.tail, h, Sparse.prob, SignRank.proportion, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← card_univ, card_rows, Nat.cast_pow, Nat.cast_ofNat, words]
  congr!

theorem bits_exact_le (m n k : ℕ) : exact (bits m n) k ≤ tail (bits m n) k := by
  rw [exact, tail, bits_prob m n fun r => r + k = m, bits_prob m n fun r => r + k ≤ m]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card fun x hx => mem_words.mpr (mem_words.mp hx).le

theorem bits_exact_lower (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    (2 : ℝ) ^ (-(n : ℝ)*k) ≤ exact (bits m n) k := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (exact_count hk hkm hmn)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [exact, bits_prob m n fun r => r + k = m]
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity))
  have he : m*n = (m-k)*n + n*k := by
    rw [mul_comm n k, ← Nat.add_mul, Nat.sub_add_cancel hkm]
  rw [he, pow_add, neg_mul, Real.rpow_neg (by norm_num), ← Nat.cast_mul, Real.rpow_natCast]
  exact le_of_eq (by field_simp)

theorem bits_square_upper (k : ℕ) (hmn : m ≤ n) :
    tail (bits m n) k ≤ tail (bits n n) k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h := Nat.cast_le (α := ℝ) |>.mpr (append_count m l (m+l) k)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [tail, tail, bits_prob m (m+l) fun r => r + k ≤ m, bits_prob (m+l) (m+l) fun r => r + k ≤ m+l]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity))
  rw [Nat.add_mul, pow_add, mul_div_mul_right _ _ (by positivity)]

theorem border_rank {A : Mat (n+1) (n+1)} (hA : A ∈ signs (n+1) (n+1)) :
    let B : Mat n n := Matrix.of fun i j =>
      (1 - A 0 0 * A 0 j.succ * A i.succ 0 * A i.succ j.succ) / 2
    B ∈ bits n n ∧ A.rank = B.rank + 1 := by
  have h := SignRank.signed_matrix (two_ne_zero : (2 : ℝ) ≠ 0) A hA
  have e : SignRank.binaryInterior A = Matrix.of fun i j =>
      (1 - A 0 0 * A 0 j.succ * A i.succ 0 * A i.succ j.succ) / 2 := by
    ext i j
    simp only [SignRank.binaryInterior, Matrix.of_apply]
    ring
  rwa [e] at h

theorem border_count (n : ℕ) (P : ℕ → Prop) :
    {A ∈ signs (n+1) (n+1) | P A.rank}.ncard =
      2 ^ (2*n+1) * {B ∈ bits n n | P (B.rank + 1)}.ncard := by
  rw [bits_event n n fun r => P (r + 1), signs_event, ← SignRectangle.words_card, mul_comm]
  have h := SignRank.count_ranks (two_ne_zero : (2 : ℝ) ≠ 0) n P
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype] at h
  exact h

theorem border_law (n : ℕ) (P : ℕ → Prop) :
    prob (signs (n+1) (n+1)) (fun A => P A.rank) =
      prob (bits n n) (fun B => P (B.rank + 1)) := by
  rw [prob, prob, border_count, signs_card, bits_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, show (n+1)*(n+1) = 2*n+1 + n*n by ring,
    pow_add (2 : ℝ) (2*n+1), mul_div_mul_left _ _ (by positivity)]

theorem border (n k : ℕ) :
    exact (signs (n+1) (n+1)) k = exact (bits n n) k ∧
    tail (signs (n+1) (n+1)) k = tail (bits n n) k := by
  constructor
  · rw [exact, exact, border_law n fun r => r + k = n + 1]
    congr 1
    funext B
    exact propext (by omega)
  · rw [tail, tail, border_law n fun r => r + k ≤ n + 1]
    congr 1
    funext B
    exact propext (by omega)

end CorankExtra
