module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.CorankLowProof.Final
public import Review.CorankLowProof.Border

@[expose] public section

/-! # What low rank looks like

The number of sign matrices of a small rank `r`. A type identifies a row, or a column, with its
negative. Apart from the matrices with only `r` row types or only `r` column types, two families
account for almost all matrices of rank `r`. All counts are divided by `2 ^ (m + n)`. -/

noncomputable section
namespace FiniteMath.Verification.CorankLow

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def bits (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 0 ∨ A i j = 1}

def signs (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 1 ∨ A i j = -1}

variable {m n : ℕ}

/-- The number of rows up to sign. -/
def rowTypes (A : Mat m n) : ℕ := (Set.range fun i => ({A.row i, -A.row i} : Set (Fin n → ℝ))).ncard

/-- The number of columns up to sign. -/
def colTypes (A : Mat m n) : ℕ := rowTypes A.transpose

/-- The number of sign matrices with the property `E`, divided by `2 ^ (m + n)`. -/
def count (m n : ℕ) (E : Mat m n → Prop) : ℝ := ({A ∈ signs m n | E A}.ncard : ℝ) / 2 ^ (m + n)

/-- The probability of `E` for a matrix of independent fair bits. -/
def bitProb (m n : ℕ) (E : Mat m n → Prop) : ℝ :=
  ({A ∈ bits m n | E A}.ncard : ℝ) / (bits m n).ncard

/-- `2 ^ (r - 1)`. With `U = U r` the text writes `B = U / 2` and `D = 3 * U / 4`. -/
def U (r : ℕ) : ℝ := 2 ^ (r - 1)

/-- Copies: `x` rows of `r` types and `y` columns. -/
def F (r x y : ℕ) : ℝ := 1 / 2 ^ r * Nat.stirlingSecond x r * U r ^ y

/-- Opposite pairs: `2 * (r - 1)` row types. -/
def J (r x y : ℕ) : ℝ :=
  ((2 * (r - 1)).factorial * Nat.stirlingSecond x (2 * (r - 1)) : ℝ) / (2 ^ r * (r - 1).factorial) *
    ((U r / 2 + 1) ^ y - (U r / 2) ^ y)

/-- Four rows: `r + 1` row types, of which four satisfy a relation. -/
def H (r x y : ℕ) : ℝ :=
  (8 * (r + 1).choose 4 * Nat.stirlingSecond x (r + 1) : ℝ) / 2 ^ (r + 1) * (3 * U r / 4) ^ y

/-- Both orientations of the copies. -/
def copies (r m n : ℕ) : ℝ := F r m n + F r n m

/-- Both orientations of the other two families. -/
def rest (r m n : ℕ) : ℝ := (J r m n + J r n m) + (H r m n + H r n m)

/-- The relative error. -/
def δ (r m : ℕ) : ℝ := Real.exp (-(m / (32 * r) : ℝ))

/-- Real matrices and Boolean arrays. -/
private theorem count_eq (m n : ℕ) (E : Mat m n → Prop) (P : _root_.CorankLow.Rows m n → Prop)
    [DecidablePred P] (h : ∀ x, E (_root_.CorankLow.mat x) ↔ P x) :
    count m n E = _root_.CorankLow.cnt (Finset.univ.filter P) := by
  unfold count _root_.CorankLow.cnt
  congr 2
  have e : {A ∈ signs m n | E A} = _root_.CorankLow.mat '' (Finset.univ.filter P : Set (_root_.CorankLow.Rows m n)) := by
    ext A
    constructor
    · rintro ⟨hA, hE⟩
      let x : _root_.CorankLow.Rows m n := fun i j => _root_.CorankLow.bitOf (A i j)
      have hx : _root_.CorankLow.mat x = A := by
        ext i j; exact _root_.CorankLow.sg_bitOf (hA i j)
      exact ⟨x, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (h x).1 (hx ▸ hE)⟩), hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_root_.CorankLow.mat_signs x, (h x).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2⟩
  rw [e, Set.ncard_image_of_injective _ _root_.CorankLow.mat_inj, Set.ncard_coe_finset]

private theorem bit_eq (hm : 1 ≤ m) (hn : 1 ≤ n) (Q : ℕ → Prop) (R : ℕ → Prop) [DecidablePred R]
    (h : ∀ ρ, R (ρ + 1) ↔ Q ρ) :
    bitProb (m - 1) (n - 1) (fun A => Q A.rank) = 2 ^ (m + n) / 2 ^ (m * n) *
      _root_.CorankLow.cnt (Finset.univ.filter fun x : _root_.CorankLow.Rows m n =>
        R (_root_.CorankLow.mat x).rank) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change bitProb m n (fun A => Q A.rank) = _
  have a := CorankExtra.bits_event m n Q
  have b := CorankExtra.bits_card m n
  have c := _root_.CorankLow.border_card m n R
  have q : (fun ρ => R (ρ + 1)) = Q := funext fun ρ => propext (h ρ)
  rw [q] at c
  have c' : ((Finset.univ.filter fun x : _root_.CorankLow.Rows (m+1) (n+1) =>
      R (_root_.CorankLow.mat x).rank).card : ℝ) = (CorankExtra.words m n Q).card * 2 ^ (m + n + 1) := by
    have c := congrArg (Nat.cast (R := ℝ)) c
    push_cast at c
    rw [← c]
    congr!
  change ({A ∈ CorankExtra.bits m n | Q A.rank}.ncard : ℝ) / (CorankExtra.bits m n).ncard = _
  rw [a, b]
  unfold _root_.CorankLow.cnt
  rw [c']
  push_cast
  have e : (2:ℝ) ^ ((m+1) * (n+1)) = 2 ^ (m * n) * 2 ^ (m + n + 1) := by
    rw [← pow_add]; congr 1; ring
  rw [e]
  field_simp

/-- The counts at rank `r`. `Nat.clog 2 (2 * r)` is the logarithm of `2 * r` rounded up. -/
theorem second_count {r m n : ℕ} (hr : 16 ≤ r) (hmn : m ≤ n)
    (hm : 512 * r ^ 2 * Nat.clog 2 (2 * r) ≤ m) :
    |count m n (fun A => A.rank = r ∧ r < rowTypes A ∧ r < colTypes A) - rest r m n| ≤
      δ r m * rest r m n ∧
    |count m n (fun A => A.rank = r) - (copies r m n + rest r m n)| ≤ δ r m * rest r m n ∧
    |count m n (fun A => A.rank ≤ r) - (copies r m n + rest r m n)| ≤ δ r m * rest r m n ∧
    rest r m n ≤ Real.exp (-(m / (4 * r) : ℝ)) * copies r m n := by
  classical
  have T : _root_.CorankLow.Hyp r m n := ⟨hr, hmn, hm⟩
  obtain ⟨h1, h2, h3⟩ := _root_.CorankLow.estimates T
  refine ⟨?_, ?_, ?_, _root_.CorankLow.rest_copies T⟩
  · rw [count_eq m n _ (fun x => (_root_.CorankLow.mat x).rank = r ∧ r < _root_.CorankLow.types x ∧
      r < _root_.CorankLow.types (_root_.CorankLow.tr x)) fun x => Iff.rfl]
    unfold _root_.CorankLow.Main at h1
    convert h1 <;> rfl
  · rw [count_eq m n _ (fun x => (_root_.CorankLow.mat x).rank = r) fun x => Iff.rfl]
    convert h2 <;> rfl
  · rw [count_eq m n _ (fun x => (_root_.CorankLow.mat x).rank ≤ r) fun x => Iff.rfl]
    convert h3 <;> rfl

/-- Fair bits with one row and one column fewer, at rank `r - 1`. -/
theorem fair_bits {r m n : ℕ} (hr : 16 ≤ r) (hmn : m ≤ n)
    (hm : 512 * r ^ 2 * Nat.clog 2 (2 * r) ≤ m) :
    let c : ℝ := 2 ^ (m + n) / 2 ^ (m * n)
    |bitProb (m - 1) (n - 1) (fun A => A.rank = r - 1) - c * (copies r m n + rest r m n)| ≤
      c * (δ r m * rest r m n) ∧
    |bitProb (m - 1) (n - 1) (fun A => A.rank ≤ r - 1) - c * (copies r m n + rest r m n)| ≤
      c * (δ r m * rest r m n) := by
  classical
  intro c
  have T : _root_.CorankLow.Hyp r m n := ⟨hr, hmn, hm⟩
  obtain ⟨-, h2, h3⟩ := _root_.CorankLow.estimates T
  have c0 : 0 ≤ c := by positivity
  constructor
  · rw [bit_eq T.mpos T.npos (fun ρ => ρ = r - 1) (fun ρ => ρ = r) fun ρ => by omega]
    change |c * _ - _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg c0]
    refine mul_le_mul_of_nonneg_left ?_ c0
    convert h2 <;> rfl
  · rw [bit_eq T.mpos T.npos (fun ρ => ρ ≤ r - 1) (fun ρ => ρ ≤ r) fun ρ => by omega]
    change |c * _ - _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg c0]
    refine mul_le_mul_of_nonneg_left ?_ c0
    convert h3 <;> rfl

#print axioms second_count
#print axioms fair_bits

end FiniteMath.Verification.CorankLow
