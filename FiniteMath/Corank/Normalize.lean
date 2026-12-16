module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From a sign matrix to a smaller binary matrix

A Boolean square can be read as signs (false = +1, true = -1) or as bits.
The first column and the rest of the first row, together with the normalized
interior, determine the original square bijectively. Thus all border choices
are independent of the interior under uniform counting. Over every field in
which 2 is nonzero, the rank of the sign square is one plus the rank of this
same interior read as bits. The construction includes an empty interior.
-/

noncomputable section
namespace SignRank
open Matrix
variable {n : ℕ}

/-- Bit arrays before choosing a field or the interpretation of a bit. -/
abbrev Square (n : ℕ) := Fin n → Fin n → Bool

/-- The first column, followed by the first row with its corner omitted. -/
abbrev Border (n : ℕ) := (Fin (n + 1) → Bool) × (Fin n → Bool)

def border (A : Square (n + 1)) : Border n :=
  (fun i => A i 0, fun j => A 0 j.succ)

/-- Each sign in the interior is multiplied by the other three signs
on the rectangle through the top left corner. -/
def interior (A : Square (n + 1)) : Square n :=
  fun i j => A i.succ j.succ ^^ (A i.succ 0 ^^ (A 0 0 ^^ A 0 j.succ))

def assemble (B : Square n) (d : Border n) : Square (n + 1) :=
  fun i j => Fin.cases (d.1 i) (fun t =>
    Fin.cases (d.2 t) (fun s => B s t ^^ (d.1 s.succ ^^ (d.1 0 ^^ d.2 t))) i) j

private lemma cancel_mask (x y : Bool) : (x ^^ y ^^ y) = x := by
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Coordinates in which every bit of the border may be chosen freely. -/
def split (n : ℕ) : Square (n + 1) ≃ Square n × Border n where
  toFun A := (interior A, border A)
  invFun p := assemble p.1 p.2
  left_inv A := by
    funext i j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact cancel_mask _ _
  right_inv p := by
    apply Prod.ext
    · funext i j
      exact cancel_mask _ _
    · rfl

/-- Joint counts for arbitrary events on the two sets of coordinates. -/
theorem count_joint (P : Square n → Prop) (Q : Border n → Prop) :
    Nat.card {A : Square (n + 1) // P (interior A) ∧ Q (border A)} =
      Nat.card {B : Square n // P B} * Nat.card {d : Border n // Q d} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (((split n).subtypeEquiv
    (q := fun p => P p.1 ∧ Q p.2) (fun _ => Iff.rfl)).trans Equiv.subtypeProdEquivProd)

theorem card_border (n : ℕ) : Nat.card (Border n) = 2 ^ (2 * n + 1) := by
  simp only [Border, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← pow_add]
  congr 1
  omega

theorem count_interior (P : Square n → Prop) :
    Nat.card {A : Square (n + 1) // P (interior A)} =
      Nat.card {B : Square n // P B} * 2 ^ (2 * n + 1) := by
  rw [← card_border, ← Nat.card_prod]
  exact Nat.card_congr (((split n).subtypeEquiv
    (q := fun p => P p.1) (fun _ => Iff.rfl)).trans Equiv.prodSubtypeFstEquivSubtypeProd)

/-- The exact uniform probability of an event in a finite nonempty sample space. -/
def proportion {X : Type*} (P : X → Prop) : ℚ :=
  (Nat.card {x // P x} : ℚ) / Nat.card X

private theorem proportion_equiv {X Y : Type*} (e : X ≃ Y) (P : Y → Prop) :
    proportion P = proportion (fun x => P (e x)) := by
  unfold proportion
  rw [Nat.card_congr e, Nat.card_congr (e.subtypeEquiv
    (p := fun x => P (e x)) (q := P) (fun _ => Iff.rfl))]

theorem independent (P : Square n → Prop) (Q : Border n → Prop) :
    proportion (fun A => P (interior A) ∧ Q (border A)) =
      proportion P * proportion Q := by
  unfold proportion
  rw [count_joint, Nat.card_congr (split n), Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    div_mul_div_comm]

theorem uniform_interior (P : Square n → Prop) :
    proportion (fun A => P (interior A)) = proportion P := by
  unfold proportion
  rw [count_interior, ← card_border, Nat.card_congr (split n), Nat.card_prod (Square n) (Border n),
    Nat.cast_mul,
    Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

variable {K : Type*} [Field K]

def sign (K : Type*) [Field K] (x : Bool) : K := if x then -1 else 1

def signs (K : Type*) [Field K] (A : Square n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => sign K (A i j)

def bits (K : Type*) [Field K] (A : Square n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if A i j then 1 else 0

/-- Matrices whose entries are chosen from two specified field elements. -/
abbrev TwoValue (n : ℕ) (a b : K) :=
  {M : Matrix (Fin n) (Fin n) K // ∀ i j, M i j = a ∨ M i j = b}

/-- The uniform bit array gives the uniform matrix for each two-element alphabet. -/
def matrixEquiv (n : ℕ) {a b : K} (hab : a ≠ b) : Square n ≃ TwoValue n a b := by
  classical
  exact {
    toFun A := ⟨Matrix.of fun i j => if A i j then b else a, fun i j => by
      cases h : A i j <;> simp [h]⟩
    invFun M := fun i j => decide (M.val i j = b)
    left_inv A := by
      funext i j
      cases h : A i j <;> simp [h, hab]
    right_inv M := by
      apply Subtype.ext
      ext i j
      rcases M.property i j with h | h <;> simp [h, hab]
  }

private theorem sign_distinct (h2 : (2 : K) ≠ 0) : (1 : K) ≠ -1 := by
  rw [Ne, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
  exact h2

private lemma sign_xor (x y : Bool) : sign K (x ^^ y) = sign K x * sign K y := by
  cases x <;> cases y <;> simp [sign]

private lemma sign_sq (x : Bool) : sign K x * sign K x = 1 := by
  rw [← sign_xor, Bool.xor_self]
  rfl

private lemma sign_ne_zero (x : Bool) : sign K x ≠ 0 := by
  cases x <;> simp [sign]

private lemma sign_as_bit (x : Bool) : sign K x = 1 - 2 * (if x then 1 else 0) := by
  cases x <;> simp [sign]
  ring

/-- The first row and column are all ones. -/
def bordered (B : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => Fin.cases 1 (fun s => Fin.cases 1 (fun t => 1 - 2 * B s t) j) i

/-- The diagonal scalings used to normalize the entire border. -/
theorem normalize (A : Square (n + 1)) :
    diagonal (fun i => sign K (A i 0)) * signs K A *
      diagonal (fun j => sign K (A 0 0 ^^ A 0 j)) =
        bordered (bits K (interior A)) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  change sign K (A i 0) * sign K (A i j) * sign K (A 0 0 ^^ A 0 j) = _
  cases i using Fin.cases with
  | zero => rw [← sign_xor, sign_sq]; rfl
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [sign_sq, Bool.xor_self, one_mul]; rfl
    | succ j =>
      rw [mul_comm (sign K (A i.succ 0)), mul_assoc, ← sign_xor, ← sign_xor, sign_as_bit]
      rfl

theorem rank_normalize (K : Type*) [Field K] (A : Square (n + 1)) :
    (signs K A).rank = (bordered (bits K (interior A))).rank := by
  rw [← normalize, rank_mul_eq_left_of_det_ne_zero, rank_mul_eq_right_of_det_ne_zero]
  all_goals
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => sign_ne_zero _

variable (B : Matrix (Fin n) (Fin n) K)

/-- Subtracting the first equation from every other one leaves
`-2 • (B *ᵥ Fin.tail v)`. -/
theorem bordered_row (v : Fin (n + 1) → K) (i : Fin n) :
    (bordered B *ᵥ v) i.succ =
      (bordered B *ᵥ v) 0 - 2 * (B *ᵥ Fin.tail v) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, bordered, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, one_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
    Finset.mul_sum, Fin.tail, add_sub_assoc]

theorem mem_bordered_ker (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) :
    v ∈ (bordered B).mulVecLin.ker ↔
      v 0 = -(∑ j : Fin n, v j.succ) ∧ Fin.tail v ∈ B.mulVecLin.ker := by
  have first : (bordered B *ᵥ v) 0 = 0 ↔ v 0 = -(∑ j : Fin n, v j.succ) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, bordered, Matrix.of_apply,
      Fin.cases_zero, one_mul, eq_neg_iff_add_eq_zero]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    refine ⟨first.mp (congrFun hv 0), ?_⟩
    funext i
    have hi := congrFun hv i.succ
    rw [bordered_row, hv, Pi.zero_apply, Pi.zero_apply, zero_sub, neg_eq_zero,
      mul_eq_zero, or_iff_right h2] at hi
    exact hi
  · rintro ⟨hs, ht⟩
    funext i
    cases i using Fin.cases with
    | zero => exact first.mpr hs
    | succ i => rw [bordered_row, first.mpr hs, ht, Pi.zero_apply, mul_zero, sub_zero, Pi.zero_apply]

/-- Delete the first coordinate of a kernel vector. Its inverse restores
that coordinate as the negative of the sum of the others. -/
def kerEquiv (h2 : (2 : K) ≠ 0) :
    (bordered B).mulVecLin.ker ≃ₗ[K] B.mulVecLin.ker where
  toFun v := ⟨Fin.tail v.val, ((mem_bordered_ker B h2 v.val).mp v.property).2⟩
  invFun w := ⟨Fin.cons (-(∑ j, w.val j)) w.val, by
    rw [mem_bordered_ker B h2, Fin.cons_zero, Fin.tail_cons]
    simp only [Fin.cons_succ, w.property, and_self]⟩
  left_inv v := by
    apply Subtype.ext
    change Fin.cons (-(∑ j : Fin n, v.val j.succ)) (Fin.tail v.val) = v.val
    rw [← ((mem_bordered_ker B h2 v.val).mp v.property).1, Fin.cons_self_tail]
  right_inv w := by
    apply Subtype.ext
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_bordered (h2 : (2 : K) ≠ 0) :
    (bordered B).rank = B.rank + 1 := by
  have hb := (bordered B).mulVecLin.finrank_range_add_finrank_ker
  have hi := B.mulVecLin.finrank_range_add_finrank_ker
  rw [(kerEquiv B h2).finrank_eq, Module.finrank_pi, Fintype.card_fin] at hb
  rw [Module.finrank_pi, Fintype.card_fin] at hi
  simp only [← Matrix.finrank_range_mulVecLin]
  omega

/-- Pointwise rank identity for the normalization. -/
theorem rank_signs (h2 : (2 : K) ≠ 0) (A : Square (n + 1)) :
    (signs K A).rank = (bits K (interior A)).rank + 1 := by
  rw [rank_normalize, rank_bordered _ h2]

/-- Compute the binary interior directly from entries of a field-valued matrix. -/
def binaryInterior (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (1 - A i.succ j.succ * (A i.succ 0 * (A 0 0 * A 0 j.succ))) / 2

theorem binaryInterior_signs (h2 : (2 : K) ≠ 0) (A : Square (n + 1)) :
    binaryInterior (signs K A) = bits K (interior A) := by
  ext i j
  simp only [binaryInterior, Matrix.of_apply, signs, bits, interior, ← sign_xor]
  rw [sign_as_bit, sub_sub_cancel, mul_comm, mul_div_cancel_right₀ _ h2]
  rfl

/-- Entrywise version for any matrix with entries in {+1, -1}. -/
theorem signed_matrix (h2 : (2 : K) ≠ 0) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) :
    (∀ i j, binaryInterior A i j = 0 ∨ binaryInterior A i j = 1) ∧
      A.rank = (binaryInterior A).rank + 1 := by
  obtain ⟨a, ha⟩ := (matrixEquiv (n + 1) (sign_distinct h2)).surjective ⟨A, hA⟩
  have he : signs K a = A := congrArg Subtype.val ha
  rw [← he, binaryInterior_signs h2]
  refine ⟨fun i j => ?_, rank_signs h2 a⟩
  cases h : interior a i j <;> simp [bits, h]

/-- Exact multiplicity for any rank event, including a rank tail. -/
theorem count_ranks (h2 : (2 : K) ≠ 0) (n : ℕ) (P : ℕ → Prop) :
    Nat.card {A : Square (n + 1) // P (signs K A).rank} =
      Nat.card {B : Square n // P ((bits K B).rank + 1)} * 2 ^ (2 * n + 1) := by
  simp only [rank_signs h2]
  exact count_interior (fun B : Square n => P ((bits K B).rank + 1))

/-- The corank distribution is exactly preserved, for all dimensions and all events. -/
theorem corank_law (h2 : (2 : K) ≠ 0) (n : ℕ) (P : ℕ → Prop) :
    proportion (fun A : Square (n + 1) => P (n + 1 - (signs K A).rank)) =
      proportion (fun B : Square n => P (n - (bits K B).rank)) := by
  simp only [rank_signs h2, Nat.add_sub_add_right]
  exact uniform_interior (fun B : Square n => P (n - (bits K B).rank))

/-- The same law with uniform sampling directly on the two sets of matrices. -/
theorem matrix_corank_law (h2 : (2 : K) ≠ 0) (n : ℕ) (P : ℕ → Prop) :
    proportion (fun A : TwoValue (n + 1) (1 : K) (-1) => P (n + 1 - A.val.rank)) =
      proportion (fun B : TwoValue n (0 : K) 1 => P (n - B.val.rank)) := by
  rw [proportion_equiv (matrixEquiv (n + 1) (sign_distinct h2)),
    proportion_equiv (matrixEquiv n (zero_ne_one : (0 : K) ≠ 1))]
  exact corank_law h2 n P


end SignRank
