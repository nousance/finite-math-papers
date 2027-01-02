module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Ring.Basic
public import Review.SymmetricQuadratic.Solution

@[expose] public section

/-! # The square-root construction with two copies of each pair of bits

The recursion of `SymmetricQuadratic` with separate disagreement indicators for the two parts of a
label. Most lemmas repeat the private ones there. -/

noncomputable section
namespace FiniteMath.SymmQuadraticLength
open Matrix Finset
open scoped Classical
open FiniteMath.Verification.SymmetricQuadratic (Allowed)
variable {K : Type} [Field K]

theorem sum_signed_copies (a l : K) (z : ℤ) :
    (∑ _ : Fin z.natAbs, if decide (z < 0) then l - a else -(l - a)) = z • (a - l) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [decide_eq_true_eq]
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg n)), neg_sub,
      Int.natAbs_natCast, natCast_zsmul]
  | negSucc n =>
    rw [ite_eq_left (Int.negSucc_lt_zero n), negSucc_zsmul, ← smul_neg, neg_sub]
    rfl

theorem slots {L : Finset K} (nz : (0 : K) ∉ L) (z : K → ℤ) (hz : (∑ l ∈ L, z l) = 1)
    (hzL : (∑ l ∈ L, z l • l) = 0) (a : K) (ha : a ∈ L) :
    ∃ (c : Fin (∑ l ∈ L.erase a, (z l).natAbs) → K) (e : Fin (∑ l ∈ L.erase a, (z l).natAbs) → Bool),
      0 < ∑ l ∈ L.erase a, (z l).natAbs ∧
      (∀ j, a + c j ∈ L) ∧ (∑ j, if e j then c j else -c j) = a := by
  have ha0 : a ≠ 0 := fun h => nz (h ▸ ha)
  let I := Σ l : L.erase a, Fin (z l.val).natAbs
  let c : I → K := fun i => i.1.val - a
  let e : I → Bool := fun i => decide (z i.1.val < 0)
  have hsum : (∑ i : I, if e i then c i else -c i) = a := by
    rw [Fintype.sum_sigma]
    change (∑ l : L.erase a, ∑ _ : Fin (z l.val).natAbs,
      if decide (z l.val < 0) then l.val - a else -(l.val - a)) = a
    simp_rw [sum_signed_copies]
    rw [Finset.sum_coe_sort (L.erase a) (fun l => z l • (a - l)), Finset.sum_erase L (by simp)]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hz, one_smul, hzL, sub_zero]
  have hI : Fintype.card I = ∑ l ∈ L.erase a, (z l).natAbs := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort (L.erase a) fun l => (z l).natAbs
  let E := (Fintype.equivFinOfCardEq hI).symm
  refine ⟨c ∘ E, e ∘ E, ?_, ?_, ?_⟩
  · obtain ⟨i, _⟩ := Finset.nonempty_of_sum_ne_zero (hsum.trans_ne ha0)
    rw [← hI]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  · intro j
    have := Finset.mem_of_mem_erase (E j).1.2
    simpa [c] using this
  · exact (E.sum_comp (fun i => if e i then c i else -c i)).trans hsum

/-- Assign distinct slopes to the two tests of every channel. Two distinct
points of the affine plane coincide under at most one of the projections. -/
theorem labels (m d : ℕ) (hd : 1 ≤ d) (hm : 2*m ≤ 2^d) :
    ∃ p : (Fin m × Bool) → Fin (2^d*2^d) → Fin (2^d),
      ∀ x y, x ≠ y → ∀ i j, p i x = p i y → p j x = p j y → i = j := by
  let q := 2^d
  let F := GaloisField 2 d
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 d (by omega))
  let value : F ≃ Fin q := Fintype.equivFinOfCardEq hcard
  let point : Fin (q*q) ≃ F × F :=
    (Fintype.equivFinOfCardEq (α := F × F) (by rw [Fintype.card_prod, hcard])).symm
  have space : Fintype.card (Fin m × Bool) ≤ Fintype.card F := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard, Nat.mul_comm]
    exact hm
  obtain ⟨slope⟩ := Function.Embedding.nonempty_of_card_le space
  refine ⟨fun i x => value ((point x).1 + slope i * (point x).2), ?_⟩
  intro x y hxy i j hi hj
  by_contra hij
  have hi' := value.injective hi
  have hj' := value.injective hj
  have diff := congrArg₂ (· - ·) hi' hj'
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_mul, ← sub_mul] at diff
  have hs := sub_ne_zero.mpr (slope.injective.ne hij)
  have h₂ := mul_left_cancel₀ hs diff
  rw [h₂] at hi'
  exact hxy (point.injective (Prod.ext (add_right_cancel hi') h₂))

variable {m n q : ℕ}

def tensor (X : Matrix (Fin m) (Fin m) K) (Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (m*n)) (Fin (m*n)) K :=
  Matrix.of fun i j => X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    Y (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

/-- Factor through the coordinates of a basis of the column space. -/
theorem factor_through_rank (X : Matrix (Fin m) (Fin n) K) :
    ∃ (A : Matrix (Fin m) (Fin X.rank) K) (B : Matrix (Fin X.rank) (Fin n) K), A * B = X := by
  let V := Submodule.span K (Set.range X.col)
  let b : Module.Basis (Fin X.rank) K V := Module.finBasis K V
  let c (j : Fin n) : V := ⟨X.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨Matrix.of fun i k => (b k).val i, Matrix.of fun k j => b.repr (c j) k, ?_⟩
  ext i j
  have h := congrArg (fun v : V => v.val i) (b.sum_repr (c j))
  simpa only [Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm, c, Matrix.col_apply] using h

open scoped Kronecker in
theorem tensor_rank (X : Matrix (Fin m) (Fin m) K) (Y : Matrix (Fin n) (Fin n) K) :
    (tensor X Y).rank ≤ X.rank * Y.rank := by
  obtain ⟨A, B, hX⟩ := factor_through_rank X
  obtain ⟨C, D, hY⟩ := factor_through_rank Y
  calc
    (tensor X Y).rank = (X ⊗ₖ Y).rank :=
      Matrix.rank_submatrix (X ⊗ₖ Y) finProdFinEquiv.symm finProdFinEquiv.symm
    _ = ((A * B) ⊗ₖ (C * D)).rank := by rw [hX, hY]
    _ = ((A ⊗ₖ C) * (B ⊗ₖ D)).rank := by rw [Matrix.mul_kronecker_mul]
    _ ≤ (A ⊗ₖ C).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin X.rank × Fin Y.rank) := Matrix.rank_le_card_width _
    _ = X.rank * Y.rank := by simp

theorem eq_rank (p : Fin m → Fin q) :
    (Matrix.of fun i j : Fin m => if p i = p j then (1:K) else 0).rank ≤ q := by
  let I := (1 : Matrix (Fin q) (Fin q) K)
  have h : (Matrix.of fun i j : Fin m => if p i = p j then (1:K) else 0) =
      I.submatrix p p := by
    ext i j
    simp [I, Matrix.one_apply]
  rw [h]
  exact (I.rank_submatrix_le p p).trans I.rank_le_width

theorem ones_rank (K : Type) [Field K] (m : ℕ) :
    (Matrix.of fun _ _ : Fin m => (1 : K)).rank ≤ 1 := by
  simpa using eq_rank (K := K) (fun _ : Fin m => (0 : Fin 1))

theorem rank_add_le (X Y : Matrix (Fin m) (Fin n) K) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin X,
    ← Matrix.finrank_range_mulVecLin Y, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_smul_le (c : K) (X : Matrix (Fin m) (Fin n) K) :
    (c • X).rank ≤ X.rank := by
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    Matrix.rank_mul_le_right (c • (1 : Matrix (Fin m) (Fin m) K)) X

theorem rank_sub_le (X Y : Matrix (Fin m) (Fin n) K) :
    (X - Y).rank ≤ X.rank + Y.rank := by
  rw [sub_eq_add_neg]
  have h : (-Y).rank ≤ Y.rank := by simpa using rank_smul_le (-1 : K) Y
  exact (rank_add_le X (-Y)).trans (Nat.add_le_add_left h _)

theorem rank_sum_le {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin m) (Fin n) K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)


/-! The two bits are kept separately. In particular, no division by two is
needed even when the requested field has characteristic two. -/

abbrev Square (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

structure Pair (K : Type) (n : ℕ) where
  weight : K
  live : Square K n
  pos : Square K n
  neg : Square K n

variable {w : ℕ}

def fieldBit (K : Type) [Field K] (e : Bool) : K := if e then 1 else 0

/-- A local bit. For x < y it indicates e. In the alternating case only,
reversing unequal labels also complements the bit. -/
def mark (K : Type) [Field K] (s e : Bool) (x y : Fin m) : K :=
  if x = y then 0 else if x < y ∨ s = false then fieldBit K e else 1 - fieldBit K e

def sensitive (K : Type) [Field K] (x y : Fin m) : K := if x = y then 0 else 1

theorem mark_bit (s e : Bool) (x y : Fin m) :
    (mark K s e x y = 0 ∨ mark K s e x y = sensitive K x y) ∧
    mark K s e y x = if s then sensitive K x y - mark K s e x y else mark K s e x y := by
  rcases lt_trichotomy x y with lt | rfl | lt
  · cases s <;> cases e <;>
      simp [mark, sensitive, fieldBit, lt, lt.ne, lt.ne', lt.not_gt]
  · simp [mark, sensitive]
  · cases s <;> cases e <;>
      simp [mark, sensitive, fieldBit, lt, lt.ne, lt.ne', lt.not_gt]

def GoodBit (s : Bool) (D P : Square K n) : Prop :=
  ∀ i j, (P i j = 0 ∨ P i j = D i j) ∧
    P j i = if s then D i j - P i j else P i j

def Valid (L : Finset K) (a : K) (s : Bool) (X : Pair K n) : Prop :=
  a + X.weight ∈ L ∧
    (∀ i, X.live i i = 0) ∧
    (∀ i j, X.live j i = X.live i j) ∧
    (∀ i j, X.live i j = 0 ∨ X.live i j = 1) ∧
    GoodBit s X.live X.pos ∧ GoodBit s X.live X.neg

def value (X : Pair K n) : Square K n := X.weight • (X.pos - X.neg)

def cost (X : Pair K n) : ℕ := X.pos.rank + X.neg.rank

def allOnes (K : Type) [Field K] (n : ℕ) : Square K n := Matrix.of fun _ _ => 1

/-- A bit survives where two projected labels agree. Everywhere else the
local order and the prescribed choice determine the replacement on live cells. -/
def nextBit (s : Bool) (p : Fin m → Fin q) (e : Fin m → Fin m → Bool)
    (D P : Square K n) : Square K (m*n) :=
  tensor (Matrix.of fun x y => if p x = p y then 1 else 0) P +
    tensor (Matrix.of fun x y => if p x = p y then 0 else mark K s (e x y) x y) D

theorem next_apply (s : Bool) (p : Fin m → Fin q) (e : Fin m → Fin m → Bool)
    (D P : Square K n) (x y : Fin m) (i j : Fin n) :
    nextBit s p e D P (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) =
      if p x = p y then P i j else mark K s (e x y) x y * D i j := by
  simp only [nextBit, Matrix.add_apply, tensor, Equiv.symm_apply_apply, of_apply]
  by_cases h : p x = p y <;> simp [h]

theorem next_valid {s : Bool} {D P : Square K n} (p : Fin m → Fin q)
    (e : Fin m → Fin m → Bool) (he : ∀ x y, e y x = e x y)
    (symm : ∀ i j, D j i = D i j) (h : GoodBit s D P) :
    GoodBit s (tensor (allOnes K m) D) (nextBit s p e D P) := by
  intro u v
  obtain ⟨⟨x,i⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨y,j⟩, rfl⟩ := finProdFinEquiv.surjective v
  rw [next_apply, next_apply]
  simp only [tensor, Equiv.symm_apply_apply, allOnes, of_apply, one_mul]
  by_cases eq : p x = p y
  · rw [ite_eq_left eq, ite_eq_left eq.symm]
    exact h i j
  rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), he x y, symm i j]
  have ne : x ≠ y := fun c => eq (congrArg p c)
  have bit := mark_bit (K := K) s (e x y) x y
  rw [show sensitive K x y = 1 from ite_eq_right ne] at bit
  obtain ⟨a,b⟩ := bit
  constructor
  · rcases a with z|o
    · exact Or.inl (by rw [z, zero_mul])
    · exact Or.inr (by rw [o, one_mul])
  rw [b]
  split <;> ring

def extendPair (s : Bool) (p z : Fin m → Fin q) (X : Pair K n) : Pair K (m*n) where
  weight := X.weight
  live := tensor (allOnes K m) X.live
  pos := nextBit s p (fun _ _ => true) X.live X.pos
  neg := nextBit s z (fun x y => decide (p x ≠ p y)) X.live X.neg

theorem extend_valid {L : Finset K} {a : K} {s : Bool} {X : Pair K n}
    (h : Valid L a s X) (p z : Fin m → Fin q) : Valid L a s (extendPair s p z X) := by
  obtain ⟨ha, hd, hs, hb, hp, hn⟩ := h
  refine ⟨ha, ?_, ?_, ?_, next_valid _ _ (by intros; rfl) hs hp, next_valid _ _ ?_ hs hn⟩
  · intro i
    simp [extendPair, tensor, allOnes, hd]
  · intro i j
    simp only [extendPair, tensor, allOnes, of_apply, one_mul]
    exact hs _ _
  · intro i j
    simp only [extendPair, tensor, allOnes, of_apply, one_mul]
    exact hb _ _
  · intro x y
    simp [ne_comm]

theorem same_block (s : Bool) (p z : Fin m → Fin q) (X : Pair K n)
    (x : Fin m) (i j : Fin n) :
    value (extendPair s p z X) (finProdFinEquiv (x,i)) (finProdFinEquiv (x,j)) =
      value X i j := by
  simp [value, extendPair, next_apply]

theorem changed_block {L : Finset K} {a : K} {s : Bool} {X : Pair K n}
    (h : Valid L a s X) (p z : Fin m → Fin q) {x y : Fin m} (lt : x < y)
    (separate : p x ≠ p y ∨ z x ≠ z y) (i j : Fin n) :
    let c := value (extendPair s p z X) (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j))
    c = 0 ∨ (c = X.weight ∧ (p x = p y ∨ z x = z y)) := by
  obtain ⟨_, _, _, hb, hp, hn⟩ := h
  by_cases ep : p x = p y
  · have ez := separate.resolve_left (not_not.mpr ep)
    rcases (hp i j).1 with h|h
    · simp [value, extendPair, next_apply, ep, ez, mark, fieldBit, lt, lt.ne, h]
    · rcases hb i j with d|d <;>
        simp [value, extendPair, next_apply, ep, ez, mark, fieldBit, lt, lt.ne, h, d]
  by_cases ez : z x = z y
  · rcases (hn i j).1 with h|h
    · rcases hb i j with d|d <;>
        simp [value, extendPair, next_apply, ep, ez, mark, fieldBit, lt, lt.ne, h, d]
    · simp [value, extendPair, next_apply, ep, ez, mark, fieldBit, lt, lt.ne, h]
  simp [value, extendPair, next_apply, ep, ez, mark, fieldBit, lt, lt.ne]

/-- Assemble the contributions of all old pairs on one off-diagonal block.
The two tests for every pair use different projections. At most one test
among all pairs succeeds, so only one weight can survive. -/
theorem exceptional {L : Finset K} {a : K} {s : Bool} {d : ℕ}
    (ha : a ∈ L) (f : Fin d → Pair K n) (ok : ∀ u, Valid L a s (f u))
    (p : (Fin d × Bool) → Fin m → Fin q)
    (unique : ∀ x y, x ≠ y → ∀ i j, p i x = p i y → p j x = p j y → i = j)
    {x y : Fin m} (lt : x < y) (i j : Fin n) :
    a + ∑ u, value (extendPair s (p (u,true)) (p (u,false)) (f u))
      (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) ∈ L := by
  let g := fun u => value (extendPair s (p (u,true)) (p (u,false)) (f u))
    (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j))
  have survival (u) (h : g u ≠ 0) :
      g u = (f u).weight ∧ ∃ z : Bool, p (u,z) x = p (u,z) y := by
    have sep : p (u,true) x ≠ p (u,true) y ∨ p (u,false) x ≠ p (u,false) y := by
      by_contra! he
      have := unique x y lt.ne (u,true) (u,false) he.1 he.2
      simp at this
    obtain ⟨hw, e⟩ := (changed_block (ok u) _ _ lt sep i j).resolve_left h
    exact ⟨hw, e.elim (fun eq => ⟨true, eq⟩) (fun eq => ⟨false, eq⟩)⟩
  change a + ∑ u, g u ∈ L
  by_cases h : ∀ u, g u = 0
  · simpa [h] using ha
  push Not at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨hw, e, he⟩ := survival u hu
  have other (v) (_ : v ∈ univ) (ne : v ≠ u) : g v = 0 := by
    by_contra hv
    obtain ⟨_, b, hb⟩ := survival v hv
    exact ne (congrArg Prod.fst (unique x y lt.ne (v,b) (u,e) hb he))
  rw [sum_eq_single u other (by simp), hw]
  exact (ok u).1

/-- The product indexing of finite types has the local order first. -/
theorem ordered {x y : Fin m} {i j : Fin n}
    (h : finProdFinEquiv (x,i) < finProdFinEquiv (y,j)) :
    x < y ∨ x = y ∧ i < j := by
  rw [Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val] at h
  change i.val + n*x.val < j.val + n*y.val at h
  rcases lt_trichotomy x y with lt|rfl|lt
  · exact Or.inl lt
  · exact Or.inr ⟨rfl, by omega⟩
  have bad : n * (y.val + 1) ≤ n * x.val :=
    Nat.mul_le_mul_left n (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at bad
  omega

/-- Concatenate two lists without making the indices part of the data. -/
def joinPairs {d : ℕ} (X : Fin d → Pair K n) (Y : Fin w → Pair K n) :
    Fin (d+w) → Pair K n := fun i => Sum.elim X Y (finSumFinEquiv.symm i)

omit [Field K] in
theorem join_sum {d : ℕ} {S : Type} [AddCommMonoid S]
    (X : Fin d → Pair K n) (Y : Fin w → Pair K n) (g : Pair K n → S) :
    ∑ i, g (joinPairs X Y i) = (∑ i, g (X i)) + ∑ i, g (Y i) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := d) (n := w)) (fun i => g (joinPairs X Y i))]
  simp only [Fintype.sum_sum_type, joinPairs, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]

def upperOK (L : Finset K) {d : ℕ} (X : Fin d → Pair K n) : Prop :=
  ∀ i j, i < j → ∑ u, value (X u) i j ∈ L

/-! Rank accounting. The indicated mask has rank at most q. A replacement
using the original live cells costs at most q² times the live rank. -/

theorem next_cost (s : Bool) (p : Fin m → Fin q)
    (e : Fin m → Fin m → Bool) (D P : Square K n) :
    (nextBit s p e D P).rank ≤ q * P.rank + m * D.rank := by
  unfold nextBit
  apply (rank_add_le _ _).trans
  apply Nat.add_le_add
  · exact (tensor_rank _ _).trans (Nat.mul_le_mul_right _ (eq_rank p))
  · exact (tensor_rank _ _).trans (Nat.mul_le_mul_right _ (Matrix.rank_le_width _))

theorem extend_cost (s : Bool) (p z : Fin m → Fin q) (X : Pair K n) :
    cost (extendPair s p z X) ≤ q * cost X + 2 * m * X.live.rank := by
  unfold cost
  apply (Nat.add_le_add (next_cost s p (fun _ _ => true) X.live X.pos)
    (next_cost s z (fun x y => decide (p x ≠ p y)) X.live X.neg)).trans
  exact le_of_eq (by ring)

theorem extend_live (s : Bool) (p z : Fin m → Fin q) (X : Pair K n) :
    (extendPair s p z X).live.rank ≤ X.live.rank := by
  have h := (tensor_rank (allOnes K m) X.live).trans
    (Nat.mul_le_mul_right _ (ones_rank K m))
  simpa only [one_mul, extendPair] using h

theorem fresh_rank (X : Square K m) (n : ℕ) :
    (tensor X (allOnes K n)).rank ≤ m := by
  have h := (tensor_rank X (allOnes K n)).trans
    (Nat.mul_le_mul (Matrix.rank_le_width X) (ones_rank K n))
  simpa only [mul_one] using h

/-- The live indicator of one part of a label. -/
def liveM (K : Type) [Field K] (q : ℕ) (r : Bool) : Square K (q*q) := Matrix.of fun x y =>
  if r then sensitive K (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2
  else sensitive K (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1

/-- The initial bit of one copy. -/
def bitM (K : Type) [Field K] (q : ℕ) (s e r : Bool) : Square K (q*q) := Matrix.of fun x y =>
  if r then
    (if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 then
      mark K s e (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2
    else mark K s true (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
      sensitive K (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2)
  else mark K s e (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1

theorem bitM_good (q : ℕ) (s e r : Bool) (x y : Fin (q*q)) :
    (bitM K q s e r x y = 0 ∨ bitM K q s e r x y = liveM K q r x y) ∧
    bitM K q s e r y x = if s then liveM K q r x y - bitM K q s e r x y else bitM K q s e r x y := by
  cases r
  · exact mark_bit s e _ _
  · simp only [bitM, liveM, Matrix.of_apply, if_true]
    by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · rw [if_pos h, if_pos h.symm]
      exact mark_bit s e _ _
    · rw [if_neg h, if_neg (Ne.symm h)]
      obtain ⟨h1, h2⟩ := mark_bit (K := K) s true (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1
      have h3 : sensitive K (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 = 1 := if_neg h
      have h4 : sensitive K (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).2 =
          sensitive K (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 := by
        simp only [sensitive, eq_comm]
      rw [h3] at h1 h2
      constructor
      · rcases h1 with h | h
        · left; rw [h, zero_mul]
        · right; rw [h, one_mul]
      · rw [h2, h4]
        split <;> ring

/-- One copy of a signed summand at a new position. -/
def fresh (s : Bool) (a : K) (e r : Bool) (q n : ℕ) : Pair K ((q*q)*n) where
  weight := a
  live := tensor (liveM K q r) (allOnes K n)
  pos := tensor (bitM K q s e r) (allOnes K n)
  neg := tensor (bitM K q s (!e) r) (allOnes K n)

theorem liveM_values (q : ℕ) (r : Bool) (x y : Fin (q*q)) :
    liveM K q r x x = 0 ∧ liveM K q r y x = liveM K q r x y ∧
      (liveM K q r x y = 0 ∨ liveM K q r x y = 1) := by
  cases r <;> simp [liveM, sensitive, em, eq_comm]

theorem fresh_valid {L : Finset K} {a c : K} (h : a+c ∈ L)
    (s e r : Bool) (q n : ℕ) : Valid L a s (fresh s c e r q n) := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [fresh, tensor, of_apply, (liveM_values (K := K) q r _ (finProdFinEquiv.symm i).1).1, zero_mul]
  · intro i j
    simp only [fresh, tensor, of_apply, allOnes, mul_one]
    exact (liveM_values q r _ _).2.1
  · intro i j
    simp only [fresh, tensor, of_apply, allOnes, mul_one]
    exact (liveM_values q r _ _).2.2
  · intro i j
    simp only [fresh, tensor, of_apply, allOnes, mul_one]
    exact bitM_good q s e r _ _
  · intro i j
    simp only [fresh, tensor, of_apply, allOnes, mul_one]
    exact bitM_good q s (!e) r _ _

theorem base_value (s : Bool) (c : K) (e : Bool)
    {x y : Fin (q*q)} (lt : x < y) (i j : Fin n) :
    value (fresh s c e false q n) (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) +
      value (fresh s c e true q n) (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) =
      if e then c else -c := by
  obtain ⟨⟨x1, x2⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨y1, y2⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [value, Matrix.smul_apply, Matrix.sub_apply, fresh, tensor,
    Equiv.symm_apply_apply, allOnes, of_apply, mul_one, smul_eq_mul, bitM, if_true, Bool.false_eq_true, if_false]
  rcases ordered lt with h | ⟨rfl, h⟩
  · rw [if_neg h.ne, if_neg h.ne, sub_self, mul_zero, add_zero]
    cases e <;> simp [mark, fieldBit, h.ne, h]
  · rw [if_pos rfl, if_pos rfl]
    cases e <;> simp [mark, fieldBit, h.ne, h]

theorem base_zero (s : Bool) (c : K) (e r : Bool) (x : Fin (q*q)) (i j : Fin n) :
    value (fresh s c e r q n) (finProdFinEquiv (x,i)) (finProdFinEquiv (x,j)) = 0 := by
  simp only [value, Matrix.smul_apply, Matrix.sub_apply, fresh, tensor,
    Equiv.symm_apply_apply, allOnes, of_apply, mul_one, smul_eq_mul]
  cases r <;> simp [bitM, mark]

theorem extend_upper {L : Finset K} {a : K} {s : Bool} {d : ℕ}
    (ha : a ∈ L) (f : Fin d → Pair K n) (ok : ∀ u, Valid L a s (f u))
    (old : upperOK L f) (c : Fin w → K) (e : Fin w → Bool)
    (hsum : (∑ j, if e j then c j else -c j) = a)
    (p : (Fin d × Bool) → Fin (q*q) → Fin q)
    (unique : ∀ x y, x ≠ y → ∀ i j, p i x = p i y → p j x = p j y → i = j) :
    upperOK L (joinPairs
      (fun u => extendPair s (p (u,true)) (p (u,false)) (f u))
      (joinPairs (fun j => fresh s (c j) (e j) false q n) (fun j => fresh s (c j) (e j) true q n))) := by
  intro r t lt
  obtain ⟨⟨x,i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨y,j⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [join_sum _ _ (fun X => value X (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j))),
    join_sum _ _ (fun X => value X (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)))]
  rcases ordered lt with h|⟨rfl,h⟩
  · rw [← sum_add_distrib]
    simp only [base_value s _ _ h, hsum]
    rw [add_comm]
    exact exceptional ha f ok p unique h i j
  · simp only [base_zero, same_block, sum_const_zero, add_zero]
    exact old i j h

theorem fresh_cost (s : Bool) (c : K) (e r : Bool) (q n : ℕ) :
    cost (fresh s c e r q n) ≤ 2*(q*q) := by
  rw [two_mul]
  exact Nat.add_le_add (fresh_rank _ _) (fresh_rank _ _)

theorem fresh_live (s : Bool) (c : K) (e r : Bool) (q n : ℕ) :
    (fresh s c e r q n).live.rank ≤ q := by
  have h1 : (liveM K q r).rank ≤ q := by
    let D : Square K q := Matrix.of (sensitive K)
    have : liveM K q r = D.submatrix
        (fun x => if r then (finProdFinEquiv.symm x).2 else (finProdFinEquiv.symm x).1)
        (fun x => if r then (finProdFinEquiv.symm x).2 else (finProdFinEquiv.symm x).1) := by
      ext x y; cases r <;> rfl
    rw [this]
    exact (Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_le_width _)
  have h := (tensor_rank (liveM K q r) (allOnes K n)).trans (Nat.mul_le_mul h1 (ones_rank K n))
  simpa only [mul_one, fresh] using h

/-- k coordinates, w terms per coordinate. The order is N². We track the
total rank of the stored bits and of the live indicators separately. -/
def Built (L : Finset K) (a : K) (s : Bool) (w k N b d : ℕ) : Prop :=
  ∃ f : Fin (w*k) → Pair K (N*N),
    (∀ u, Valid L a s (f u)) ∧ upperOK L f ∧
    (∑ u, cost (f u)) ≤ b ∧ (∑ u, (f u).live.rank) ≤ d

theorem start (L : Finset K) (a : K) (s : Bool) (w : ℕ) :
    Built L a s w 0 1 0 0 := by
  unfold Built
  rw [Nat.mul_zero, Nat.mul_one]
  refine ⟨Fin.elim0, fun u => Fin.elim0 u, ?_, by simp, by simp⟩
  intro i j h
  exact False.elim (by omega)

theorem step {L : Finset K} {a : K} {s : Bool} (ha : a ∈ L)
    (c : Fin w → K) (e : Fin w → Bool) (hc : ∀ j, a + c j ∈ L)
    (hsum : (∑ j, if e j then c j else -c j) = a)
    (k n b d : ℕ) (built : Built L a s (w+w) k n b d)
    (t : ℕ) (ht : 1 ≤ t) (hm : 2 * ((w+w)*k) ≤ 2^t) :
    Built L a s (w+w) (k+1) (2^t*n) (2^t*b+2*(2^t)^2*(d+(w+w))) (d+(w+w)*2^t) := by
  obtain ⟨f, hv, hu, hcost, hlive⟩ := built
  obtain ⟨p, unique⟩ := labels ((w+w)*k) t ht hm
  generalize 2^t = q at *
  unfold Built
  rw [show q*n*(q*n) = (q*q)*(n*n) by ring, Nat.mul_succ]
  let X := fun u => extendPair s (p (u,true)) (p (u,false)) (f u)
  let Y0 := fun j => fresh s (c j) (e j) false q (n*n)
  let Y1 := fun j => fresh s (c j) (e j) true q (n*n)
  refine ⟨joinPairs X (joinPairs Y0 Y1), ?_, extend_upper ha f hv hu c e hsum p unique, ?_, ?_⟩
  · intro i
    unfold joinPairs
    cases finSumFinEquiv.symm i with
    | inl u => exact extend_valid (hv u) _ _
    | inr j =>
      simp only [Sum.elim_inr]
      cases finSumFinEquiv.symm j with
      | inl j => exact fresh_valid (hc j) s (e j) _ _ _
      | inr j => exact fresh_valid (hc j) s (e j) _ _ _
  · rw [join_sum X _ cost, join_sum Y0 Y1 cost]
    have old : ∑ u, cost (X u) ≤ q*b + 2*(q*q)*d := by
      have h := sum_le_sum (s := univ) (fun u _ =>
        extend_cost s (p (u,true)) (p (u,false)) (f u))
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
      exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hcost) (Nat.mul_le_mul_left _ hlive))
    have new : ∀ r, ∑ j, cost (fresh s (c j) (e j) r q (n*n)) ≤ w*(2*(q*q)) := by
      intro r
      simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
        sum_le_sum (s := univ) (fun j _ => fresh_cost s (c j) (e j) r q (n*n))
    exact (Nat.add_le_add old (Nat.add_le_add (new false) (new true))).trans (le_of_eq (by ring))
  · rw [join_sum X _ (fun z => z.live.rank), join_sum Y0 Y1 (fun z => z.live.rank)]
    apply Nat.add_le_add
    · exact (sum_le_sum (s := univ) (fun u _ =>
        extend_live s (p (u,true)) (p (u,false)) (f u))).trans hlive
    · have h : ∀ r, ∑ j, (fresh s (c j) (e j) r q (n*n)).live.rank ≤ w*q := by
        intro r
        simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
          sum_le_sum (s := univ) (fun j _ => fresh_live s (c j) (e j) r q (n*n))
      exact (Nat.add_le_add (h false) (h true)).trans (le_of_eq (by ring))

/-- The two bits are complemented together on transposition in the
alternating model. Their difference then changes sign. -/
theorem from_pairs {L : Finset K} {a : K} {s : Bool} {k N b d : ℕ}
    (built : Built L a s w k N b d) :
    ∃ A : Square K (N*N), Allowed L s A ∧ A.rank ≤ b := by
  obtain ⟨f, hv, hu, hb, _⟩ := built
  refine ⟨∑ i, value (f i), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [Matrix.sum_apply]
    apply sum_eq_zero
    intro u _
    obtain ⟨_, hd, _, _, hp, hn⟩ := hv u
    have hp0 := (hp i i).1
    have hn0 := (hn i i).1
    rw [hd i, or_self] at hp0 hn0
    simp [value, hp0, hn0]
  · intro i j h
    rw [Matrix.sum_apply]
    exact hu i j h
  · intro i j
    rw [Matrix.sum_apply, Matrix.sum_apply]
    split
    · rename_i he
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro u _
      obtain ⟨_, _, _, _, hp, hn⟩ := hv u
      simp only [value, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        (hp i j).2, (hn i j).2, he, ↓reduceIte]
      ring
    · rename_i he
      apply sum_congr rfl
      intro u _
      obtain ⟨_, _, _, _, hp, hn⟩ := hv u
      simp only [value, Matrix.smul_apply, Matrix.sub_apply, (hp i j).2, (hn i j).2, he,
        Bool.false_eq_true, ↓reduceIte]
  · refine (rank_sum_le _ _).trans ((sum_le_sum ?_).trans hb)
    exact fun i _ => (rank_smul_le _ _).trans (rank_sub_le _ _)

theorem restrict_order {L : Finset K} {s : Bool} {A : Square K m}
    (h : Allowed L s A) (hn : n ≤ m) :
    ∃ B : Square K n, Allowed L s B ∧ B.rank ≤ A.rank := by
  let j : Fin n → Fin m := Fin.castLE hn
  exact ⟨A.submatrix j j, ⟨fun i => h.1 (j i), fun i k l => h.2.1 (j i) (j k) l,
    fun i k => h.2.2 (j i) (j k)⟩, A.rank_submatrix_le j j⟩

end FiniteMath.SymmQuadraticLength
