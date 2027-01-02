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

@[expose] public section

/-! # Quadratic growth under a primitive relation

Bukh's conjecture following Theorem 3 of arXiv:1508.00145v5. The first
conclusion covers all orders, with the field and the finite set fixed.
In the symmetric case the restriction then holds on both sides of the
diagonal. In the alternating case it concerns the strict upper triangle. -/

noncomputable section
namespace FiniteMath.Verification.SymmetricQuadratic
open Matrix Finset
open scoped Classical
variable {K : Type} [Field K]

/-- Integer coefficients, with their sum equal to one over the integers. -/
def Primitive (L : Finset K) : Prop :=
  ∃ z : K → ℤ, (∑ l ∈ L, z l) = 1 ∧ (∑ l ∈ L, z l • l) = 0

def Allowed (L : Finset K) (skew : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, i < j → A i j ∈ L) ∧
    ∀ i j, A j i = if skew then -A i j else A i j

section AtomsSetup

private theorem sum_signed_copies (a l : K) (z : ℤ) :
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

private theorem slots {L : Finset K} (hL : Primitive L) (nz : (0 : K) ∉ L) :
    ∃ (a : K) (w : ℕ) (c : Fin w → K) (e : Fin w → Bool), a ∈ L ∧ 0 < w ∧
      (∀ j, a + c j ∈ L) ∧ (∑ j, if e j then c j else -c j) = a := by
  obtain ⟨z, hz, hzL⟩ := hL
  obtain ⟨a, ha⟩ := Finset.nonempty_of_sum_ne_zero (hz.trans_ne one_ne_zero)
  have ha0 : a ≠ 0 := fun h => nz (h ▸ ha)
  -- Each letter l contributes |z l| copies of l - a, with the opposite sign to z l.
  let I := Σ l : L, Fin (z l.val).natAbs
  let c : I → K := fun i => i.1.val - a
  let e : I → Bool := fun i => decide (z i.1.val < 0)
  have hsum : (∑ i : I, if e i then c i else -c i) = a := by
    rw [Fintype.sum_sigma]
    change (∑ l : L, ∑ _ : Fin (z l.val).natAbs,
      if decide (z l.val < 0) then l.val - a else -(l.val - a)) = a
    simp_rw [sum_signed_copies, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_coe_sort L z, hz,
      one_smul, Finset.sum_coe_sort L (fun l => z l • l), hzL, sub_zero]
  let E := (Fintype.equivFin I).symm
  refine ⟨a, Fintype.card I, c ∘ E, e ∘ E, ha, ?_, ?_, ?_⟩
  · obtain ⟨i, _⟩ := Finset.nonempty_of_sum_ne_zero (hsum.trans_ne ha0)
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  · intro j
    simp [c]
  · exact (E.sum_comp (fun i => if e i then c i else -c i)).trans hsum

end AtomsSetup

section ProjectionSetup

/-- Assign distinct slopes to the two tests of every channel. Two distinct
points of the affine plane coincide under at most one of the projections. -/
private theorem labels (m B : ℕ) (hB : 2 ≤ B) (hm : 2*m ≤ B) :
    ∃ (q : ℕ) (p : (Fin m × Bool) → Fin (q*q) → Fin q), B ≤ q ∧ q ≤ 2*B ∧
      ∀ x y, x ≠ y → ∀ i j, p i x = p i y → p j x = p j y → i = j := by
  let d := (Nat.log 2 B).succ
  let q := 2^d
  have hBq : B ≤ q := (Nat.lt_pow_succ_log_self Nat.one_lt_two B).le
  have hqB : q ≤ 2*B := by
    have hB0 := (lt_of_lt_of_le (Nat.zero_lt_succ 1) hB).ne'
    calc
      q = 2 * 2^(Nat.log 2 B) := Nat.pow_succ'
      _ ≤ 2*B := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hB0)
  let F := GaloisField 2 d
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 d (Nat.succ_ne_zero _))
  let value : F ≃ Fin q := Fintype.equivFinOfCardEq hcard
  let point : Fin (q*q) ≃ F × F :=
    (Fintype.equivFinOfCardEq (α := F × F) (by rw [Fintype.card_prod, hcard])).symm
  have space : Fintype.card (Fin m × Bool) ≤ Fintype.card F := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard, Nat.mul_comm]
    exact hm.trans hBq
  obtain ⟨slope⟩ := Function.Embedding.nonempty_of_card_le space
  refine ⟨q, fun i x => value ((point x).1 + slope i * (point x).2), hBq, hqB, ?_⟩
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

end ProjectionSetup

section RankSetup

variable {m n q : ℕ}

private def tensor (X : Matrix (Fin m) (Fin m) K) (Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (m*n)) (Fin (m*n)) K :=
  Matrix.of fun i j => X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    Y (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

/-- Factor through the coordinates of a basis of the column space. -/
private theorem factor_through_rank (X : Matrix (Fin m) (Fin n) K) :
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
private theorem tensor_rank (X : Matrix (Fin m) (Fin m) K) (Y : Matrix (Fin n) (Fin n) K) :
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

private theorem eq_rank (p : Fin m → Fin q) :
    (Matrix.of fun i j : Fin m => if p i = p j then (1:K) else 0).rank ≤ q := by
  let I := (1 : Matrix (Fin q) (Fin q) K)
  have h : (Matrix.of fun i j : Fin m => if p i = p j then (1:K) else 0) =
      I.submatrix p p := by
    ext i j
    simp [I, Matrix.one_apply]
  rw [h]
  exact (I.rank_submatrix_le p p).trans I.rank_le_width

private theorem ones_rank (K : Type) [Field K] (m : ℕ) :
    (Matrix.of fun _ _ : Fin m => (1 : K)).rank ≤ 1 := by
  simpa using eq_rank (K := K) (fun _ : Fin m => (0 : Fin 1))

private theorem rank_add_le (X Y : Matrix (Fin m) (Fin n) K) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin X,
    ← Matrix.finrank_range_mulVecLin Y, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_smul_le (c : K) (X : Matrix (Fin m) (Fin n) K) :
    (c • X).rank ≤ X.rank := by
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    Matrix.rank_mul_le_right (c • (1 : Matrix (Fin m) (Fin m) K)) X

private theorem rank_sub_le (X Y : Matrix (Fin m) (Fin n) K) :
    (X - Y).rank ≤ X.rank + Y.rank := by
  rw [sub_eq_add_neg]
  have h : (-Y).rank ≤ Y.rank := by simpa using rank_smul_le (-1 : K) Y
  exact (rank_add_le X (-Y)).trans (Nat.add_le_add_left h _)

private theorem rank_sum_le {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin m) (Fin n) K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

end RankSetup

section GrowthSetup

/-- Doubling the requested lower bound preserves both estimates. The estimate for
`b` also allows a larger final step, with `q` up to `8 * B^2`. -/
private theorem growth_cost {B n b d w C q : ℕ}
    (hb : b + 64*w*B^4 ≤ C*n) (hd : d+w ≤ 2*w*B^2)
    (hq : 32 ≤ q) (hu : q ≤ 8*B^2) :
    q*b+2*q^2*(d+w) + 64*w*(2*B)^4 ≤ C*(q*n) := by
  have add : 2*q^2*(d+w) ≤ 32*w*q*B^4 := by
    calc
      _ ≤ 2*q^2*(2*w*B^2) := Nat.mul_le_mul_left _ hd
      _ = 4*w*q*B^2*q := by ring1
      _ ≤ 4*w*q*B^2*(8*B^2) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring1
  have next : 64*w*(2*B)^4 ≤ 32*w*q*B^4 := by
    calc
      _ = 32*w*B^4*32 := by ring1
      _ ≤ 32*w*B^4*q := Nat.mul_le_mul_left _ hq
      _ = _ := by ring1
  calc
    _ ≤ q*b + 32*w*q*B^4 + 32*w*q*B^4 :=
      Nat.add_le_add (Nat.add_le_add_left add _) next
    _ = q*(b + 64*w*B^4) := by ring1
    _ ≤ q*(C*n) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring1

private theorem growth_aux_cost {B d w q : ℕ}
    (hd : d+w ≤ 2*w*B^2) (hu : q ≤ 2*B) :
    d+w*q^2+w ≤ 2*w*(2*B)^2 := by
  calc
    _ = d+w+w*q^2 := by ring1
    _ ≤ 2*w*B^2 + w*(2*B)^2 :=
      Nat.add_le_add hd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))
    _ = 6*(w*B^2) := by ring1
    _ ≤ 8*(w*B^2) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring1

/-- Choose the largest attainable size with room for one more ordinary step.
The last step can then target the desired size to within a constant factor. -/
private theorem sizes {w : ℕ} (hw : 0 < w) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (base : P 0 1 0 0)
    (step : ∀ k n b d : ℕ, P k n b d → ∀ B : ℕ, 2 ≤ B → 2*(k*w) ≤ B →
      ∃ q : ℕ, B ≤ q ∧ q ≤ 2*B ∧ P (k+1) (q*n) (q*b+2*q^2*(d+w)) (d+w*q^2)) :
    ∃ C : ℕ, ∀ x : ℕ, 0 < x → ∃ k n b d : ℕ, P k n b d ∧ x ≤ n ∧ b ≤ C*x := by
  classical
  let A := 32*w
  let C := 64*w*A^4
  have hA : 32 ≤ A := by unfold A; omega
  refine ⟨4*C*A, ?_⟩
  intro x hx
  let y := A*x
  have hAy : A ≤ y := Nat.le_mul_of_pos_right A hx
  have hxy : x ≤ y := Nat.le_mul_of_pos_left x (by omega : 0 < A)
  let Good := fun n : ℕ => 0 < n ∧ ∃ k b d B : ℕ,
    P k n b d ∧ A ≤ B ∧ 2*(k*w) ≤ B ∧ b+64*w*B^4 ≤ C*n ∧
      d+w ≤ 2*w*B^2 ∧ B*n ≤ y
  have h1 : Good 1 := by
    refine ⟨Nat.zero_lt_one, 0, 0, 0, A, base, le_rfl, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [C]
    · rw [zero_add]
      exact (show w ≤ 2*w by omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < A)))
    · simpa using hAy
  let n := Nat.findGreatest Good y
  obtain ⟨hn,k,b,d,B,hP,hB,hkw,hb,hd,hBy⟩ : Good n :=
    Nat.findGreatest_spec (P := Good) (show 1 ≤ y by omega) h1
  have h32 : 32 ≤ B := hA.trans hB
  obtain ⟨q,hq,hqu,hPq⟩ := step k n b d hP B (by omega) hkw
  -- Another ordinary step would exceed the budget by maximality of n.
  have big : y < 2*B*(q*n) := by
    by_contra! hy
    have hqn : n < q*n := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) hn
    have hq2 : q ≤ 8*B^2 := by
      calc
        _ ≤ 2*B := hqu
        _ ≤ (8*B)*B := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring1
    have hnext : Good (q*n) := by
      refine ⟨hn.trans hqn, k+1, _, _, 2*B, hPq, ?_, ?_,
        growth_cost hb hd (h32.trans hq) hq2, growth_aux_cost hd hqu, hy⟩
      · omega
      · rw [Nat.add_mul k 1 w, Nat.one_mul]
        unfold A at hB
        omega
    have hbound : q*n ≤ y := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*B)).trans hy
    exact Nat.not_le_of_gt hqn (Nat.le_findGreatest hbound hnext)
  -- Ask for floor(y/n)+1, which lies between B and 4*B^2.
  let T := y / n + 1
  have hT : B ≤ T := (Nat.le_div_iff_mul_le hn |>.2 hBy).trans (Nat.le_succ _)
  have hTu : T ≤ 4*B^2 := by
    calc
      _ ≤ 2*B*q := (Nat.div_lt_iff_lt_mul hn).2 (by rw [Nat.mul_assoc]; exact big)
      _ ≤ 2*B*(2*B) := Nat.mul_le_mul_left _ hqu
      _ = _ := by ring1
  obtain ⟨s,hs,hsu,hPs⟩ := step k n b d hP T (by omega) (hkw.trans hT)
  have hs2 : s ≤ 8*B^2 := by omega
  have hsmall : y < T*n := (Nat.div_lt_iff_lt_mul hn).1 (Nat.lt_succ_self _)
  have hlarge : s*n ≤ 4*y := by
    have hn' : n ≤ y := (Nat.le_mul_of_pos_left _ (by omega : 0 < B)).trans hBy
    have hfloor : y / n * n ≤ y := (Nat.le_div_iff_mul_le hn).1 le_rfl
    calc
      _ ≤ 2*T*n := Nat.mul_le_mul_right _ hsu
      _ = 2*(y/n*n+n) := by unfold T; ring1
      _ ≤ 4*y := by omega
  refine ⟨k+1, s*n, _, _, hPs, hxy.trans (hsmall.le.trans (Nat.mul_le_mul_right n hs)), ?_⟩
  calc
    _ ≤ C*(s*n) := (Nat.le_add_right _ _).trans
      (growth_cost hb hd (h32.trans (hT.trans hs)) hs2)
    _ ≤ C*(4*y) := Nat.mul_le_mul_left _ hlarge
    _ = _ := by unfold y; ring1

end GrowthSetup

/-! The two bits are kept separately. In particular, no division by two is
needed even when the requested field has characteristic two. -/

private abbrev Square (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

private structure Pair (K : Type) (n : ℕ) where
  weight : K
  live : Square K n
  pos : Square K n
  neg : Square K n

variable {m n q w : ℕ}

private def fieldBit (K : Type) [Field K] (e : Bool) : K := if e then 1 else 0

/-- A local bit. For x < y it indicates e. In the alternating case only,
reversing unequal labels also complements the bit. -/
private def mark (K : Type) [Field K] (s e : Bool) (x y : Fin m) : K :=
  if x = y then 0 else if x < y ∨ s = false then fieldBit K e else 1 - fieldBit K e

private def sensitive (K : Type) [Field K] (x y : Fin m) : K := if x = y then 0 else 1

private theorem mark_bit (s e : Bool) (x y : Fin m) :
    (mark K s e x y = 0 ∨ mark K s e x y = sensitive K x y) ∧
    mark K s e y x = if s then sensitive K x y - mark K s e x y else mark K s e x y := by
  rcases lt_trichotomy x y with lt | rfl | lt
  · cases s <;> cases e <;>
      simp [mark, sensitive, fieldBit, lt, lt.ne, lt.ne', lt.not_gt]
  · simp [mark, sensitive]
  · cases s <;> cases e <;>
      simp [mark, sensitive, fieldBit, lt, lt.ne, lt.ne', lt.not_gt]

private def GoodBit (s : Bool) (D P : Square K n) : Prop :=
  ∀ i j, (P i j = 0 ∨ P i j = D i j) ∧
    P j i = if s then D i j - P i j else P i j

private def Valid (L : Finset K) (a : K) (s : Bool) (X : Pair K n) : Prop :=
  a + X.weight ∈ L ∧
    (∀ i, X.live i i = 0) ∧
    (∀ i j, X.live j i = X.live i j) ∧
    (∀ i j, X.live i j = 0 ∨ X.live i j = 1) ∧
    GoodBit s X.live X.pos ∧ GoodBit s X.live X.neg

private def value (X : Pair K n) : Square K n := X.weight • (X.pos - X.neg)

private def cost (X : Pair K n) : ℕ := X.pos.rank + X.neg.rank

private def allOnes (K : Type) [Field K] (n : ℕ) : Square K n := Matrix.of fun _ _ => 1

/-- The new coordinate supplies a signed copy of a weight. -/
private def fresh (s : Bool) (a : K) (e : Bool) (m n : ℕ) : Pair K (m*n) where
  weight := a
  live := tensor (Matrix.of (sensitive K)) (allOnes K n)
  pos := tensor (Matrix.of (mark K s e)) (allOnes K n)
  neg := tensor (Matrix.of (mark K s (!e))) (allOnes K n)

private theorem fresh_valid {L : Finset K} {a c : K} (h : a+c ∈ L)
    (s e : Bool) (m n : ℕ) : Valid L a s (fresh s c e m n) := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [fresh, tensor, sensitive]
  · intro i j
    simp only [fresh, tensor, of_apply, sensitive, allOnes, eq_comm, mul_one]
  · intro i j
    simp [fresh, tensor, sensitive, allOnes, em]
  · intro i j
    simpa only [fresh, tensor, of_apply, allOnes, mul_one] using
      mark_bit (K := K) s e (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
  · intro i j
    simpa only [fresh, tensor, of_apply, allOnes, mul_one] using
      mark_bit (K := K) s (!e) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1

/-- A bit survives where two projected labels agree. Everywhere else the
local order and the prescribed choice determine the replacement on live cells. -/
private def nextBit (s : Bool) (p : Fin m → Fin q) (e : Fin m → Fin m → Bool)
    (D P : Square K n) : Square K (m*n) :=
  tensor (Matrix.of fun x y => if p x = p y then 1 else 0) P +
    tensor (Matrix.of fun x y => if p x = p y then 0 else mark K s (e x y) x y) D

private theorem next_apply (s : Bool) (p : Fin m → Fin q) (e : Fin m → Fin m → Bool)
    (D P : Square K n) (x y : Fin m) (i j : Fin n) :
    nextBit s p e D P (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) =
      if p x = p y then P i j else mark K s (e x y) x y * D i j := by
  simp only [nextBit, Matrix.add_apply, tensor, Equiv.symm_apply_apply, of_apply]
  by_cases h : p x = p y <;> simp [h]

private theorem next_valid {s : Bool} {D P : Square K n} (p : Fin m → Fin q)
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

private def extendPair (s : Bool) (p z : Fin m → Fin q) (X : Pair K n) : Pair K (m*n) where
  weight := X.weight
  live := tensor (allOnes K m) X.live
  pos := nextBit s p (fun _ _ => true) X.live X.pos
  neg := nextBit s z (fun x y => decide (p x ≠ p y)) X.live X.neg

private theorem extend_valid {L : Finset K} {a : K} {s : Bool} {X : Pair K n}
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

private theorem same_block (s : Bool) (p z : Fin m → Fin q) (X : Pair K n)
    (x : Fin m) (i j : Fin n) :
    value (extendPair s p z X) (finProdFinEquiv (x,i)) (finProdFinEquiv (x,j)) =
      value X i j := by
  simp [value, extendPair, next_apply]

private theorem changed_block {L : Finset K} {a : K} {s : Bool} {X : Pair K n}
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
private theorem exceptional {L : Finset K} {a : K} {s : Bool} {d : ℕ}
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
private theorem ordered {x y : Fin m} {i j : Fin n}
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

private theorem base_value (s : Bool) (c : K) (e : Bool)
    {x y : Fin m} (lt : x < y) (i j : Fin n) :
    value (fresh s c e m n) (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) =
      if e then c else -c := by
  simp only [value, Matrix.smul_apply, Matrix.sub_apply, fresh, tensor,
    Equiv.symm_apply_apply, allOnes, of_apply, mul_one, smul_eq_mul]
  cases e <;> simp [mark, fieldBit, lt.ne, lt]

private theorem base_zero (s : Bool) (c : K) (e : Bool) (x : Fin m) (i j : Fin n) :
    value (fresh s c e m n) (finProdFinEquiv (x,i)) (finProdFinEquiv (x,j)) = 0 := by
  simp only [value, Matrix.smul_apply, Matrix.sub_apply, fresh, tensor,
    Equiv.symm_apply_apply, allOnes, of_apply, mul_one, smul_eq_mul]
  simp [mark]

/-- Concatenate two lists without making the indices part of the data. -/
private def joinPairs {d : ℕ} (X : Fin d → Pair K n) (Y : Fin w → Pair K n) :
    Fin (d+w) → Pair K n := fun i => Sum.elim X Y (finSumFinEquiv.symm i)

omit [Field K] in
private theorem join_sum {d : ℕ} {S : Type} [AddCommMonoid S]
    (X : Fin d → Pair K n) (Y : Fin w → Pair K n) (g : Pair K n → S) :
    ∑ i, g (joinPairs X Y i) = (∑ i, g (X i)) + ∑ i, g (Y i) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := d) (n := w)) (fun i => g (joinPairs X Y i))]
  simp only [Fintype.sum_sum_type, joinPairs, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]

private def upperOK (L : Finset K) {d : ℕ} (X : Fin d → Pair K n) : Prop :=
  ∀ i j, i < j → ∑ u, value (X u) i j ∈ L

private theorem extend_upper {L : Finset K} {a : K} {s : Bool} {d : ℕ}
    (ha : a ∈ L) (f : Fin d → Pair K n) (ok : ∀ u, Valid L a s (f u))
    (old : upperOK L f) (c : Fin w → K) (e : Fin w → Bool)
    (hsum : (∑ j, if e j then c j else -c j) = a)
    (p : (Fin d × Bool) → Fin m → Fin q)
    (unique : ∀ x y, x ≠ y → ∀ i j, p i x = p i y → p j x = p j y → i = j) :
    upperOK L (joinPairs
      (fun u => extendPair s (p (u,true)) (p (u,false)) (f u))
      (fun j => fresh s (c j) (e j) m n)) := by
  intro r t lt
  obtain ⟨⟨x,i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨y,j⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [join_sum _ _ (fun X => value X (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)))]
  rcases ordered lt with h|⟨rfl,h⟩
  · simp only [base_value s _ _ h, hsum]
    rw [add_comm]
    exact exceptional ha f ok p unique h i j
  · simp only [base_zero, same_block, sum_const_zero, add_zero]
    exact old i j h

/-! Rank accounting. The indicated mask has rank at most q. A replacement
using the original live cells costs at most q² times the live rank. -/

private theorem next_cost (s : Bool) (p : Fin m → Fin q)
    (e : Fin m → Fin m → Bool) (D P : Square K n) :
    (nextBit s p e D P).rank ≤ q * P.rank + m * D.rank := by
  unfold nextBit
  apply (rank_add_le _ _).trans
  apply Nat.add_le_add
  · exact (tensor_rank _ _).trans (Nat.mul_le_mul_right _ (eq_rank p))
  · exact (tensor_rank _ _).trans (Nat.mul_le_mul_right _ (Matrix.rank_le_width _))

private theorem extend_cost (s : Bool) (p z : Fin m → Fin q) (X : Pair K n) :
    cost (extendPair s p z X) ≤ q * cost X + 2 * m * X.live.rank := by
  unfold cost
  apply (Nat.add_le_add (next_cost s p (fun _ _ => true) X.live X.pos)
    (next_cost s z (fun x y => decide (p x ≠ p y)) X.live X.neg)).trans
  exact le_of_eq (by ring)

private theorem extend_live (s : Bool) (p z : Fin m → Fin q) (X : Pair K n) :
    (extendPair s p z X).live.rank ≤ X.live.rank := by
  have h := (tensor_rank (allOnes K m) X.live).trans
    (Nat.mul_le_mul_right _ (ones_rank K m))
  simpa only [one_mul, extendPair] using h

private theorem fresh_rank (X : Square K m) (n : ℕ) :
    (tensor X (allOnes K n)).rank ≤ m := by
  have h := (tensor_rank X (allOnes K n)).trans
    (Nat.mul_le_mul (Matrix.rank_le_width X) (ones_rank K n))
  simpa only [mul_one] using h

private theorem fresh_cost (s : Bool) (c : K) (e : Bool) (m n : ℕ) :
    cost (fresh s c e m n) ≤ 2*m := by
  rw [two_mul]
  exact Nat.add_le_add (fresh_rank _ _) (fresh_rank _ _)

/-- k coordinates, w terms per coordinate. The order is N². We track the
total rank of the stored bits and of the live indicators separately. -/
private def Built (L : Finset K) (a : K) (s : Bool) (w k N b d : ℕ) : Prop :=
  ∃ f : Fin (w*k) → Pair K (N*N),
    (∀ u, Valid L a s (f u)) ∧ upperOK L f ∧
    (∑ u, cost (f u)) ≤ b ∧ (∑ u, (f u).live.rank) ≤ d

private theorem start (L : Finset K) (a : K) (s : Bool) (w : ℕ) :
    Built L a s w 0 1 0 0 := by
  unfold Built
  rw [Nat.mul_zero, Nat.mul_one]
  refine ⟨Fin.elim0, fun u => Fin.elim0 u, ?_, by simp, by simp⟩
  intro i j h
  exact False.elim (by omega)

private theorem step {L : Finset K} {a : K} {s : Bool} (ha : a ∈ L)
    (c : Fin w → K) (e : Fin w → Bool) (hc : ∀ j, a + c j ∈ L)
    (hsum : (∑ j, if e j then c j else -c j) = a)
    (k n b d : ℕ) (built : Built L a s w k n b d)
    (B : ℕ) (hB : 2 ≤ B) (hm : 2 * (k*w) ≤ B) :
    ∃ q : ℕ, B ≤ q ∧ q ≤ 2*B ∧
      Built L a s w (k+1) (q*n) (q*b+2*q^2*(d+w)) (d+w*q^2) := by
  obtain ⟨f, hv, hu, hcost, hlive⟩ := built
  obtain ⟨q, p, hq, hq', unique⟩ := labels (w*k) B hB (by rwa [Nat.mul_comm w])
  refine ⟨q, hq, hq', ?_⟩
  unfold Built
  rw [show q*n*(q*n) = (q*q)*(n*n) by ring, Nat.mul_succ]
  let X := fun u => extendPair s (p (u,true)) (p (u,false)) (f u)
  let Y := fun j => fresh s (c j) (e j) (q*q) (n*n)
  refine ⟨joinPairs X Y, ?_, extend_upper ha f hv hu c e hsum p unique, ?_, ?_⟩
  · intro i
    unfold joinPairs
    cases finSumFinEquiv.symm i with
    | inl u => exact extend_valid (hv u) _ _
    | inr j => exact fresh_valid (hc j) s (e j) _ _
  · rw [join_sum X Y cost]
    have old : ∑ u, cost (X u) ≤ q*b + 2*(q*q)*d := by
      have h := sum_le_sum (s := univ) (fun u _ =>
        extend_cost s (p (u,true)) (p (u,false)) (f u))
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
      exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hcost) (Nat.mul_le_mul_left _ hlive))
    have new : ∑ j, cost (Y j) ≤ w*(2*(q*q)) := by
      simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
        sum_le_sum (s := univ) (fun j _ => fresh_cost s (c j) (e j) (q*q) (n*n))
    exact (Nat.add_le_add old new).trans (le_of_eq (by ring))
  · rw [join_sum X Y (fun z => z.live.rank)]
    apply Nat.add_le_add
    · exact (sum_le_sum (s := univ) (fun u _ =>
        extend_live s (p (u,true)) (p (u,false)) (f u))).trans hlive
    · have h : ∀ j, (Y j).live.rank ≤ q*q := fun _ => fresh_rank _ _
      simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_two] using
        sum_le_sum (s := univ) (fun j _ => h j)

/-- The two bits are complemented together on transposition in the
alternating model. Their difference then changes sign. -/
private theorem from_pairs {L : Finset K} {a : K} {s : Bool} {k N b d : ℕ}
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

private theorem restrict_order {L : Finset K} {s : Bool} {A : Square K m}
    (h : Allowed L s A) (hn : n ≤ m) :
    ∃ B : Square K n, Allowed L s B ∧ B.rank ≤ A.rank := by
  let j : Fin n → Fin m := Fin.castLE hn
  exact ⟨A.submatrix j j, ⟨fun i => h.1 (j i), fun i k l => h.2.1 (j i) (j k) l,
    fun i k => h.2.2 (j i) (j k)⟩, A.rank_submatrix_le j j⟩

private theorem order_bound (L : Finset K) (hL : Primitive L) (s : Bool) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ A : Square K n, Allowed L s A ∧ A.rank ^ 2 ≤ C * n := by
  by_cases hz : (0:K) ∈ L
  · refine ⟨0, fun n => ⟨0, ?_, by simp⟩⟩
    simp [Allowed, hz]
  obtain ⟨a, w, c, e, ha, hw, hc, hs⟩ := slots hL hz
  obtain ⟨C, hC⟩ := sizes hw (Built L a s w) (start _ _ _ _)
    (step ha c e hc hs)
  refine ⟨4 * C^2, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    exact ⟨0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, by simp⟩
  let x := n.sqrt + 1
  have hsqrt : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hx : x*x ≤ 4*n := by
    have h : x ≤ 2*n.sqrt := by dsimp [x]; omega
    exact (Nat.mul_le_mul h h).trans (by nlinarith [Nat.sqrt_le n])
  obtain ⟨k, N, b, d, h, hN, hb⟩ := hC x (by dsimp [x]; omega)
  obtain ⟨A, hA, hr⟩ := from_pairs h
  have nN : n ≤ N*N := (Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul hN hN)
  obtain ⟨B, hB, hsmall⟩ := restrict_order hA nN
  refine ⟨B, hB, ?_⟩
  have bound := (hsmall.trans hr).trans hb
  calc
    _ ≤ (C*x)*(C*x) := by rw [pow_two]; exact Nat.mul_le_mul bound bound
    _ = C^2 * (x*x) := by ring
    _ ≤ C^2 * (4*n) := Nat.mul_le_mul_left _ hx
    _ = _ := by ring


/-- For every order, the square of the rank is at most a constant times
the order, for either sign of the transpose rule. -/
theorem rank_bound (L : Finset K) (hL : Primitive L) :
    ∃ C : ℕ, ∀ (n : ℕ) (skew : Bool), ∃ A : Matrix (Fin n) (Fin n) K,
      Allowed L skew A ∧ A.rank ^ 2 ≤ C * n := by
  obtain ⟨U, hu⟩ := order_bound L hL false
  obtain ⟨V, hv⟩ := order_bound L hL true
  refine ⟨U+V, ?_⟩
  intro n s
  cases s
  · obtain ⟨A, h, hr⟩ := hu n
    exact ⟨A, h, hr.trans (Nat.mul_le_mul_right n (Nat.le_add_right U V))⟩
  · obtain ⟨A, h, hr⟩ := hv n
    exact ⟨A, h, hr.trans (Nat.mul_le_mul_right n (Nat.le_add_left V U))⟩

#print axioms rank_bound

/-- For every sufficiently large rank budget r, an L-matrix of order at
least r²/C exists. In addition the matrix can be taken symmetric. -/
theorem quadratic (L : Finset K) (hL : Primitive L) :
    ∃ C r₀ : ℕ, 0 < C ∧ ∀ r : ℕ, r₀ ≤ r →
      ∃ n : ℕ, r ^ 2 ≤ C * n ∧ ∃ A : Matrix (Fin n) (Fin n) K,
        (∀ i, A i i = 0) ∧ (∀ i j, i ≠ j → A i j ∈ L) ∧
          A.IsSymm ∧ A.rank ≤ r := by
  obtain ⟨C, hC⟩ := rank_bound L hL
  let B := C+1
  have pos : 0 < B := Nat.succ_pos _
  refine ⟨2*B, B, by omega, ?_⟩
  intro r hr
  let n := r^2 / B
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le pos).mpr (by nlinarith)
  have hrn : r^2 ≤ 2*B*n := by
    have rem := Nat.mod_lt (r^2) pos
    have div : r^2 % B + B*n = r^2 := Nat.mod_add_div _ _
    have h := Nat.le_mul_of_pos_right B hn
    nlinarith
  obtain ⟨A, hA, bound⟩ := hC n false
  refine ⟨n, hrn, A, hA.1, ?_, ?_, ?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact hA.2.1 i j h
    · simpa only [hA.2.2 i j, Bool.false_eq_true, ↓reduceIte] using hA.2.1 j i h
  · exact Matrix.IsSymm.ext (fun i j => hA.2.2 i j)
  · have h : A.rank^2 ≤ r^2 := bound.trans
      ((Nat.mul_le_mul_right n (Nat.le_succ C)).trans (Nat.mul_div_le (r^2) B))
    nlinarith

#print axioms quadratic

end FiniteMath.Verification.SymmetricQuadratic
