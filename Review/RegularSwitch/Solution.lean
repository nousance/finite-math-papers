module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rank-raising switches in regular binary matrices

Paper 8, Lemma 2.1. The rows and columns can be any finite nonempty index sets.
The matrix has real entries. One orientation suffices since the two columns can
be taken in either order. A move is defined by its four entries and the update
it performs, independently of the rank of either matrix. -/

noncomputable section
namespace FiniteMath.Verification.RegularSwitch

open Matrix Module Finset
open scoped Classical Matrix

variable {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- Every line contains the fraction p of ones. -/
def Regular (A : Matrix I J ℝ) (p : ℝ) : Prop :=
  (∀ i a, A i a = 0 ∨ A i a = 1) ∧
  (∀ i, ∑ a, A i a = p * Fintype.card J) ∧
  (∀ a, ∑ i, A i a = p * Fintype.card I)

def Checker (A : Matrix I J ℝ) (i j : I) (a b : J) : Prop :=
  A i a = 1 ∧ A i b = 0 ∧ A j a = 0 ∧ A j b = 1

/-- Replace the diagonal pair of ones in this two by two square by the other pair. -/
def switched (A : Matrix I J ℝ) (i j : I) (a b : J) : Matrix I J ℝ :=
  A + vecMulVec (Pi.single j 1 - Pi.single i 1) (Pi.single a 1 - Pi.single b 1)

def Move (A B : Matrix I J ℝ) : Prop :=
  ∃ i j a b, Checker A i j a b ∧ B = switched A i j a b

/-- An arbitrary sequence of exactly t legal switches. -/
def Steps (A : Matrix I J ℝ) : ℕ → Matrix I J ℝ → Prop
  | 0, B => B = A
  | t + 1, B => ∃ C, Steps A t C ∧ Move C B


omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private theorem reg_trans {A : Matrix I J ℝ} {p : ℝ} (h : Regular A p) :
    Regular Aᵀ p := ⟨fun i a => h.1 a i, h.2.2, h.2.1⟩

-- The update changes exactly the four checkerboard entries.
omit [Nonempty I] [Nonempty J] in
private theorem switched_regular {A : Matrix I J ℝ} {p : ℝ} (h : Regular A p)
    {i j : I} {a b : J} (pat : Checker A i j a b) :
    Regular (switched A i j a b) p := by
  obtain ⟨e, f, g, k⟩ := pat
  have ij : i ≠ j := by rintro rfl; exact one_ne_zero (e.symm.trans g)
  have ab : a ≠ b := by rintro rfl; exact one_ne_zero (e.symm.trans f)
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    have old := h.1 r c
    by_cases hri : r = i
    · subst r
      by_cases hca : c = a
      · subst c; simp [switched, vecMulVec_apply, ij, ab, e]
      by_cases hcb : c = b
      · subst c; simp [switched, vecMulVec_apply, ij, ab.symm, f]
      simpa [switched, vecMulVec_apply, Pi.single_apply, hca, hcb] using old
    by_cases hrj : r = j
    · subst r
      by_cases hca : c = a
      · subst c; simp [switched, vecMulVec_apply, ij.symm, ab, g]
      by_cases hcb : c = b
      · subst c; simp [switched, vecMulVec_apply, ij.symm, ab.symm, k]
      simpa [switched, vecMulVec_apply, Pi.single_apply, hca, hcb] using old
    simpa [switched, vecMulVec_apply, Pi.single_apply, hri, hrj] using old
  · intro r
    simp only [switched, Matrix.add_apply, vecMulVec_apply, sum_add_distrib, h.2.1, ← mul_sum]
    simp [sum_sub_distrib, Pi.single_apply]
  · intro c
    simp only [switched, Matrix.add_apply, vecMulVec_apply, sum_add_distrib, h.2.2, ← sum_mul]
    simp [sum_sub_distrib, Pi.single_apply]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private theorem rank_bound (A : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) :
    (A + vecMulVec u v).rank ≤ A.rank + 1 := by
  let B := vecMulVec u v
  have le := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  have b := rank_vecMulVec_le u v
  rw [← finrank_range_mulVecLin, mulVecLin_add, ← finrank_range_mulVecLin A]
  rw [← finrank_range_mulVecLin] at b
  change finrank ℝ B.mulVecLin.range ≤ 1 at b
  exact le.trans ((Nat.le.intro eq).trans (Nat.add_le_add_left b _))

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private theorem nullity (A : Matrix I J ℝ) :
    A.rank + finrank ℝ A.mulVecLin.ker = Fintype.card J := by
  simpa only [finrank_range_mulVecLin, finrank_pi] using
    A.mulVecLin.finrank_range_add_finrank_ker

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private theorem exists_null (A : Matrix I J ℝ) (hlt : A.rank < Fintype.card J) :
    ∃ y : J → ℝ, A *ᵥ y = 0 ∧ y ≠ 0 := by
  have hne : A.mulVecLin.ker ≠ ⊥ := by
    intro e
    have h := nullity A
    rw [e, finrank_bot, add_zero] at h
    exact hlt.ne h
  simpa [LinearMap.mem_ker] using (Submodule.ne_bot_iff _).mp hne

omit [Fintype I] [Nonempty I] [Nonempty J] in
private theorem switched_action (A : Matrix I J ℝ) (i j : I) (a b : J) (w : J → ℝ) :
    switched A i j a b *ᵥ w =
      A *ᵥ w + (w a - w b) • (Pi.single j 1 - Pi.single i 1 : I → ℝ) := by
  rw [switched, add_mulVec, vecMulVec_mulVec, sub_dotProduct]
  ext
  simp [mul_comm]

-- A left witness forces all new null vectors to have equal entries at a, b.
-- The right witness violates this equality, so the kernel gets strictly smaller.
omit [Nonempty I] [Nonempty J] in
private theorem strict_gain {A : Matrix I J ℝ} {i j : I} {a b : J}
    {z : I → ℝ} {y : J → ℝ}
    (hz : Aᵀ *ᵥ z = 0) (hy : A *ᵥ y = 0) (hi : z i ≠ z j) (ha : y a ≠ y b) :
    A.rank < (switched A i j a b).rank := by
  let B := switched A i j a b
  have separate : ∀ w, B *ᵥ w = 0 → w a = w b := by
    intro w hw
    have h : z ⬝ᵥ (switched A i j a b *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
    rw [switched_action, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, hz,
      zero_dotProduct, zero_add, dotProduct_smul, dotProduct_sub, dotProduct_single,
      dotProduct_single, mul_one, mul_one, smul_eq_mul] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hi.symm))
  have sub : B.mulVecLin.ker < A.mulVecLin.ker := by
    refine lt_of_le_not_ge ?_ ?_
    · intro w hw
      change B *ᵥ w = 0 at hw
      have e := separate w hw
      change A *ᵥ w = 0
      rwa [show B = switched A i j a b from rfl, switched_action, e, sub_self,
        zero_smul, add_zero] at hw
    · intro h
      exact ha (separate y (h (show y ∈ A.mulVecLin.ker from hy)))
  have loss := Submodule.finrank_lt_finrank_of_lt sub
  have l := nullity A
  have r := nullity B
  change A.rank < B.rank
  omega

/-- A deficient table with no raising move has this obstruction on each square. -/
private def Blocked (A : Matrix I J ℝ) : Prop :=
  ∀ {z : I → ℝ} {y : J → ℝ}, Aᵀ *ᵥ z = 0 → A *ᵥ y = 0 →
    ∀ {i j a b}, Checker A i j a b → y a ≠ y b → z i = z j

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private theorem blocked_trans {A : Matrix I J ℝ} (h : Blocked A) : Blocked Aᵀ := by
  intro y z hy hz a b i j pat hij
  rw [transpose_transpose] at hy
  by_contra hab
  exact hij (h hz hy (i := i) (j := j) (a := a) (b := b)
    ⟨pat.1, pat.2.2.1, pat.2.1, pat.2.2.2⟩ hab)

omit [DecidableEq I] [DecidableEq J] [Nonempty J] in
private theorem null_sum {A : Matrix I J ℝ} {p : ℝ} (h : Regular A p) (hp : 0 < p)
    {y : J → ℝ} (hy : A *ᵥ y = 0) : ∑ a, y a = 0 := by
  have eq : (p * Fintype.card I) * (∑ a, y a) = 0 := by
    calc
      _ = ∑ a, (∑ i, A i a) * y a := by simp_rw [h.2.2]; rw [mul_sum]
      _ = ∑ i, (A *ᵥ y) i := by simp_rw [sum_mul]; rw [sum_comm]; rfl
      _ = 0 := by simp [hy]
  exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero hp.ne' (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))

omit [DecidableEq J] in
private theorem not_constant {y : J → ℝ} (sum : ∑ a, y a = 0) (ne : y ≠ 0)
    (same : ∀ a b, y a = y b) : False := by
  apply ne
  funext a
  have e : (Fintype.card J : ℝ) * y a = 0 := by
    calc
      _ = ∑ _ : J, y a := by simp
      _ = 0 := (sum_congr rfl fun b _ => same a b).trans sum
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

omit [DecidableEq I] [Nonempty I] in
private theorem push_across {u v : I → ℝ} (h : ∑ i, u i = ∑ i, v i)
    (i : I) (hi : u i < v i) : ∃ j, v j < u j := by
  by_contra! no
  exact (sum_lt_sum (fun j _ => no j) ⟨i, mem_univ _, hi⟩).ne h

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
private theorem row_variation {A : Matrix I J ℝ} {p : ℝ}
    (h : Regular A p) (hp : 0 < p) (hq : p < 1) (i : I) :
    (∃ a, A i a = 0) ∧ (∃ a, A i a = 1) := by
  have c : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · by_contra! bad
    have e : ∀ a, A i a = 1 := fun a => (h.1 i a).resolve_left (bad a)
    have d := h.2.1 i
    simp [e] at d
    exact hq.ne d
  · by_contra! bad
    have e : ∀ a, A i a = 0 := fun a => (h.1 i a).resolve_right (bad a)
    have d : (∑ a, A i a) = 0 := by simp [e]
    exact (mul_pos hp c).ne' ((h.2.1 i).symm.trans d)

omit [DecidableEq I] [DecidableEq J] in
private theorem shared {A : Matrix I J ℝ} {p : ℝ}
    (h : Regular A p) (hp : 0 < p) (hq : p < 1)
    {y : J → ℝ} (hy : A *ᵥ y = 0) {a : J} (ha : y a ≠ 0) (i : I) :
    ∃ b, y a ≠ y b ∧ A i b = A i a := by
  by_contra! bad
  have matchAt : ∀ b, A i b = A i a → y b = y a := by
    intro b hba
    by_contra ne
    exact bad b (Ne.symm ne) hba
  have ev : ∑ b, A i b * y b = 0 := congrFun hy i
  have c : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  rcases h.1 i a with e|e
  · have eq : (∑ b, (1 - A i b)) * y a = 0 := by
      calc
        _ = ∑ b, (y b - A i b * y b) := by
          rw [sum_mul]
          refine sum_congr rfl ?_
          intro b _
          rcases h.1 i b with f|f
          · rw [matchAt b (f.trans e.symm), f]; ring
          · rw [f]; ring
        _ = 0 := by rw [sum_sub_distrib, ev, null_sum h hp hy, sub_zero]
    have nz := (mul_eq_zero.mp eq).resolve_right ha
    rw [sum_sub_distrib, h.2.1 i] at nz
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at nz
    exact (sub_pos.mpr (mul_lt_of_lt_one_left c hq)).ne' nz
  · have eq : (∑ b, A i b) * y a = 0 := by
      rw [sum_mul, ← ev]
      refine sum_congr rfl ?_
      intro b _
      rcases h.1 i b with f|f
      · simp [f]
      · rw [matchAt b (f.trans e.symm)]
    rw [h.2.1 i] at eq
    exact mul_ne_zero (mul_pos hp c).ne' ha eq

private theorem bit_pair {x y : ℝ} (h : x = 0 ∨ x = 1) (g : y = 0 ∨ y = 1)
    (lt : x < y) : x = 0 ∧ y = 1 := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> norm_num at *

-- Find the same two columns for the entire left kernel. If the columns
-- sharing a 0 never share a 1, compare them with a pair sharing a 1.
omit [DecidableEq I] [DecidableEq J] in
private theorem overlap {A : Matrix I J ℝ} {p : ℝ}
    (h : Regular A p) (hp : 0 < p) (hq : p < 1)
    {y : J → ℝ} (hy : A *ᵥ y = 0) (ne : y ≠ 0) :
    ∃ a b, y a ≠ y b ∧ (∃ i, A i a = 0 ∧ A i b = 0) ∧
      (∃ i, A i a = 1 ∧ A i b = 1) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp ne
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := row_variation (reg_trans h) hp hq a
  obtain ⟨b, hb, ib⟩ := shared h hp hq hy (a := a) ha i
  obtain ⟨c, hc, jc⟩ := shared h hp hq hy (a := a) ha j
  change A i a = 0 at hi
  change A j a = 1 at hj
  by_cases e : ∃ r, A r a = 1 ∧ A r b = 1
  · exact ⟨a, b, hb, ⟨i, hi, ib.trans hi⟩, e⟩
  refine ⟨a, c, hc, ?_, ⟨j, hj, jc.trans hj⟩⟩
  have edge : A j b < A j c := by
    have k : A j b = 0 := (h.1 j b).resolve_right fun t => e ⟨j, hj, t⟩
    rw [k, jc, hj]
    exact zero_lt_one
  obtain ⟨r, hlt⟩ := push_across ((h.2.2 b).trans (h.2.2 c).symm) j edge
  obtain ⟨z, o⟩ := bit_pair (h.1 r c) (h.1 r b) hlt
  exact ⟨r, (h.1 r a).resolve_right fun t => e ⟨r, t, o⟩, z⟩

omit [DecidableEq I] [Nonempty I] [DecidableEq J] [Nonempty J] in
private theorem across_same {A : Matrix I J ℝ} {p : ℝ} (h : Regular A p)
    (stuck : Blocked A) {z : I → ℝ} {y : J → ℝ} (hz : Aᵀ *ᵥ z = 0)
    (hy : A *ᵥ y = 0) {a b : J} (hab : y a ≠ y b)
    {i j : I} (ia : A i a = 0) (ib : A i b = 0)
    (ja : A j a = 1) (jb : A j b = 1) : z i = z j := by
  have lt : A i a < A j a := by rw [ia, ja]; exact zero_lt_one
  obtain ⟨c, hc⟩ := push_across ((h.2.1 i).trans (h.2.1 j).symm) a lt
  obtain ⟨jc, ic⟩ := bit_pair (h.1 j c) (h.1 i c) hc
  by_cases ca : y c = y a
  · exact stuck hz hy (i := i) (j := j) (a := c) (b := b)
      ⟨ic, ib, jc, jb⟩ (ca ▸ hab)
  exact stuck hz hy (i := i) (j := j) (a := c) (b := a) ⟨ic, ia, jc, ja⟩ ca

omit [DecidableEq J] [Nonempty J] [DecidableEq I] [Nonempty I] in
private theorem across_different {A : Matrix I J ℝ} {p : ℝ} (h : Regular A p)
    (stuck : Blocked A) {z : I → ℝ} {y : J → ℝ} (hz : Aᵀ *ᵥ z = 0)
    (hy : A *ᵥ y = 0) {a b : J} (hab : y a ≠ y b) {i j : I}
    (hi : A i a ≠ A i b) (hj : A j a ≠ A j b) : z i = z j := by
  have bridge : ∀ r, A r a = 1 → A r b = 0 → ∀ s, A s a ≠ A s b → z r = z s := by
    intro r ra rb s hs
    rcases h.1 s a with sa|sa
    · have sb : A s b = 1 := (h.1 s b).resolve_left (fun e => hs (sa.trans e.symm))
      exact stuck hz hy (i := r) (j := s) (a := a) (b := b) ⟨ra, rb, sa, sb⟩ hab
    have sb : A s b = 0 := (h.1 s b).resolve_right (fun e => hs (sa.trans e.symm))
    obtain ⟨u, hu⟩ := push_across ((h.2.2 b).trans (h.2.2 a).symm) s
      (by rw [sb, sa]; exact zero_lt_one)
    obtain ⟨ua, ub⟩ := bit_pair (h.1 u a) (h.1 u b) hu
    exact (stuck hz hy (i := r) (j := u) (a := a) (b := b) ⟨ra, rb, ua, ub⟩ hab).trans
      (stuck hz hy (i := s) (j := u) (a := a) (b := b) ⟨sa, sb, ua, ub⟩ hab).symm
  rcases lt_or_gt_of_ne hi with lt|lt
  · obtain ⟨r, hr⟩ := push_across ((h.2.2 a).trans (h.2.2 b).symm) i lt
    obtain ⟨rb, ra⟩ := bit_pair (h.1 r b) (h.1 r a) hr
    exact (bridge r ra rb i hi).symm.trans (bridge r ra rb j hj)
  obtain ⟨ib, ia⟩ := bit_pair (h.1 i b) (h.1 i a) lt
  exact bridge i ia ib j hj

/-- All left null vectors respect the same partition, including the zero vector. -/
private def Partition (A : Matrix I J ℝ) (a b : J) : Prop :=
  ∀ {z}, Aᵀ *ᵥ z = 0 → ∀ i j, (A i a = A i b ↔ A j a = A j b) → z i = z j

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private theorem partition_of_pair {A : Matrix I J ℝ} {p : ℝ} (h : Regular A p)
    (stuck : Blocked A) {y : J → ℝ} (hy : A *ᵥ y = 0)
    {a b : J} (hab : y a ≠ y b)
    (flip : ∀ i, A i a = A i b → ∃ j, A j a = A j b ∧ A i a ≠ A j a) :
    Partition A a b := by
  intro z hz i j cond
  by_cases hi : A i a = A i b
  · have hj := cond.mp hi
    have join : ∀ l r, A l a = A l b → A r a = A r b → A l a ≠ A r a → z l = z r := by
      intro l r hl hr ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · obtain ⟨f, g⟩ := bit_pair (h.1 l a) (h.1 r a) lt
        exact across_same h stuck hz hy hab f (hl.symm.trans f) g (hr.symm.trans g)
      obtain ⟨f, g⟩ := bit_pair (h.1 r a) (h.1 l a) lt
      exact (across_same h stuck hz hy hab f (hr.symm.trans f) g (hl.symm.trans g)).symm
    by_cases d : A i a = A j a
    · obtain ⟨l, hl, hle⟩ := flip i hi
      exact (join i l hi hl hle).trans (join j l hj hl (by rwa [← d])).symm
    exact join i j hi hj d
  exact across_different h stuck hz hy hab hi (fun e => hi (cond.mpr e))

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
private theorem no_zero_coordinate {A : Matrix I J ℝ} {p : ℝ} (h : Regular A p) (hp : 0 < p)
    {a b : J} (part : Partition A a b) {z : I → ℝ}
    (hz : Aᵀ *ᵥ z = 0) (ne : z ≠ 0) (i : I) : z i ≠ 0 := by
  intro hi
  obtain ⟨u, hu⟩ := Function.ne_iff.mp ne
  change z u ≠ 0 at hu
  have id : ∀ j, z j ^ 2 = z u * z j := by
    intro j
    by_cases aij : A i a = A i b ↔ A j a = A j b
    · rw [← part hz i j aij, hi]; ring
    have auj : A u a = A u b ↔ A j a = A j b := by
      by_contra bad
      have same : A u a = A u b ↔ A i a = A i b := by tauto
      exact hu ((part hz _ _ same).trans hi)
    rw [← part hz u j auj, sq]
  have sqs : ∑ j, z j ^ 2 = 0 := by
    simp_rw [id]
    rw [← mul_sum, null_sum (reg_trans h) hp hz, mul_zero]
  have u0 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).mp sqs u (mem_univ _)
  exact (pow_ne_zero 2 hu) u0

-- The two-valued obstruction forces half density. On the rows where
-- columns a and b disagree their sum is one. Elsewhere z is constant.
omit [DecidableEq I] [DecidableEq J] in
private theorem half_partition {A : Matrix I J ℝ} {p : ℝ} (h : Regular A p)
    (hp : 0 < p) (hq : p < 1) (stuck : Blocked A)
    {z : I → ℝ} {y : J → ℝ} (hz : Aᵀ *ᵥ z = 0) (nz : z ≠ 0)
    (hy : A *ᵥ y = 0) (ny : y ≠ 0) :
    p = 1 / 2 ∧ ∃ a b, y a ≠ y b ∧ Partition A a b ∧
      (∃ i, A i a = 0 ∧ A i b = 0) ∧ (∃ i, A i a = 1 ∧ A i b = 1) := by
  obtain ⟨a, b, hab, ⟨x, x1, x2⟩, ⟨w, w1, w2⟩⟩ := overlap h hp hq hy ny
  have part : Partition A a b := partition_of_pair h stuck hy hab (by
    intro i _
    rcases h.1 i a with e|e
    · exact ⟨w, w1.trans w2.symm, by rw [e, w1]; exact zero_ne_one⟩
    exact ⟨x, x1.trans x2.symm, by rw [e, x1]; exact one_ne_zero⟩)
  refine ⟨?_, a, b, hab, part, ⟨x, x1, x2⟩, w, w1, w2⟩
  have val := no_zero_coordinate h hp part hz nz x
  have eq : ∀ i, A i a * z i + A i b * z i - z i = (A i a + A i b - 1) * z x := by
    intro i
    by_cases s : A i a = A i b
    · rw [part hz i x (iff_of_true s (x1.trans x2.symm))]; ring
    rcases h.1 i a with e|e
    · have g := (h.1 i b).resolve_left (fun f => s (e.trans f.symm))
      rw [e, g]; ring
    have g := (h.1 i b).resolve_right (fun f => s (e.trans f.symm))
    rw [e, g]; ring
  have az : ∑ i, A i a * z i = 0 := congrFun hz a
  have bz : ∑ i, A i b * z i = 0 := congrFun hz b
  have total := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [sum_sub_distrib, sum_add_distrib, az, bz, null_sum (reg_trans h) hp hz, ← sum_mul,
    sum_sub_distrib, sum_add_distrib, h.2.2 a, h.2.2 b] at total
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, add_zero, sub_zero] at total
  have e := (mul_eq_zero.mp total.symm).resolve_right val
  have cancel : (2*p - 1) * (Fintype.card I : ℝ) = 0 := by linarith
  have c : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  linarith [(mul_eq_zero.mp cancel).resolve_right c.ne']

omit [DecidableEq J] [Nonempty J] [DecidableEq I] [Nonempty I] in
private theorem half_flip {A : Matrix I J ℝ} (h : Regular A (1/2))
    (a b : J) (i : I) (same : A i a = A i b) :
    ∃ j, A j a = A j b ∧ A i a ≠ A j a := by
  have sum : ∑ r, A r a = ∑ r, (1 - A r b) := by
    rw [sum_sub_distrib, h.2.2 a, h.2.2 b]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    ring
  rcases h.1 i a with e|e
  · obtain ⟨j, hj⟩ := push_across sum i (by simp [← same, e])
    have he : A j a = 1 ∧ A j b = 1 := by
      rcases h.1 j a with f|f <;> rcases h.1 j b with g|g <;> simp [f, g] at hj ⊢
      exact (not_lt.mpr zero_le_one) hj
    exact ⟨j, he.1.trans he.2.symm, by rw [e, he.1]; exact zero_ne_one⟩
  · obtain ⟨j, hj⟩ := push_across sum.symm i (by simp [← same, e])
    have he : A j a = 0 ∧ A j b = 0 := by
      rcases h.1 j a with f|f <;> rcases h.1 j b with g|g <;> simp [f, g] at hj ⊢
      exact (not_lt.mpr zero_le_one) hj
    exact ⟨j, he.1.trans he.2.symm, by rw [e, he.1]; exact one_ne_zero⟩

-- At half density the same partition argument works for every pair
-- across the levels of y, so knowing one entry determines the other.
omit [DecidableEq I] [DecidableEq J] in
private theorem read_column {A : Matrix I J ℝ} (h : Regular A (1/2)) (stuck : Blocked A)
    {z : I → ℝ} {y : J → ℝ} (hz : Aᵀ *ᵥ z = 0) (nz : z ≠ 0)
    (hy : A *ᵥ y = 0) {a b : J} (hab : y a ≠ y b)
    {i j : I} (zij : z i = z j) (agree : A i a = A j a) : A i b = A j b := by
  have part : Partition A a b := partition_of_pair h stuck hy hab (half_flip h a b)
  have iff : A i a = A i b ↔ A j a = A j b := by
    by_contra diff
    have all : ∀ u, z u = z i := by
      intro u
      by_cases e : A u a = A u b ↔ A i a = A i b
      · exact part hz _ _ e
      exact (part hz u j (by tauto)).trans zij.symm
    exact not_constant (null_sum (reg_trans h) (by norm_num) hz) nz
      (fun r s => (all r).trans (all s).symm)
  rw [← agree] at iff
  rcases h.1 i a with e|e <;> rcases h.1 i b with f|f <;>
    rcases h.1 j b with g|g <;> simp [e, f, g] at iff ⊢

omit [DecidableEq J] in
private theorem distinguish {A : Matrix I J ℝ} (h : Regular A (1/2)) (stuck : Blocked A)
    {z : I → ℝ} {y : J → ℝ} (hz : Aᵀ *ᵥ z = 0) (nz : z ≠ 0)
    (hy : A *ᵥ y = 0) {a b : J} (hab : y a ≠ y b) (part : Partition A a b)
    (i j : I) (ha : A i a = A j a) (hb : A i b = A j b) : i = j := by
  have ij : A i a = A i b ↔ A j a = A j b := by rw [ha, hb]
  have zij := part hz i j ij
  have same : ∀ c, A i c = A j c := by
    intro c
    by_cases eq : y a = y c
    · exact read_column h stuck hz nz hy (eq ▸ hab.symm) zij hb
    exact read_column h stuck hz nz hy eq zij ha
  by_contra ne
  let v : I → ℝ := Pi.single i 1 - Pi.single j 1
  have kill : Aᵀ *ᵥ v = 0 := by
    funext c
    change (fun r => A r c) ⬝ᵥ (Pi.single i 1 - Pi.single j 1) = (0 : ℝ)
    rw [dotProduct_sub, dotProduct_single, dotProduct_single, same c, sub_self]
  have contradiction := part kill i j ij
  norm_num [v, Pi.single_apply, ne, Ne.symm ne] at contradiction

-- In the obstructed case the four possible patterns are all present and
-- no pattern can repeat. Evaluation at one row embeds the kernel into ℝ.
omit [DecidableEq J] in
private theorem four_rows {A : Matrix I J ℝ} (h : Regular A (1/2)) (stuck : Blocked A)
    {z : I → ℝ} {y : J → ℝ} (hz : Aᵀ *ᵥ z = 0) (nz : z ≠ 0)
    (hy : A *ᵥ y = 0) (ny : y ≠ 0) :
    Fintype.card I = 4 ∧ 3 ≤ A.rank := by
  obtain ⟨_, a, b, hab, part, ⟨x, x0, x1⟩, ⟨w, w0, w1⟩⟩ :=
    half_partition h (by norm_num) (by norm_num) stuck hz nz hy ny
  have diff : ∃ r, A r a ≠ A r b := by
    by_contra! all
    exact not_constant (null_sum (reg_trans h) (by norm_num) hz) nz
      (fun i j => part hz i j (iff_of_true (all i) (all j)))
  have alt : (∃ r, A r a = 0 ∧ A r b = 1) ∧ (∃ r, A r a = 1 ∧ A r b = 0) := by
    obtain ⟨r, d⟩ := diff
    rcases lt_or_gt_of_ne d with lt|lt
    · obtain ⟨s, st⟩ := push_across ((h.2.2 a).trans (h.2.2 b).symm) r lt
      exact ⟨⟨r, bit_pair (h.1 r a) (h.1 r b) lt⟩, s,
        (bit_pair (h.1 s b) (h.1 s a) st).symm⟩
    obtain ⟨s, st⟩ := push_across ((h.2.2 b).trans (h.2.2 a).symm) r lt
    exact ⟨⟨s, bit_pair (h.1 s a) (h.1 s b) st⟩, r,
      (bit_pair (h.1 r b) (h.1 r a) lt).symm⟩
  let code : I → Bool × Bool := fun r => (decide (A r a = 1), decide (A r b = 1))
  have inj : Function.Injective code := by
    intro i j e
    have eq : ∀ c, decide (A i c = 1) = decide (A j c = 1) → A i c = A j c := by
      intro c test
      rcases h.1 i c with f|f <;> rcases h.1 j c with g|g <;> simp [f, g] at test ⊢
    exact distinguish h stuck hz nz hy hab part i j
      (eq a (congrArg Prod.fst e)) (eq b (congrArg Prod.snd e))
  have surj : Function.Surjective code := by
    obtain ⟨⟨l, l0, l1⟩, r, r1, r0⟩ := alt
    rintro ⟨u, v⟩
    cases u <;> cases v
    · exact ⟨x, by simp [code, x0, x1]⟩
    · exact ⟨l, by simp [code, l0, l1]⟩
    · exact ⟨r, by simp [code, r0, r1]⟩
    · exact ⟨w, by simp [code, w0, w1]⟩
  have card : Fintype.card I = 4 := by
    simpa using Fintype.card_congr (Equiv.ofBijective code ⟨inj, surj⟩)
  let ev : Aᵀ.mulVecLin.ker →ₗ[ℝ] ℝ :=
    (LinearMap.proj x).comp Aᵀ.mulVecLin.ker.subtype
  have hi : Function.Injective ev := by
    intro u v e
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra ne
    have ker : Aᵀ *ᵥ (u.val - v.val) = 0 := (u - v).property
    have t := no_zero_coordinate h (by norm_num) part ker ne x
    exact t (sub_eq_zero.mpr e)
  have l := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at l
  have r := nullity Aᵀ
  rw [rank_transpose, card] at r
  exact ⟨card, by omega⟩

omit [Nonempty I] [Nonempty J] in
/-- A move preserves both margins and can increase the rank by at most one. -/
theorem move_bound {A B : Matrix I J ℝ} {p : ℝ} (hA : Regular A p) (h : Move A B) :
    Regular B p ∧ B.rank ≤ A.rank + 1 := by
  obtain ⟨i, j, a, b, pat, rfl⟩ := h
  exact ⟨switched_regular hA pat, rank_bound A _ _⟩

#print axioms move_bound

/-- Existence of a rank-raising move, excluding only the exceptional triple. -/
theorem raise_one {A : Matrix I J ℝ} {p : ℝ} (hA : Regular A p)
    (hp : 0 < p) (hq : p < 1)
    (hdef : A.rank < min (Fintype.card I) (Fintype.card J))
    (hex : ¬(Fintype.card I = 4 ∧ Fintype.card J = 4 ∧ p = 1 / 2 ∧ A.rank = 3)) :
    ∃ B, Move A B ∧ Regular B p ∧ B.rank = A.rank + 1 := by
  by_contra bad
  have stuck : Blocked A := by
    intro z y hz hy i j a b pat ab
    by_contra ij
    have lt := strict_gain hz hy ij ab
    have mv : Move A (switched A i j a b) := ⟨i, j, a, b, pat, rfl⟩
    obtain ⟨reg, le⟩ := move_bound hA mv
    exact bad ⟨_, mv, reg, by omega⟩
  obtain ⟨hI, hJ⟩ := lt_min_iff.mp hdef
  obtain ⟨z, hz, nz⟩ := exists_null Aᵀ (by rwa [rank_transpose])
  obtain ⟨y, hy, ny⟩ := exists_null A hJ
  have half := (half_partition hA hp hq stuck hz nz hy ny).1
  subst p
  obtain ⟨i, lo⟩ := four_rows hA stuck hz nz hy ny
  have j := (four_rows (reg_trans hA) (blocked_trans stuck)
    (y := z) (z := y) (by rw [transpose_transpose]; exact hy) ny hz nz).1
  exact hex ⟨i, j, rfl, by omega⟩

#print axioms raise_one

/-- The exact distance to any higher rank outside the exceptional margin class. -/
theorem shortest {A : Matrix I J ℝ} {p : ℝ} (hA : Regular A p)
    (hp : 0 < p) (hq : p < 1)
    (hex : ¬(Fintype.card I = 4 ∧ Fintype.card J = 4 ∧ p = 1 / 2))
    {r : ℕ} (lo : A.rank ≤ r) (hi : r ≤ min (Fintype.card I) (Fintype.card J)) :
    (∃ B, Steps A (r - A.rank) B ∧ Regular B p ∧ B.rank = r) ∧
    (∀ t B, Steps A t B → B.rank = r → r - A.rank ≤ t) := by
  constructor
  · have grow : ∀ t, A.rank + t ≤ min (Fintype.card I) (Fintype.card J) →
        ∃ B, Steps A t B ∧ Regular B p ∧ B.rank = A.rank + t := by
      intro t
      induction t with
      | zero => exact fun _ => ⟨A, by simp [Steps], hA, rfl⟩
      | succ t ih =>
        intro bound
        obtain ⟨C, path, hC, rankC⟩ := ih (by omega)
        obtain ⟨B, move, hB, rankB⟩ := raise_one hC hp hq (by omega)
          (fun ⟨i, j, e, _⟩ => hex ⟨i, j, e⟩)
        exact ⟨B, by rw [Steps]; exact ⟨C, path, move⟩, hB, by omega⟩
    obtain ⟨B, path, hB, rankB⟩ := grow (r - A.rank) (by omega)
    exact ⟨B, path, hB, by omega⟩
  · have any_path : ∀ t B, Steps A t B → Regular B p ∧ B.rank ≤ A.rank + t := by
      intro t
      induction t with
      | zero =>
        intro B path
        rw [Steps] at path
        subst B
        exact ⟨hA, le_rfl⟩
      | succ t ih =>
        intro B path
        rw [Steps] at path
        obtain ⟨C, prev, mv⟩ := path
        obtain ⟨hC, le⟩ := ih C prev
        obtain ⟨hB, step⟩ := move_bound hC mv
        exact ⟨hB, by omega⟩
    intro t B path rankB
    have := (any_path t B path).2
    omega

#print axioms shortest

/-- In the exceptional class full rank is impossible. -/
theorem four_exception (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : Regular A (1/2)) : A.rank ≤ 3 := by
  obtain ⟨bit, rows, cols⟩ := hA
  norm_num at rows cols
  let common (i : Fin 4) := ∑ j, A 0 j * A i j
  have two : common 0 = 2 := by
    refine Eq.trans ?_ (rows 0)
    refine sum_congr rfl ?_
    intro j _
    rcases bit 0 j with h|h <;> simp [h]
  have total : ∑ i, common i = 4 := by
    dsimp only [common]
    rw [sum_comm]
    simp_rw [← mul_sum, cols]
    rw [← sum_mul, rows]
    norm_num
  have some_row : ∃ i, common i < 1 := by
    by_contra! no
    have lt := sum_lt_sum (s := univ) (f := fun _ => (1 : ℝ)) (g := common)
      (fun i _ => no i) ⟨0, mem_univ _, by rw [two]; norm_num⟩
    norm_num [total] at lt
  obtain ⟨i, hi⟩ := some_row
  have bound : ∀ j ∈ (univ : Finset (Fin 4)), A 0 j + A i j ≤ 1 := by
    have nn : ∀ j ∈ (univ : Finset (Fin 4)), 0 ≤ A 0 j * A i j := by
      intro j _
      rcases bit 0 j with h|h <;> rcases bit i j with k|k <;> simp [h, k]
    intro j hj
    have u := lt_of_le_of_lt (single_le_sum nn hj) hi
    rcases bit 0 j with h|h <;> rcases bit i j with k|k <;> simp [h, k] at u ⊢
  have comp : ∀ j, A 0 j + A i j = 1 := by
    have eq : ∑ j, (A 0 j + A i j) = ∑ _ : Fin 4, (1 : ℝ) := by
      rw [sum_add_distrib, rows, rows]; norm_num
    exact fun j => (sum_eq_sum_iff_of_le bound).mp eq j (mem_univ _)
  let v : Fin 4 → ℝ := Pi.single 0 2 + Pi.single i 2 - fun _ => 1
  have nz : v ≠ 0 := by
    intro vz
    have h := congrFun vz 0
    simp only [v, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Pi.zero_apply] at h
    split_ifs at h <;> norm_num at h
  have kernel : Aᵀ *ᵥ v = 0 := by
    funext j
    change (fun a => A a j) ⬝ᵥ v = (0 : ℝ)
    dsimp only [v]
    rw [dotProduct_sub, dotProduct_add, dotProduct_single, dotProduct_single]
    simp only [dotProduct, mul_one, cols]
    linarith [comp j]
  have gt : (⊥ : Submodule ℝ (Fin 4 → ℝ)) < Aᵀ.mulVecLin.ker :=
    lt_of_le_not_ge bot_le (fun le => nz (le (show v ∈ Aᵀ.mulVecLin.ker from kernel)))
  have pos := Submodule.finrank_lt_finrank_of_lt gt
  have eq := nullity Aᵀ
  rw [rank_transpose, Fintype.card_fin] at eq
  rw [finrank_bot] at pos
  omega

#print axioms four_exception

end FiniteMath.Verification.RegularSwitch
