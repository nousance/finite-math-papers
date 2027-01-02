module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The largest rank-one neighborhoods of binary tables

Paper 8, The largest rank balls in regular binary matrices, Theorem 6.1.
We count nontrivial moves. The ball itself contains the center as well. -/

noncomputable section
namespace FiniteMath.Verification.RegularBalls

open Finset
open scoped Classical

abbrev Board (ι : Type) := ι → ι → Bool

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def row (X : Board ι) (i : ι) : Finset ι := univ.filter (fun j => X i j = true)
def col (X : Board ι) (j : ι) : Finset ι := univ.filter (fun i => X i j = true)

def Regular (X : Board ι) (d : ℕ) : Prop :=
  (∀ i, (row X i).card = d) ∧ (∀ j, (col X j).card = d)

def Blocks (X : Board ι) : Prop :=
  ∀ i j, row X i = row X j ∨ Disjoint (row X i) (row X j)

def realTable (X : Board ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if X i j then 1 else 0

def changes (X : Board ι) (d : ℕ) : Finset (Board ι) :=
  univ.filter fun Y => Regular Y d ∧ Y ≠ X ∧ (realTable Y - realTable X).rank ≤ 1

/- An oriented move is a pair of row sets and a pair of column sets.
Use the columns in the reverse order from the paper's Y−X sign convention
so the original table has ones on matching pairs of sets. -/
abbrev Box (ι : Type) := (Finset ι × Finset ι) × Finset ι × Finset ι
abbrev Frame (ι : Type) := (ι × ι) × ι × ι

def Good (X : Board ι) (p : Box ι) : Prop :=
  p.1.1.Nonempty ∧ p.2.1.Nonempty ∧
  p.1.1.card = p.1.2.card ∧ p.2.1.card = p.2.2.card ∧
  Disjoint p.1.1 p.1.2 ∧ Disjoint p.2.1 p.2.2 ∧
  (∀ i ∈ p.1.1, ∀ j ∈ p.2.1, X i j = true) ∧
  (∀ i ∈ p.1.1, ∀ j ∈ p.2.2, X i j = false) ∧
  (∀ i ∈ p.1.2, ∀ j ∈ p.2.1, X i j = false) ∧
  (∀ i ∈ p.1.2, ∀ j ∈ p.2.2, X i j = true)

def boxes (X : Board ι) : Finset (Box ι) :=
  univ.filter (Good X)

def update (X : Board ι) (p : Box ι) : Board ι :=
  fun i j => if (i ∈ p.1.1 ∨ i ∈ p.1.2) ∧ (j ∈ p.2.1 ∨ j ∈ p.2.2)
             then !X i j else X i j

def framed (X : Board ι) (a : Frame ι) : Prop :=
  X a.1.1 a.2.1 = true ∧ X a.1.1 a.2.2 = false ∧
  X a.1.2 a.2.1 = false ∧ X a.1.2 a.2.2 = true

def frames (X : Board ι) : Finset (Frame ι) :=
  univ.filter (framed X)

def through (p : Box ι) (a : Frame ι) : Prop :=
  a.1.1 ∈ p.1.1 ∧ a.1.2 ∈ p.1.2 ∧ a.2.1 ∈ p.2.1 ∧ a.2.2 ∈ p.2.2

def sized (X : Board ι) (k l : ℕ) : Finset (Box ι) :=
  (boxes X).filter fun p => p.1.1.card = k ∧ p.2.1.card = l

def extensions (X : Board ι) (k l : ℕ) (a : Frame ι) : Finset (Box ι) :=
  (sized X k l).filter (fun p => through p a)

/- From a rectangle to a change, and back using a nonzero pivot. -/
private def legalSign (s t : Finset ι) (i : ι) : ℝ :=
  (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)

private lemma legalSign_sum {s t : Finset ι} (h : s.card = t.card) :
    ∑ i, legalSign s t i = 0 := by
  simp [legalSign, sum_sub_distrib, h]

omit [Fintype ι] in
/-- The four rectangles change by the outer product of two signed indicators. -/
private lemma legalFactor (X : Board ι) (p : Box ι) (hp : Good X p) :
    realTable (update X p) - realTable X =
      Matrix.vecMulVec (legalSign p.1.2 p.1.1) (legalSign p.2.1 p.2.2) := by
  obtain ⟨_, _, _, _, hI, hJ, h11, h12, h21, h22⟩ := hp
  ext i j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, realTable, Matrix.of_apply,
    update, legalSign]
  by_cases hr : i ∈ p.1.1 ∨ i ∈ p.1.2
  · by_cases hc : j ∈ p.2.1 ∨ j ∈ p.2.2
    · rcases hr with hi | hi <;> rcases hc with hj | hj
      · simp [hi, hj, disjoint_left.mp hI hi, disjoint_left.mp hJ hj, h11 i hi j hj]
      · simp [hi, hj, disjoint_left.mp hI hi, disjoint_left.mp hJ.symm hj, h12 i hi j hj]
      · simp [hi, hj, disjoint_left.mp hI.symm hi, disjoint_left.mp hJ hj, h21 i hi j hj]
      · simp [hi, hj, disjoint_left.mp hI.symm hi, disjoint_left.mp hJ.symm hj, h22 i hi j hj]
    · simp [(not_or.mp hc).1, (not_or.mp hc).2]
  · simp [(not_or.mp hr).1, (not_or.mp hr).2]

private theorem update_mem (X : Board ι) (d : ℕ) (hX : Regular X d)
    (p : Box ι) (hp : Good X p) : update X p ∈ changes X d := by
  have hf := legalFactor X p hp
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hI, hJ, _, _, h11, _⟩ := hp
  refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    have h := congrArg (fun M : Matrix ι ι ℝ => ∑ b, M a b) hf
    simp only [Matrix.sub_apply, sum_sub_distrib, Matrix.vecMulVec_apply,
      ← mul_sum, legalSign_sum hJ, mul_zero, realTable, Matrix.of_apply, sum_boole] at h
    exact (Nat.cast_injective (sub_eq_zero.mp h)).trans (hX.1 a)
  · intro b
    have h := congrArg (fun M : Matrix ι ι ℝ => ∑ a, M a b) hf
    simp only [Matrix.sub_apply, sum_sub_distrib, Matrix.vecMulVec_apply,
      ← sum_mul, legalSign_sum hI.symm, zero_mul, realTable, Matrix.of_apply, sum_boole] at h
    exact (Nat.cast_injective (sub_eq_zero.mp h)).trans (hX.2 b)
  · intro heq
    have e := congrFun (congrFun heq i) j
    simp [update, hi, hj, h11 i hi j hj] at e
  · rw [hf]
    exact Matrix.rank_vecMulVec_le _ _

omit [DecidableEq ι] in
/-- Every two by two minor vanishes, also when an index is repeated. -/
private theorem factor_minor (M : Matrix ι ι ℝ) (h : M.rank ≤ 1) (r c i j : ι) :
    M r c * M i j = M r j * M i c := by
  let N := M.submatrix ![r, i] ![c, j]
  have hr : N.rank ≤ 1 := (M.rank_submatrix_le _ _).trans h
  have hd : N.det = 0 := by
    by_contra hn
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hr
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hr
  rw [Matrix.det_fin_two] at hd
  exact sub_eq_zero.mp hd

private theorem factor_pivot (X Y : Board ι) (d : ℕ)
    (hx : Regular X d) (hy : Regular Y d) (hne : Y ≠ X) :
    ∃ r c, X r c = true ∧ Y r c = false := by
  have hr : ¬ ∀ i, row X i = row Y i := by
    intro he
    apply hne
    funext i j
    apply Bool.eq_iff_iff.mpr
    simpa only [row, mem_filter, mem_univ, true_and] using
      (show j ∈ row Y i ↔ j ∈ row X i by rw [he i])
  obtain ⟨r, h⟩ := not_forall.mp hr
  have hs : ¬ row X r ⊆ row Y r :=
    fun sub => h (eq_of_subset_of_card_le sub (by rw [hx.1 r, hy.1 r]))
  obtain ⟨c, hc⟩ := sdiff_nonempty.mpr hs
  exact ⟨r, c, by simpa [row] using hc⟩

omit [Fintype ι] in
private theorem factor_disjoint (s t : Finset ι) : Disjoint (s \ t) (t \ s) :=
  disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1

private theorem represents (X : Board ι) (d : ℕ) (hX : Regular X d)
    (Y : Board ι) (hY : Y ∈ changes X d) :
    ∃ p : Box ι, Good X p ∧ update X p = Y := by
  obtain ⟨hy, hne, hrank⟩ := (mem_filter.mp hY).2
  obtain ⟨r, c, hp⟩ := factor_pivot X Y d hX hy hne
  let M := realTable Y - realTable X
  have signs (i j : ι) :
      (M i j = -1 ↔ X i j = true ∧ Y i j = false) ∧
      (M i j = 1 ↔ Y i j = true ∧ X i j = false) ∧
      ((M i j = -1 ∨ M i j = 1) ↔ M i j ≠ 0) ∧
      (M i j ≠ 0 ↔ X i j ≠ Y i j) := by
    cases hx : X i j <;> cases hz : Y i j <;> norm_num [M, realTable, hx, hz]
  have pivot : M r c = -1 := (signs r c).1.mpr hp
  have entry (i j : ι) : M i j = -(M r j * M i c) := by
    have h := factor_minor M hrank r c i j
    rw [pivot, neg_one_mul] at h
    exact neg_eq_iff_eq_neg.mp h
  -- On the pivot column and row, separate removed ones from inserted ones.
  let A := col X c \ col Y c
  let B := col Y c \ col X c
  let C := row X r \ row Y r
  let D := row Y r \ row X r
  have hA (i : ι) : i ∈ A ↔ M i c = -1 := by simp [A, col, (signs i c).1]
  have hB (i : ι) : i ∈ B ↔ M i c = 1 := by simp [B, col, (signs i c).2.1]
  have hC (j : ι) : j ∈ C ↔ M r j = -1 := by simp [C, row, (signs r j).1]
  have hD (j : ι) : j ∈ D ↔ M r j = 1 := by simp [D, row, (signs r j).2.1]
  refine ⟨((A, B), C, D), ?_, ?_⟩
  · refine ⟨⟨r, (hA r).mpr pivot⟩, ⟨c, (hC c).mpr pivot⟩,
      card_sdiff_comm ((hX.2 c).trans (hy.2 c).symm),
      card_sdiff_comm ((hX.1 r).trans (hy.1 r).symm),
      factor_disjoint _ _, factor_disjoint _ _, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      exact ((signs i j).1.mp (by rw [entry i j, (hC j).mp hj, (hA i).mp hi]; norm_num)).1
    · intro i hi j hj
      exact ((signs i j).2.1.mp (by rw [entry i j, (hD j).mp hj, (hA i).mp hi]; norm_num)).2
    · intro i hi j hj
      exact ((signs i j).2.1.mp (by rw [entry i j, (hC j).mp hj, (hB i).mp hi]; norm_num)).2
    · intro i hi j hj
      exact ((signs i j).1.mp (by rw [entry i j, (hD j).mp hj, (hB i).mp hi]; norm_num)).1
  · funext i j
    have flip : (i ∈ A ∨ i ∈ B) ∧ (j ∈ C ∨ j ∈ D) ↔ X i j ≠ Y i j := by
      rw [hA, hB, hC, hD, (signs i c).2.2.1, (signs r j).2.2.1,
        ← (signs i j).2.2.2, entry i j, neg_ne_zero, mul_ne_zero_iff, and_comm]
    simp only [update, flip]
    cases X i j <;> cases Y i j <;> decide

/- Reversing both orientations preserves every prescribed bit. -/
private def doubleFlip (p : Box ι) : Box ι :=
  ((p.1.2, p.1.1), (p.2.2, p.2.1))

omit [Fintype ι] [DecidableEq ι] in
private theorem doubleFlip_good {X : Board ι} {p : Box ι} (hp : Good X p) :
    Good X (doubleFlip p) := by
  obtain ⟨hr, hc, hr', hc', hdr, hdc, h11, h12, h21, h22⟩ := hp
  have hr2 : p.1.2.Nonempty := by rw [← card_pos, ← hr', card_pos]; exact hr
  have hc2 : p.2.2.Nonempty := by rw [← card_pos, ← hc', card_pos]; exact hc
  exact ⟨hr2, hc2, hr'.symm, hc'.symm, hdr.symm, hdc.symm, h22, h21, h12, h11⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem doubleFlip_ne {X : Board ι} {p : Box ι} (hp : Good X p) :
    p ≠ doubleFlip p := by
  obtain ⟨i, hi⟩ := hp.1
  intro h
  have heq : p.1.1 = p.1.2 := congrArg (fun b : Box ι => b.1.1) h
  exact disjoint_left.mp hp.2.2.2.2.1 hi (heq ▸ hi)

omit [Fintype ι] in
private theorem doubleFlip_update (X : Board ι) (p : Box ι) :
    update X (doubleFlip p) = update X p := by
  funext i j
  simp only [update, doubleFlip, or_comm]

omit [Fintype ι] in
private theorem double_changed (X : Board ι) (p : Box ι) (i j : ι) :
    update X p i j ≠ X i j ↔
      (i ∈ p.1.1 ∨ i ∈ p.1.2) ∧ (j ∈ p.2.1 ∨ j ∈ p.2.2) := by
  unfold update
  split <;> rename_i h <;> cases hX : X i j <;> simp [h]

/- Given an oriented line, the original bits on its changed positions
   distinguish the two classes on the other side. -/
private def doubleSigns (x y : ι → Bool) : Finset ι × Finset ι :=
  (univ.filter (fun i => y i ≠ x i ∧ x i = true),
   univ.filter (fun i => y i ≠ x i ∧ x i = false))

private theorem double_read (A B : Finset ι) (x y : ι → Bool)
    (h : ∀ i, y i ≠ x i ↔ i ∈ A ∨ i ∈ B)
    (ha : ∀ i ∈ A, x i = true) (hb : ∀ i ∈ B, x i = false) :
    (A, B) = doubleSigns x y := by
  apply Prod.ext
  · ext i
    simp only [doubleSigns, mem_filter, mem_univ, true_and, h]
    constructor
    · exact fun hi => ⟨Or.inl hi, ha i hi⟩
    · rintro ⟨hi | hi, hx⟩
      · exact hi
      · simp [hb i hi] at hx
  · ext i
    simp only [doubleSigns, mem_filter, mem_univ, true_and, h]
    constructor
    · exact fun hi => ⟨Or.inr hi, hb i hi⟩
    · rintro ⟨hi | hi, hx⟩
      · simp [ha i hi] at hx
      · exact hi

private theorem double_anchor {X Y : Board ι} {p : Box ι} {i j : ι}
    (hp : Good X p) (he : update X p = Y) (hi : i ∈ p.1.1) (hj : j ∈ p.2.1) :
    p = (doubleSigns (fun k => X k j) (fun k => Y k j), doubleSigns (X i) (Y i)) := by
  obtain ⟨_, _, _, _, _, _, h11, h12, h21, _⟩ := hp
  apply Prod.ext
  · refine double_read _ _ _ _ ?_ (fun k hk => h11 k hk j hj) (fun k hk => h21 k hk j hj)
    intro k
    rw [← he, double_changed]
    simp [hj]
  · refine double_read _ _ _ _ ?_ (h11 i hi) (h12 i hi)
    intro k
    rw [← he, double_changed]
    simp [hi]

private theorem double_alternatives {X Y : Board ι} {p q : Box ι}
    (hp : Good X p) (hpY : update X p = Y) (hq : Good X q) (hqY : update X q = Y) :
    q = p ∨ q = doubleFlip p := by
  obtain ⟨i, hi⟩ := hq.1
  obtain ⟨j, hj⟩ := hq.2.1
  have hanchor := double_anchor hq hqY hi hj
  obtain ⟨_, _, _, _, _, _, h11, _, _, _⟩ := hq
  have hX := h11 i hi j hj
  have ⟨_, _, _, _, _, _, _, h12, h21, _⟩ := hp
  have hchange : update X p i j ≠ X i j := by
    rw [hpY, ← hqY, double_changed]
    exact ⟨Or.inl hi, Or.inl hj⟩
  rcases (double_changed X p i j).mp hchange with ⟨hi' | hi', hj' | hj'⟩
  · exact Or.inl (hanchor.trans (double_anchor hp hpY hi' hj').symm)
  · simp [h12 i hi' j hj'] at hX
  · simp [h21 i hi' j hj'] at hX
  · have he := (doubleFlip_update X p).trans hpY
    exact Or.inr (hanchor.trans (double_anchor (doubleFlip_good hp) he hi' hj').symm)

private theorem double_count (X : Board ι) (d : ℕ)
    (hmem : ∀ p, Good X p → update X p ∈ changes X d)
    (honto : ∀ Y ∈ changes X d, ∃ p : Box ι, Good X p ∧ update X p = Y) :
    (boxes X).card = 2 * (changes X d).card := by
  have hm : Set.MapsTo (update X) (↑(boxes X)) (↑(changes X d)) :=
    fun p hp => hmem p (mem_filter.mp hp).2
  rw [card_eq_sum_card_fiberwise hm, Nat.mul_comm]
  apply sum_const_nat
  intro Y hY
  obtain ⟨p, hp, hpY⟩ := honto Y hY
  have hf : (boxes X).filter (fun q => update X q = Y) = {p, doubleFlip p} := by
    ext q
    simp only [boxes, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · exact fun h => double_alternatives hp hpY h.1 h.2
    · rintro (rfl | rfl)
      · exact ⟨hp, hpY⟩
      · exact ⟨doubleFlip_good hp, (doubleFlip_update X p).trans hpY⟩
  rw [hf]
  exact card_pair_eq_two_iff.mpr (doubleFlip_ne hp)

/- Marking one position in each of the four sets. -/

/-- For two fixed rows the marked columns come from the two opposite differences. -/
private theorem frame_sum_squares (X : Board ι) (d : ℕ) (hX : Regular X d) :
    (frames X).card = ∑ p : ι × ι, (row X p.1 \ row X p.2).card ^ 2 := by
  unfold frames
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro p _
  have hf : (univ.filter fun q : ι × ι => framed X (p, q)) =
      (row X p.1 \ row X p.2) ×ˢ (row X p.2 \ row X p.1) := by
    ext q
    rw [mem_filter]
    simp [framed, row, and_assoc, and_left_comm, and_comm]
  have ht : (row X p.1 \ row X p.2).card = (row X p.2 \ row X p.1).card :=
    card_sdiff_eq_card_sdiff_iff.mpr ((hX.1 p.1).trans (hX.1 p.2).symm)
  rw [← card_filter, hf, card_product, ← ht, sq]

/-- Count oriented discrepancies one column at a time. -/
private theorem frame_sum_discrepancies (X : Board ι) (d : ℕ) (hX : Regular X d) :
    (∑ p : ι × ι, (row X p.1 \ row X p.2).card) =
      Fintype.card ι * (d * (Fintype.card ι - d)) := by
  calc
    _ = ∑ p : ι × ι, ∑ j : ι, if j ∈ row X p.1 \ row X p.2 then 1 else 0 := by
      refine sum_congr rfl ?_
      intro p _
      rw [← card_filter]
      congr 1
      ext j
      simp
    _ = ∑ j : ι, d * (Fintype.card ι - d) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j _
      have hf : (univ.filter fun p : ι × ι => j ∈ row X p.1 \ row X p.2) =
          col X j ×ˢ (col X j)ᶜ := by
        ext p
        simp [row, col]
      rw [← card_filter, hf, card_product, card_compl, hX.2 j]
    _ = _ := by simp

private theorem frame_square_tight (X : Board ι) (d : ℕ) (hX : Regular X d)
    (i j : ι) :
    (row X i \ row X j).card ^ 2 = (row X i \ row X j).card * d ↔
      row X i = row X j ∨ Disjoint (row X i) (row X j) := by
  have hi := card_sdiff_add_card_inter (row X i) (row X j)
  rw [hX.1 i] at hi
  rw [sq]
  constructor
  · intro h
    by_cases hz : (row X i \ row X j).card = 0
    · have hs := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
      exact Or.inl (eq_of_subset_of_card_le hs (by rw [hX.1 i, hX.1 j]))
    · have ht := Nat.mul_left_cancel (Nat.pos_of_ne_zero hz) h
      exact Or.inr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  · rintro (h | h)
    · simp [h]
    · rw [disjoint_iff_inter_eq_empty.mp h, card_empty, Nat.add_zero] at hi
      rw [hi]

private theorem bound_frames (X : Board ι) (d : ℕ) (hX : Regular X d) :
    (frames X).card ≤ Fintype.card ι * d^2 * (Fintype.card ι - d) ∧
    ((frames X).card = Fintype.card ι * d^2 * (Fintype.card ι - d) ↔ Blocks X) := by
  let t : ι × ι → ℕ := fun p => (row X p.1 \ row X p.2).card
  have hle : ∀ p ∈ univ, t p ^ 2 ≤ t p * d := by
    intro p _
    have ht : t p ≤ d :=
      (card_le_card (sdiff_subset : row X p.1 \ row X p.2 ⊆ row X p.1)).trans_eq (hX.1 p.1)
    rw [sq]
    exact Nat.mul_le_mul_left _ ht
  have hsum : (∑ p, t p * d) = Fintype.card ι * d^2 * (Fintype.card ι - d) := by
    unfold t
    rw [← sum_mul, frame_sum_discrepancies X d hX]
    ring
  rw [frame_sum_squares X d hX, ← hsum]
  refine ⟨sum_le_sum hle, (sum_eq_sum_iff_of_le hle).trans ?_⟩
  constructor
  · intro h i j
    exact (frame_square_tight X d hX i j).mp (h (i, j) (mem_univ _))
  · intro h p _
    exact (frame_square_tight X d hX p.1 p.2).mpr (h p.1 p.2)

/-- The four independent choices retain the marked lines and their one entries. -/
private def extensionCandidates (X : Board ι) (k l : ℕ) (a : Frame ι) : Finset (Box ι) :=
  (((col X a.2.1).powersetCard k).filter ({a.1.1} ⊆ ·) ×ˢ
    ((col X a.2.2).powersetCard k).filter ({a.1.2} ⊆ ·)) ×ˢ
  (((row X a.1.1).powersetCard l).filter ({a.2.1} ⊆ ·) ×ˢ
    ((row X a.1.2).powersetCard l).filter ({a.2.2} ⊆ ·))

private theorem extensions_subset_candidates (X : Board ι) (k l : ℕ) (a : Frame ι) :
    extensions X k l a ⊆ extensionCandidates X k l a := by
  intro p hp
  rw [extensions, mem_filter, sized, mem_filter, boxes, mem_filter] at hp
  obtain ⟨⟨⟨_, good⟩, hrow, hcol⟩, h1, h2, h3, h4⟩ := hp
  obtain ⟨_, _, hr, hc, _, _, h11, _, _, h22⟩ := good
  simp only [extensionCandidates, mem_product, mem_filter, mem_powersetCard,
    singleton_subset_iff]
  refine ⟨⟨⟨⟨?_, hrow⟩, h1⟩, ⟨⟨?_, hr.symm.trans hrow⟩, h2⟩⟩,
    ⟨⟨⟨?_, hcol⟩, h3⟩, ⟨⟨?_, hc.symm.trans hcol⟩, h4⟩⟩⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, h11 i hi _ h3⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, h22 i hi _ h4⟩
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _, h11 _ h1 j hj⟩
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _, h22 _ h2 j hj⟩

private theorem candidates_subset_extensions (X : Board ι) (k l : ℕ) (a : Frame ι)
    (ha : framed X a) (hb : Blocks X) :
    extensionCandidates X k l a ⊆ extensions X k l a := by
  intro p hp
  simp only [extensionCandidates, mem_product, mem_filter, mem_powersetCard,
    singleton_subset_iff] at hp
  obtain ⟨⟨⟨⟨s1, c1⟩, h1⟩, ⟨⟨s2, c2⟩, h2⟩⟩,
    ⟨⟨⟨s3, c3⟩, h3⟩, ⟨⟨s4, c4⟩, h4⟩⟩⟩ := hp
  obtain ⟨f11, _, f21, f22⟩ := ha
  have entry {i j : ι} : j ∈ row X i ↔ X i j = true := by simp [row]
  have same {i i' j : ι} (hi : i ∈ col X j) (hi' : X i' j = true) :
      row X i = row X i' := by
    refine (hb i i').resolve_right fun h => ?_
    exact disjoint_left.mp h (entry.mpr (mem_filter.mp hi).2) (entry.mpr hi')
  have r1 (i : ι) (hi : i ∈ p.1.1) := same (s1 hi) f11
  have r2 (i : ι) (hi : i ∈ p.1.2) := same (s2 hi) f22
  have different : row X a.1.1 ≠ row X a.1.2 := by
    intro he
    have hh := entry.mpr f11
    rw [he, entry, f21] at hh
    contradiction
  have sep := (hb _ _).resolve_left different
  rw [extensions, mem_filter, sized, mem_filter, boxes, mem_filter]
  refine ⟨⟨⟨mem_univ _, ?_⟩, c1, c3⟩, h1, h2, h3, h4⟩
  refine ⟨⟨_, h1⟩, ⟨_, h3⟩, c1.trans c2.symm, c3.trans c4.symm, ?_,
    Disjoint.mono s3 s4 sep, ?_, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun i hi hi' => different ((r1 i hi).symm.trans (r2 i hi'))
  · intro i hi j hj
    rw [← entry, r1 i hi]
    exact s3 hj
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro h
    rw [← entry, r1 i hi] at h
    exact disjoint_left.mp sep h (s4 hj)
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro h
    rw [← entry, r2 i hi] at h
    exact disjoint_left.mp sep (s3 hj) h
  · intro i hi j hj
    rw [← entry, r2 i hi]
    exact s4 hj

private theorem bound_extensions (X : Board ι) (d : ℕ) (hX : Regular X d)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (a : Frame ι) (ha : framed X a) :
    (extensions X k l a).card ≤
        (Nat.choose (d-1) (k-1))^2 * (Nat.choose (d-1) (l-1))^2 ∧
    (Blocks X → (extensions X k l a).card =
        (Nat.choose (d-1) (k-1))^2 * (Nat.choose (d-1) (l-1))^2) := by
  have hcard : (extensionCandidates X k l a).card =
      (Nat.choose (d-1) (k-1))^2 * (Nat.choose (d-1) (l-1))^2 := by
    have anchored (s : Finset ι) (x : ι) (m : ℕ) (hm : 0 < m) (hx : x ∈ s) :
        ((s.powersetCard m).filter ({x} ⊆ ·)).card = Nat.choose (s.card-1) (m-1) := by
      simpa only [card_singleton] using card_filter_powersetCard_subset {x} s m
        (singleton_subset_iff.mpr hx) (by rw [card_singleton]; exact Nat.succ_le_of_lt hm)
    rw [extensionCandidates, card_product, card_product, card_product,
      anchored _ _ k hk (by simp [col, ha.1]),
      anchored _ _ k hk (by simp [col, ha.2.2.2]),
      anchored _ _ l hl (by simp [row, ha.1]),
      anchored _ _ l hl (by simp [row, ha.2.2.2]),
      hX.2, hX.2, hX.1, hX.1, pow_two, pow_two]
  have sub := extensions_subset_candidates X k l a
  refine ⟨(card_le_card sub).trans_eq hcard, fun hb => ?_⟩
  exact (congrArg Finset.card (Subset.antisymm sub
    (candidates_subset_extensions X k l a ha hb))).trans hcard

omit [DecidableEq ι] in
private theorem incidence_marks (X : Board ι) (p : Box ι) (hp : Good X p) :
    ((frames X).filter fun a => through p a) =
      (p.1.1 ×ˢ p.1.2) ×ˢ (p.2.1 ×ˢ p.2.2) := by
  rcases hp with ⟨_, _, _, _, _, _, h₁₁, h₁₂, h₂₁, h₂₂⟩
  ext a
  rw [mem_filter, mem_product, mem_product, mem_product]
  unfold through
  constructor
  · rintro ⟨_, hi, hj, hu, hv⟩
    exact ⟨⟨hi, hj⟩, hu, hv⟩
  · rintro ⟨⟨hi, hj⟩, hu, hv⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hi, hj, hu, hv⟩
    exact ⟨h₁₁ _ hi _ hu, h₁₂ _ hi _ hv, h₂₁ _ hj _ hu, h₂₂ _ hj _ hv⟩

omit [DecidableEq ι] in
private theorem marking (X : Board ι) (k l : ℕ) :
    (sized X k l).card * k^2 * l^2 = ∑ a ∈ frames X, (extensions X k l a).card := by
  calc
    _ = ∑ p ∈ sized X k l, ∑ a ∈ frames X, if through p a then 1 else 0 := by
      rw [Nat.mul_assoc]
      symm
      apply sum_const_nat
      intro p hp
      obtain ⟨hb, hk, hl⟩ := mem_filter.mp hp
      have hg : Good X p := (mem_filter.mp hb).2
      rw [sum_boole, Nat.cast_id, incidence_marks X p hg, card_product, card_product,
        card_product, ← hg.2.2.1, ← hg.2.2.2.1, hk, hl, pow_two, pow_two]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [extensions, card_eq_sum_ones, sum_filter]

omit [DecidableEq ι] in
private theorem sum_sized (X : Board ι) (d : ℕ) (hX : Regular X d) :
    (boxes X).card = ∑ k ∈ Icc 1 d, ∑ l ∈ Icc 1 d, (sized X k l).card := by
  let size : Box ι → ℕ × ℕ := fun p => (p.1.1.card, p.2.1.card)
  have h : Set.MapsTo size ↑(boxes X) ↑(Icc 1 d ×ˢ Icc 1 d) := by
    intro p hp
    have hg : Good X p := (mem_filter.mp hp).2
    rcases hg with ⟨hA, hB, _, _, _, _, hAB, _⟩
    obtain ⟨i, hi⟩ := hA
    obtain ⟨j, hj⟩ := hB
    have ha : p.1.1 ⊆ col X j := fun u hu => mem_filter.mpr ⟨mem_univ _, hAB u hu j hj⟩
    have hb : p.2.1 ⊆ row X i := fun v hv => mem_filter.mpr ⟨mem_univ _, hAB i hi v hv⟩
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨card_pos.mpr ⟨i, hi⟩, (card_le_card ha).trans_eq (hX.2 j)⟩,
       mem_Icc.mpr ⟨card_pos.mpr ⟨j, hj⟩, (card_le_card hb).trans_eq (hX.1 i)⟩⟩
  rw [card_eq_sum_card_fiberwise h, sum_product]
  simp only [size, Prod.mk.injEq, sized]

/-- Index lines by a block number and a position within that block. -/
private theorem build_blocks (n d : ℕ) (hd : 0 < d) (h : d ∣ n) :
    ∃ X : Board (Fin n), Regular X d ∧ Blocks X := by
  obtain ⟨m, hm⟩ := h
  let e : Fin n ≃ Fin (n / d) × Fin d := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hm, Nat.mul_div_cancel_left m hd, Nat.mul_comm])
  let X : Board (Fin n) := fun i j => decide ((e i).1 = (e j).1)
  have hrow (i j : Fin n) : j ∈ row X i ↔ (e i).1 = (e j).1 := by
    simp only [row, X, mem_filter, mem_univ, true_and, decide_eq_true_iff]
  have hcard (i : Fin n) : (row X i).card = d := by
    rw [← Finset.card_fin d]
    apply Finset.card_bij (fun j _ => (e j).2)
    · exact fun _ _ => mem_univ _
    · intro j hj k hk hjk
      exact e.injective (Prod.ext (((hrow i j).mp hj).symm.trans ((hrow i k).mp hk)) hjk)
    · intro l _
      refine ⟨e.symm ((e i).1, l), ?_, ?_⟩
      · rw [hrow, e.apply_symm_apply]
      · simp only [e.apply_symm_apply]
  refine ⟨X, ⟨hcard, ?_⟩, ?_⟩
  · intro j
    have hcol : col X j = row X j := by
      ext i
      rw [hrow]
      simp only [col, X, mem_filter, mem_univ, true_and, decide_eq_true_iff]
      exact eq_comm
    rw [hcol, hcard]
  · intro i j
    by_cases hij : (e i).1 = (e j).1
    · left
      ext k
      rw [hrow, hrow, hij]
    · right
      apply Finset.disjoint_left.mpr
      intro k hi hj
      exact hij (((hrow i k).mp hi).trans ((hrow j k).mp hj).symm)

/- Sum over the two positive sizes, retaining equality in the block case. -/
private lemma sum_with_equality {I : Type} {f g : I → ℕ} {s : Finset I} {P : Prop}
    (h : ∀ i ∈ s, f i ≤ g i ∧ (P → f i = g i)) :
    (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i ∧ (P → (∑ i ∈ s, f i) = ∑ i ∈ s, g i) :=
  ⟨sum_le_sum fun i hi => (h i hi).1,
    fun hp => sum_congr rfl fun i hi => (h i hi).2 hp⟩

private lemma pascal_nonempty (d : ℕ) :
    (∑ k ∈ Icc 1 d, d.choose k ^ 2) = (2*d).choose d - 1 := by
  have h : insert 0 (Icc 1 d) = range (d+1) := by
    ext i
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  have hh := Nat.sum_range_choose_sq d
  rw [← h, sum_insert (by simp), Nat.choose_zero_right, one_pow] at hh
  omega

private lemma pascal_positive {d : ℕ} (hd : 0 < d) :
    0 < (2*d).choose d - 1 := by
  rw [← pascal_nonempty]
  exact sum_pos (fun k hk => pow_pos (Nat.choose_pos (mem_Icc.mp hk).2) _)
    ⟨d, mem_Icc.mpr ⟨hd, le_rfl⟩⟩

private lemma mark_factor {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    d * (d-1).choose (k-1) = d.choose k * k := by
  simpa only [Nat.sub_add_cancel hd, Nat.sub_add_cancel hk] using
    Nat.add_one_mul_choose_eq (d-1) (k-1)

/-- Each choice of the four supports has k²l² markings. Multiply out before
cancelling so the entire count stays in the natural numbers. -/
private lemma cancel_marks {d k l A B : ℕ} {P : Prop}
    (hd : 0 < d) (hk : 0 < k) (hl : 0 < l)
    (h : A * k^2 * l^2 ≤ B * ((d-1).choose (k-1) ^ 2 * (d-1).choose (l-1) ^ 2) ∧
    (P → A * k^2 * l^2 = B * ((d-1).choose (k-1) ^ 2 * (d-1).choose (l-1) ^ 2))) :
    d^4 * A ≤ B * (d.choose k ^ 2 * d.choose l ^ 2) ∧
    (P → d^4 * A = B * (d.choose k ^ 2 * d.choose l ^ 2)) := by
  have scale : B * (d.choose k ^ 2 * d.choose l ^ 2) * (k^2 * l^2) =
      d^4 * (B * ((d-1).choose (k-1) ^ 2 * (d-1).choose (l-1) ^ 2)) := by
    calc
      _ = B * (d.choose k * k)^2 * (d.choose l * l)^2 := by ring
      _ = _ := by rw [← mark_factor hd hk, ← mark_factor hd hl]; ring
  have hm : 0 < k^2 * l^2 := by positivity
  constructor
  · apply (Nat.mul_le_mul_right_iff hm).mp
    rw [scale, mul_assoc (d^4), ← mul_assoc A]
    exact Nat.mul_le_mul_left _ h.1
  · intro hp
    apply Nat.mul_right_cancel hm
    rw [scale, mul_assoc (d^4), ← mul_assoc A, h.2 hp]

omit [DecidableEq ι] in
private lemma count_boxes (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d) :
    d^4 * (boxes X).card ≤ (frames X).card * ((2*d).choose d - 1)^2 ∧
    (Blocks X → d^4 * (boxes X).card = (frames X).card * ((2*d).choose d - 1)^2) := by
  have key (k : ℕ) (hk : k ∈ Icc 1 d) (l : ℕ) (hl : l ∈ Icc 1 d) :
      d^4 * (sized X k l).card ≤ (frames X).card * (d.choose k ^ 2 * d.choose l ^ 2) ∧
      (Blocks X → d^4 * (sized X k l).card =
        (frames X).card * (d.choose k ^ 2 * d.choose l ^ 2)) := by
    have hkp : 0 < k := (mem_Icc.mp hk).1
    have hlp : 0 < l := (mem_Icc.mp hl).1
    apply cancel_marks hd hkp hlp
    have est := sum_with_equality (s := frames X)
      (f := fun a => (extensions X k l a).card)
      (g := fun _ => (d-1).choose (k-1) ^ 2 * (d-1).choose (l-1) ^ 2)
      (P := Blocks X)
      (fun a ha => bound_extensions X d hX k l hkp hlp a (mem_filter.mp ha).2)
    simpa only [← marking X k l, sum_const, smul_eq_mul] using est
  have est := sum_with_equality (s := Icc 1 d)
    (f := fun k => ∑ l ∈ Icc 1 d, d^4 * (sized X k l).card)
    (g := fun k => ∑ l ∈ Icc 1 d, (frames X).card * (d.choose k ^ 2 * d.choose l ^ 2))
    (P := Blocks X)
    (fun k hk => sum_with_equality (key k hk))
  simpa only [← mul_sum, ← sum_mul, ← sum_sized X d hX, pascal_nonempty, sq ((2*d).choose d - 1)] using est

private lemma counted_changes (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d) :
    2 * d ^ 2 * (changes X d).card ≤
      Fintype.card ι * (Fintype.card ι - d) * (Nat.choose (2*d) d - 1) ^ 2 ∧
    (2 * d ^ 2 * (changes X d).card =
      Fintype.card ι * (Fintype.card ι - d) * (Nat.choose (2*d) d - 1) ^ 2 ↔ Blocks X) := by
  obtain ⟨hm, hme⟩ := bound_frames X d hX
  obtain ⟨hb, hbe⟩ := count_boxes X d hd hX
  let h := (2*d).choose d - 1
  have hpos : 0 < h ^ 2 := pow_pos (pascal_positive hd) _
  have left : d^2 * (2 * d^2 * (changes X d).card) = d^4 * (boxes X).card := by
    rw [double_count X d (update_mem X d hX) (represents X d hX)]
    ring
  have right : d^2 * (Fintype.card ι * (Fintype.card ι - d) * h^2) =
      Fintype.card ι * d^2 * (Fintype.card ι - d) * h^2 := by ring
  have dpos : 0 < d ^ 2 := by positivity
  constructor
  · apply (Nat.mul_le_mul_left_iff dpos).mp
    rw [left, right]
    exact hb.trans (Nat.mul_le_mul_right _ hm)
  · constructor
    · intro he
      have hmul := congrArg (fun a => d^2 * a) he
      rw [left, right] at hmul
      apply hme.mp
      apply Nat.le_antisymm hm
      apply (Nat.mul_le_mul_right_iff hpos).mp
      rw [← hmul]
      exact hb
    · intro ht
      apply Nat.mul_left_cancel dpos
      rw [left, right, hbe ht, hme.mpr ht]

/-- The sharp upper bound for nontrivial real rank-one changes at fixed margins. -/
theorem radius_one (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d) :
    2 * d ^ 2 * (changes X d).card ≤
      Fintype.card ι * (Fintype.card ι - d) * (Nat.choose (2*d) d - 1) ^ 2 := by
  exact (counted_changes X d hd hX).1

#print axioms radius_one

/-- The bound is attained precisely when the row supports coincide or are disjoint. -/
theorem radius_one_eq (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d) :
    2 * d ^ 2 * (changes X d).card =
      Fintype.card ι * (Fintype.card ι - d) * (Nat.choose (2*d) d - 1) ^ 2 ↔
      Blocks X := by
  exact (counted_changes X d hd hX).2

#print axioms radius_one_eq

/-- With positive degree the equal-or-disjoint condition forces divisibility. -/
theorem blocks_dvd (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d)
    (hb : Blocks X) : d ∣ Fintype.card ι := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image (row X)]
  apply Finset.dvd_sum
  intro S hS
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hd.trans_eq (hX.1 i).symm)
  have hfiber : univ.filter (fun k => row X k = row X i) = col X j := by
    ext k
    have hmem : k ∈ col X j ↔ j ∈ row X k := by
      simp only [row, col, mem_filter, mem_univ]
    rw [hmem, mem_filter, and_iff_right (mem_univ _)]
    constructor
    · intro h
      rwa [h]
    · intro hk
      exact (hb k i).resolve_right (fun h => Finset.disjoint_left.mp h hk hj)
  rw [hfiber, hX.2 j]

#print axioms blocks_dvd

/-- For every positive divisor there is a center attaining the bound. -/
theorem extremizer (n d : ℕ) (hd : 0 < d) (h : d ∣ n) :
    ∃ X : Board (Fin n), Regular X d ∧
      2 * d ^ 2 * (changes X d).card = n * (n - d) * (Nat.choose (2*d) d - 1) ^ 2 := by
  obtain ⟨X, hX, hb⟩ := build_blocks n d hd h
  refine ⟨X, hX, ?_⟩
  simpa only [Fintype.card_fin] using (radius_one_eq X d hd hX).mpr hb

#print axioms extremizer

end FiniteMath.Verification.RegularBalls
