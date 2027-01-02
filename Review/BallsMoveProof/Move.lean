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

/-! # Changes of real rank one and pairs of signed line sets

The argument of `RegularBalls`, repeated here so that other modules can use its steps. -/

noncomputable section
namespace BallsMove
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
def legalSign (s t : Finset ι) (i : ι) : ℝ :=
  (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)

lemma legalSign_sum {s t : Finset ι} (h : s.card = t.card) :
    ∑ i, legalSign s t i = 0 := by
  simp [legalSign, sum_sub_distrib, h]

omit [Fintype ι] in
/-- The four rectangles change by the outer product of two signed indicators. -/
lemma legalFactor (X : Board ι) (p : Box ι) (hp : Good X p) :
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

theorem update_mem (X : Board ι) (d : ℕ) (hX : Regular X d)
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
theorem factor_minor (M : Matrix ι ι ℝ) (h : M.rank ≤ 1) (r c i j : ι) :
    M r c * M i j = M r j * M i c := by
  let N := M.submatrix ![r, i] ![c, j]
  have hr : N.rank ≤ 1 := (M.rank_submatrix_le _ _).trans h
  have hd : N.det = 0 := by
    by_contra hn
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hr
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hr
  rw [Matrix.det_fin_two] at hd
  exact sub_eq_zero.mp hd

theorem factor_pivot (X Y : Board ι) (d : ℕ)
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
theorem factor_disjoint (s t : Finset ι) : Disjoint (s \ t) (t \ s) :=
  disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1

theorem represents (X : Board ι) (d : ℕ) (hX : Regular X d)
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
def doubleFlip (p : Box ι) : Box ι :=
  ((p.1.2, p.1.1), (p.2.2, p.2.1))

omit [Fintype ι] [DecidableEq ι] in
theorem doubleFlip_good {X : Board ι} {p : Box ι} (hp : Good X p) :
    Good X (doubleFlip p) := by
  obtain ⟨hr, hc, hr', hc', hdr, hdc, h11, h12, h21, h22⟩ := hp
  have hr2 : p.1.2.Nonempty := by rw [← card_pos, ← hr', card_pos]; exact hr
  have hc2 : p.2.2.Nonempty := by rw [← card_pos, ← hc', card_pos]; exact hc
  exact ⟨hr2, hc2, hr'.symm, hc'.symm, hdr.symm, hdc.symm, h22, h21, h12, h11⟩

omit [Fintype ι] [DecidableEq ι] in
theorem doubleFlip_ne {X : Board ι} {p : Box ι} (hp : Good X p) :
    p ≠ doubleFlip p := by
  obtain ⟨i, hi⟩ := hp.1
  intro h
  have heq : p.1.1 = p.1.2 := congrArg (fun b : Box ι => b.1.1) h
  exact disjoint_left.mp hp.2.2.2.2.1 hi (heq ▸ hi)

omit [Fintype ι] in
theorem doubleFlip_update (X : Board ι) (p : Box ι) :
    update X (doubleFlip p) = update X p := by
  funext i j
  simp only [update, doubleFlip, or_comm]

omit [Fintype ι] in
theorem double_changed (X : Board ι) (p : Box ι) (i j : ι) :
    update X p i j ≠ X i j ↔
      (i ∈ p.1.1 ∨ i ∈ p.1.2) ∧ (j ∈ p.2.1 ∨ j ∈ p.2.2) := by
  unfold update
  split <;> rename_i h <;> cases hX : X i j <;> simp [h]

/- Given an oriented line, the original bits on its changed positions
   distinguish the two classes on the other side. -/
def doubleSigns (x y : ι → Bool) : Finset ι × Finset ι :=
  (univ.filter (fun i => y i ≠ x i ∧ x i = true),
   univ.filter (fun i => y i ≠ x i ∧ x i = false))

theorem double_read (A B : Finset ι) (x y : ι → Bool)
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

theorem double_anchor {X Y : Board ι} {p : Box ι} {i j : ι}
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

theorem double_alternatives {X Y : Board ι} {p q : Box ι}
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

theorem double_count (X : Board ι) (d : ℕ)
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


end BallsMove
