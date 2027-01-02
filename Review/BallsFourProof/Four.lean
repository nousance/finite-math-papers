module

public import Review.BallsShapeProof.Final
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Order four with two ones per line. -/

noncomputable section
namespace BallsFr
open Finset Module
open scoped Classical
open BallsFill

/-- Kept tables can be told apart after erasing any three rows or any three columns. -/
def Erasable (K : Finset (Table 4)) : Prop := ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → ∀ I : Finset (Fin 4), #I = 3 →
  (¬ ∀ i, i ∉ I → ∀ j, Y i j = X i j) ∧ ¬ ∀ j, j ∉ I → ∀ i, Y i j = X i j

lemma mt (X : Table 4) (d : ℕ) : X ∈ tables 4 d ↔ Regular X d := mem_tables

lemma six_le {K : Finset (Table 4)} (hK : K ⊆ tables 4 2) (hE : Erasable K) : #K ≤ 6 := by
  have h : #(words (Fin 4) 2) = 6 := by rw [card_words]; rfl
  rw [← h]
  refine Finset.card_le_card_of_injOn (fun X => X 0) (fun X hX => mem_coe.2 (mem_words.2 ((mem_tables.1 (hK hX)).1 0))) ?_
  intro X hX Y hY h
  by_contra hne
  refine (hE X hX Y hY hne {0}ᶜ (by rw [card_compl]; simp)).1 fun i hi j => ?_
  have : i = 0 := by simpa using hi
  rw [this]; exact (congrFun h j).symm

def circ (w : Fin 4 → Bool) : Table 4 := fun i j => w (j - i)

lemma circ_reg {w : Fin 4 → Bool} (hw : w ∈ words (Fin 4) 2) : Regular (circ w) 2 := by
  have hw := mem_words.1 hw
  constructor
  · intro i
    rw [← hw]
    exact Finset.card_bij' (fun j _ => j - i) (fun j _ => j + i)
      (fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩)
      (fun a ha => mem_filter.2 ⟨mem_univ _, by show w (a + i - i) = true; rw [add_sub_cancel_right]; exact (mem_filter.1 ha).2⟩) (by simp) (by simp)
  · intro j
    rw [← hw]
    exact Finset.card_bij' (fun i _ => j - i) (fun i _ => j - i)
      (fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩)
      (fun a ha => mem_filter.2 ⟨mem_univ _, by show w (j - (j - a)) = true; rw [sub_sub_cancel]; exact (mem_filter.1 ha).2⟩) (by simp) (by simp)

lemma six_ge : ∃ K : Finset (Table 4), K ⊆ tables 4 2 ∧ Erasable K ∧ #K = 6 := by
  have row : ∀ w w' : Fin 4 → Bool, ∀ i, (∀ j, circ w' i j = circ w i j) → w' = w := fun w w' i h => by
    funext a; have h2 : w' (a + i - i) = w (a + i - i) := h (a + i)
    rwa [add_sub_cancel_right] at h2
  have col : ∀ w w' : Fin 4 → Bool, ∀ j, (∀ i, circ w' i j = circ w i j) → w' = w := fun w w' j h => by
    funext a; have h2 : w' (j - (j - a)) = w (j - (j - a)) := h (j - a)
    rwa [sub_sub_cancel] at h2
  refine ⟨(words (Fin 4) 2).image circ, ?_, ?_, ?_⟩
  · intro X hX; obtain ⟨w, hw, rfl⟩ := mem_image.1 hX; exact (mt _ _).2 (circ_reg hw)
  · intro X hX Y hY hne I hI
    obtain ⟨w, _, rfl⟩ := mem_image.1 hX
    obtain ⟨w', _, rfl⟩ := mem_image.1 hY
    obtain ⟨a, ha⟩ : ∃ a, a ∉ I := by
      by_contra hcon; push Not at hcon
      have : I = univ := by ext; simp [hcon]
      rw [this] at hI; simp at hI
    exact ⟨fun h => hne (by rw [row w w' a (h a ha)]), fun h => hne (by rw [col w w' a (h a ha)])⟩
  · have hinj : Function.Injective circ := fun w w' h => (row w w' 0 fun j => (congrFun (congrFun h 0) j).symm).symm
    rw [card_image_of_injective _ hinj, card_words, Fintype.card_fin]; decide

def b (x : Bool) : ℤ := if x then 1 else 0

lemma row4 {X : Table 4} (hX : Regular X 2) (i : Fin 4) : b (X i 0) + b (X i 1) + b (X i 2) + b (X i 3) = 2 := by
  have h := hX.1 i
  rw [Finset.card_filter, Fin.sum_univ_four] at h
  unfold b; exact_mod_cast h

lemma col4 {X : Table 4} (hX : Regular X 2) (j : Fin 4) : b (X 0 j) + b (X 1 j) + b (X 2 j) + b (X 3 j) = 2 := by
  have h := hX.2 j
  rw [Finset.card_filter, Fin.sum_univ_four] at h
  unfold b; exact_mod_cast h

lemma b01 (x : Bool) : 0 ≤ b x ∧ b x ≤ 1 := by cases x <;> simp [b]

set_option maxHeartbeats 4000000 in
/-- Some direction does not occur among the rows. -/
lemma missing {X : Table 4} (hX : Regular X 2) : ∃ e : Fin 3, ∀ i, X i 0 ≠ X i e.succ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hcon 0
  obtain ⟨j, hj⟩ := hcon 1
  obtain ⟨k, hk⟩ := hcon 2
  have hi := congrArg b hi
  have hj := congrArg b hj
  have hk := congrArg b hk
  change b (X i 0) = b (X i 1) at hi
  change b (X j 0) = b (X j 2) at hj
  change b (X k 0) = b (X k 3) at hk
  have r0 := row4 hX 0; have r1 := row4 hX 1; have r2 := row4 hX 2; have r3 := row4 hX 3
  have c0 := col4 hX 0; have c1 := col4 hX 1; have c2 := col4 hX 2; have c3 := col4 hX 3
  have a := fun i j => b01 (X i j)
  have a00 := a 0 0; have a01 := a 0 1; have a02 := a 0 2; have a03 := a 0 3
  have a10 := a 1 0; have a11 := a 1 1; have a12 := a 1 2; have a13 := a 1 3
  have a20 := a 2 0; have a21 := a 2 1; have a22 := a 2 2; have a23 := a 2 3
  have a30 := a 3 0; have a31 := a 3 1; have a32 := a 3 2; have a33 := a 3 3
  have v := fun i => (show b (X i 0) = 0 ∨ b (X i 0) = 1 by cases X i 0 <;> simp [b])
  have v0 := v 0; have v1 := v 1; have v2 := v 2; have v3 := v 3
  clear a hcon hX v
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hj hk <;>
    first
    | omega
    | (rcases v0 with v0 | v0 <;> rcases v1 with v1 | v1 <;> rcases v2 with v2 | v2 <;> rcases v3 with v3 | v3 <;> omega)

lemma nat01 (x y : Bool) (h : x ≠ y) : b x + b y = 1 := by revert h; cases x <;> cases y <;> simp [b]

/-- Two tables that miss the same direction are within rank distance two. -/
lemma near {X Y : Table 4} (hX : Regular X 2) (hY : Regular Y 2) (e : Fin 3) (h : ∀ i, X i 0 ≠ X i e.succ) (h' : ∀ i, Y i 0 ≠ Y i e.succ) :
    (difference Y X).rank ≤ 2 := by
  have val : ∀ i j, difference Y X i j = ((b (Y i j) - b (X i j) : ℤ) : ℝ) := by
    intro i j; unfold b; rw [BallsShape.diff_val]; push_cast; rfl
  have fac : ∃ (u v : Fin 4 → ℝ) (x y : Fin 4 → ℝ), ∀ i j, difference Y X i j = u i * x j + v i * y j := by
    have key : ∀ i, (b (Y i 0) - b (X i 0)) + (b (Y i e.succ) - b (X i e.succ)) = 0 := fun i => by
      have := nat01 _ _ (h i); have := nat01 _ _ (h' i); omega
    have r := fun i => row4 hX i
    have r' := fun i => row4 hY i
    fin_cases e
    · refine ⟨fun i => difference Y X i 0, fun i => difference Y X i 2, ![1, -1, 0, 0], ![0, 0, 1, -1], fun i j => ?_⟩
      have k1 : (b (Y i 0) - b (X i 0)) + (b (Y i 1) - b (X i 1)) = 0 := key i
      have k2 : (b (Y i 2) - b (X i 2)) + (b (Y i 3) - b (X i 3)) = 0 := by have := r i; have := r' i; omega
      have k1 := congrArg (Int.cast : ℤ → ℝ) k1; have k2 := congrArg (Int.cast : ℤ → ℝ) k2
      rw [Int.cast_add, ← val, ← val, Int.cast_zero] at k1 k2
      fin_cases j <;> simp <;> linarith
    · refine ⟨fun i => difference Y X i 0, fun i => difference Y X i 1, ![1, 0, -1, 0], ![0, 1, 0, -1], fun i j => ?_⟩
      have k1 : (b (Y i 0) - b (X i 0)) + (b (Y i 2) - b (X i 2)) = 0 := key i
      have k2 : (b (Y i 1) - b (X i 1)) + (b (Y i 3) - b (X i 3)) = 0 := by have := r i; have := r' i; omega
      have k1 := congrArg (Int.cast : ℤ → ℝ) k1; have k2 := congrArg (Int.cast : ℤ → ℝ) k2
      rw [Int.cast_add, ← val, ← val, Int.cast_zero] at k1 k2
      fin_cases j <;> simp <;> linarith
    · refine ⟨fun i => difference Y X i 0, fun i => difference Y X i 1, ![1, 0, 0, -1], ![0, 1, -1, 0], fun i j => ?_⟩
      have k1 : (b (Y i 0) - b (X i 0)) + (b (Y i 3) - b (X i 3)) = 0 := key i
      have k2 : (b (Y i 1) - b (X i 1)) + (b (Y i 2) - b (X i 2)) = 0 := by have := r i; have := r' i; omega
      have k1 := congrArg (Int.cast : ℤ → ℝ) k1; have k2 := congrArg (Int.cast : ℤ → ℝ) k2
      rw [Int.cast_add, ← val, ← val, Int.cast_zero] at k1 k2
      fin_cases j <;> simp <;> linarith
  obtain ⟨u, v, x, y, huv⟩ := fac
  have : difference Y X = (Matrix.of fun i (t : Fin 2) => if t = 0 then u i else v i) * (Matrix.of fun (t : Fin 2) j => if t = 0 then x j else y j) := by
    ext i j; rw [huv, Matrix.mul_apply, Fin.sum_univ_two]; simp
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

lemma three_le {K : Finset (Table 4)} (hK : K ⊆ tables 4 2) (hE : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → 3 ≤ (difference Y X).rank) : #K ≤ 3 := by
  have hm : ∀ X, ∃ e : Fin 3, X ∈ K → ∀ i, X i 0 ≠ X i e.succ := by
    intro X
    by_cases h : X ∈ K
    · obtain ⟨e, he⟩ := missing ((mt X 2).1 (hK h)); exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose e he using hm
  refine le_trans (b := #(univ : Finset (Fin 3))) ?_ (by simp)
  refine Finset.card_le_card_of_injOn e (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro X hX Y hY h
  by_contra hne
  have h1 := near ((mt X 2).1 (hK hX)) ((mt Y 2).1 (hK hY)) (e X) (he X hX) (by rw [h]; exact he Y hY)
  have := hE X hX Y hY hne
  omega

/-- The three tables of the figure. -/
def T1 : Table 4 := ![![true, false, true, false], ![false, true, false, true], ![true, false, false, true], ![false, true, true, false]]
def T2 : Table 4 := ![![true, false, false, true], ![false, false, true, true], ![false, true, true, false], ![true, true, false, false]]
def T3 : Table 4 := ![![true, true, false, false], ![true, false, true, false], ![false, true, false, true], ![false, false, true, true]]

lemma reg_of {X : Table 4} (h : (∀ i, b (X i 0) + b (X i 1) + b (X i 2) + b (X i 3) = 2) ∧ ∀ j, b (X 0 j) + b (X 1 j) + b (X 2 j) + b (X 3 j) = 2) : Regular X 2 := by
  constructor
  · intro i
    have := h.1 i
    rw [Finset.card_filter, Fin.sum_univ_four]; unfold b at this; exact_mod_cast this
  · intro j
    have := h.2 j
    rw [Finset.card_filter, Fin.sum_univ_four]; unfold b at this; exact_mod_cast this

lemma sub_rank (D : Matrix (Fin 4) (Fin 4) ℝ) (f g : Fin 3 → Fin 4) : (D.submatrix f g).rank ≤ D.rank := by
  have : D.submatrix f g = (Matrix.of fun i j => if f i = j then (1 : ℝ) else 0) * D * (Matrix.of fun i j => if i = g j then (1 : ℝ) else 0) := by
    ext i j; simp [Matrix.mul_apply]
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma far {X Y : Table 4} (h : (Matrix.of fun i j : Fin 3 => b (Y i.castSucc j.castSucc) - b (X i.castSucc j.castSucc)).det ≠ 0) : 3 ≤ (difference Y X).rank := by
  let M := (difference Y X).submatrix (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc : Fin 3 → Fin 4)
  have e : M = (Matrix.of fun i j : Fin 3 => b (Y i.castSucc j.castSucc) - b (X i.castSucc j.castSucc)).map (Int.castRingHom ℝ) := by
    ext i j; simp only [M, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, BallsShape.diff_val]; unfold b; push_cast; simp
  have hd : M.det ≠ 0 := by
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simpa using h
  have h1 : M.rank = 3 := by
    rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hd))]; simp
  rw [← h1]; exact sub_rank _ _ _

lemma three_ge : ∃ K : Finset (Table 4), K ⊆ tables 4 2 ∧ (∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → 3 ≤ (difference Y X).rank) ∧ #K = 3 := by
  have g1 : Regular T1 2 := reg_of (by unfold T1 b; decide)
  have g2 : Regular T2 2 := reg_of (by unfold T2 b; decide)
  have g3 : Regular T3 2 := reg_of (by unfold T3 b; decide)
  have neg : ∀ X Y : Table 4, 3 ≤ (difference Y X).rank → 3 ≤ (difference X Y).rank := by
    intro X Y h
    have : difference Y X = (-1 : Matrix (Fin 4) (Fin 4) ℝ) * difference X Y := by
      rw [Matrix.neg_mul, Matrix.one_mul]; ext i j; rw [Matrix.neg_apply, BallsShape.diff_val, BallsShape.diff_val]; ring
    rw [this] at h; exact h.trans (Matrix.rank_mul_le_right _ _)
  have a12 : 3 ≤ (difference T2 T1).rank := far (by unfold T1 T2 b; rw [Matrix.det_fin_three]; decide)
  have a13 : 3 ≤ (difference T3 T1).rank := far (by unfold T1 T3 b; rw [Matrix.det_fin_three]; decide)
  have a23 : 3 ≤ (difference T3 T2).rank := far (by unfold T2 T3 b; rw [Matrix.det_fin_three]; decide)
  have n12 : T1 ≠ T2 := fun h => by have := congrFun (congrFun h 0) 2; simp [T1, T2] at this
  have n13 : T1 ≠ T3 := fun h => by have := congrFun (congrFun h 0) 2; simp [T1, T3] at this
  have n23 : T2 ≠ T3 := fun h => by have := congrFun (congrFun h 0) 1; simp [T2, T3] at this
  refine ⟨{T1, T2, T3}, ?_, ?_, ?_⟩
  · intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact (mt _ _).2 g1
    · exact (mt _ _).2 g2
    · exact (mt _ _).2 g3
  · intro X hX Y hY hne
    simp only [mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact a12
    · exact a13
    · exact neg _ _ a12
    · exact absurd rfl hne
    · exact a23
    · exact neg _ _ a13
    · exact neg _ _ a23
    · exact absurd rfl hne
  · rw [card_insert_of_notMem (by simp [n12, n13]), card_insert_of_notMem (by simp [n23]), card_singleton]

end BallsFr
