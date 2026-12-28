module

public import Review.BinaryProductProof.FrontRealize

@[expose] public section

/-! # Zero rows, zero columns and basic matrices

Adding a missing zero type costs no rank. This gives the exact size
rule for either choice of origin on either side. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m a b : ℕ} {X Y : Type}

def addZero (M : Matrix X Y ℝ) : Matrix (Option X) Y ℝ :=
  Matrix.of fun x y => x.elim 0 fun i => M i y

private theorem addZero_rows (M : Matrix X Y ℝ)
    (h : Function.Injective M.row) (nz : ∀ i, M.row i ≠ 0) :
    Function.Injective (addZero M).row := by
  rintro (_ | x) (_ | y) eq
  · rfl
  · exact (nz y eq.symm).elim
  · exact (nz x eq).elim
  · exact congrArg some (h eq)

private theorem addZero_cols (M : Matrix X Y ℝ) (h : Function.Injective M.col) :
    Function.Injective (addZero M).col := by
  intro i j eq
  exact h (funext fun x => congrFun eq (some x))

private theorem addZero_nz (M : Matrix X Y ℝ) (nz : ∀ j, M.col j ≠ 0) :
    ∀ j, (addZero M).col j ≠ 0 :=
  fun j eq => nz j (funext fun x => congrFun eq (some x))

private theorem addZero_bits (M : Matrix X Y ℝ) (bin : ∀ x y, M x y = 0 ∨ M x y = 1) :
    ∀ i j, addZero M i j = 0 ∨ addZero M i j = 1 := by
  rintro (_|x) j
  · exact Or.inl rfl
  · exact bin x j

variable [Fintype X] [Fintype Y]

theorem addZero_rank (M : Matrix X Y ℝ) : (addZero M).rank = M.rank := by
  have eq : range (addZero M).row = insert 0 (range M.row) := by
    ext v
    constructor
    · rintro ⟨(_|x),rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x,rfl⟩
    · rintro (rfl | ⟨x,rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some x, rfl⟩
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row M, eq,
    Submodule.span_insert_zero]

theorem row_room (M : Matrix X Y ℝ) (bin : ∀ x y, M x y = 0 ∨ M x y = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nz : ∀ x, M.row x ≠ 0) :
    Below M.rank (Fintype.card X + 1, Fintype.card Y) := by
  have h := sizes _ (addZero_bits M bin) (addZero_rows M rows nz) (addZero_cols M cols)
  rwa [addZero_rank, Fintype.card_option] at h

theorem col_room (M : Matrix X Y ℝ) (bin : ∀ x y, M x y = 0 ∨ M x y = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nz : ∀ j, M.col j ≠ 0) :
    Below M.rank (Fintype.card X, Fintype.card Y + 1) := by
  have h := below_swap (row_room M.transpose (fun y x => bin x y) cols rows nz)
  rwa [Matrix.rank_transpose] at h

theorem both_room (M : Matrix X Y ℝ) (bin : ∀ x y, M x y = 0 ∨ M x y = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nz : ∀ x, M.row x ≠ 0) (nz' : ∀ j, M.col j ≠ 0) :
    Below M.rank (Fintype.card X + 1, Fintype.card Y + 1) := by
  have h := col_room _ (addZero_bits M bin) (addZero_rows M rows nz)
    (addZero_cols M cols) (addZero_nz M nz')
  rwa [addZero_rank, Fintype.card_option] at h

theorem origins (M : Matrix X Y ℝ) (bin : ∀ x y, M x y = 0 ∨ M x y = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (maximal : (Fintype.card X, Fintype.card Y) ∈ front M.rank) :
    (∃ x, M.row x = 0) ∧ (∃ y, M.col y = 0) := by
  constructor
  · by_contra! h
    have eq := antichain maximal (Prod.mk_le_mk.2 ⟨Nat.le_succ _,le_rfl⟩)
      (row_room M bin rows cols h)
    simpa using congrArg Prod.fst eq
  · by_contra! h
    have eq := antichain maximal (Prod.mk_le_mk.2 ⟨le_rfl,Nat.le_succ _⟩)
      (col_room M bin rows cols h)
    simpa using congrArg Prod.snd eq

/-- Rank and both nonzero conditions are exact, including the empty matrix. -/
theorem basic_sizes :
    (∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col ∧
      (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0)) ↔
    m ≤ a ∧ m ≤ b ∧ Below m (a+1,b+1) := by
  constructor
  · rintro ⟨M,rfl,bin,rows,cols,nz,nz'⟩
    exact ⟨M.rank_le_card_height.trans_eq (Fintype.card_fin a),
      M.rank_le_card_width.trans_eq (Fintype.card_fin b), by
        simpa using both_room M bin rows cols nz nz'⟩
  · rintro ⟨ha,hb,le⟩
    obtain ⟨M, hM, bin, rows, cols, hz, hw⟩ := realize (z := 0) (w := 0)
      (by decide) (by decide) ha hb le
    exact ⟨M, hM, bin, rows, cols, fun i hi => Nat.zero_ne_one (hz.1 ⟨i,hi⟩),
      fun j hj => Nat.zero_ne_one (hw.1 ⟨j,hj⟩)⟩

end SignProjection.Front.Parity
