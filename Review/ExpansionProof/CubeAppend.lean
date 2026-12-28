module

public import Review.ExpansionProof.CubePairs

@[expose] public section

/-!
# Appending a vertex in the row space

All vertices on a row-rank failure lead to a square of corank at least two.
On full row rank without a signed column pair, the vertices beyond the
sampled rows give pair-free singular squares. In particular a zero column
in the retained array needs no separate exception.
-/

noncomputable section
namespace FiniteMath.Boundary.Cube

open Finset
open scoped Classical

variable {m l : ℕ}

def charged (x : Sample m l) : Finset (Fin l → Bool) :=
  if full (mat x) then
    if hasColPair x then ∅ else (sectionBits x).filter fun b => ¬existing x b
  else sectionBits x

def badSquare (y : Sample l l) : Prop :=
  (¬ full (mat y) ∧ pairFree y) ∨ ((mat y).map (Int.castRingHom ℝ)).rank ≤ l - 2

theorem first_row {y : Sample (m+1) l} {b : Fin l → Bool}
    (hy : transpose y 0 = cubeWord b) : cubeRow y 0 = cubeVertex b := by
  funext j
  change (vector (transpose y 0) j : ℝ) = _
  rw [hy, cubeWord_vertex]

theorem rank_append {y : Sample (m+1) l} {b : Fin l → Bool}
    (hy : transpose y 0 = cubeWord b) (hb : b ∈ sectionBits (dropRow 0 y)) :
    ((mat y).map (Int.castRingHom ℝ)).rank ≤
      ((mat (dropRow 0 y)).map (Int.castRingHom ℝ)).rank := by
  rw [← span_finrank, ← span_finrank]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 0
  · rw [hi, first_row hy]
    exact (mem_filter.mp hb).2
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    exact row_mem (dropRow 0 y) k

private theorem fresh_columns {y : Sample (m+1) l} {b : Fin l → Bool}
    (hy : transpose y 0 = cubeWord b) (hp : ¬hasColPair (dropRow 0 y)) :
    colsPairFree y := by
  constructor
  · intro i hi
    have h : cubeVertex b i = 0 := by rw [← first_row hy, cubeRow, hi]; simp
    cases hbi : b i <;> norm_num [cubeVertex, hbi] at h
  · intro i j hij
    constructor
    · exact fun he => hp ⟨i, j, hij, Or.inl (funext fun k =>
        congrFun he ((0 : Fin (m+1)).succAbove k))⟩
    · exact fun he => hp ⟨i, j, hij, Or.inr (funext fun k =>
        congrFun he ((0 : Fin (m+1)).succAbove k))⟩

private theorem fresh_rows {y : Sample (m+1) (m+1)} {b : Fin (m+1) → Bool}
    (hy : transpose y 0 = cubeWord b) (hx : full (mat (dropRow 0 y)))
    (hf : ¬existing (dropRow 0 y) b) : colsPairFree (transpose y) := by
  let x := dropRow 0 y
  let s := (0 : Fin (m+1)).succAbove
  have hi := signedRow_injective hx
  have hs (k) : cubeRow y (s k) = cubeRow x k := rfl
  have sep (k) : cubeRow y 0 ≠ cubeRow y (s k) ∧ cubeRow y 0 ≠ -cubeRow y (s k) := by
    rw [first_row hy, hs]
    exact ⟨fun h => hf ⟨(k, true), h.symm⟩, fun h => hf ⟨(k, false), h.symm⟩⟩
  have nz (i) : cubeRow y i ≠ 0 := by
    by_cases h : i = 0
    · rw [h, first_row hy]
      intro he
      have hz := congrFun he 0
      cases hb : b 0 <;> norm_num [cubeVertex, hb] at hz
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      intro he
      have h0 : cubeRow x k = 0 := he
      have h1 : signedRow x (k, true) = signedRow x (k, false) := by
        simp [signedRow, h0]
      exact (by decide : true ≠ false) (congrArg Prod.snd (hi h1))
  have distinct (i j) (hij : i ≠ j) :
      cubeRow y i ≠ cubeRow y j ∧ cubeRow y i ≠ -cubeRow y j := by
    by_cases h : i = 0
    · subst i
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      exact sep k
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    by_cases h' : j = 0
    · subst j
      exact ⟨(sep k).1.symm, fun he => (sep k).2 (by rw [he, neg_neg])⟩
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq h'
    constructor
    · intro he
      have he' : signedRow x (k, true) = signedRow x (t, true) := he
      exact hij (congrArg s (congrArg Prod.fst (hi he')))
    · intro he
      have he' : signedRow x (k, true) = signedRow x (t, false) := he
      exact hij (congrArg s (congrArg Prod.fst (hi he')))
  have cast (i j) : cubeRow y i j = (vector (transpose y i) j : ℝ) := rfl
  constructor
  · intro i h
    exact nz i (funext fun j => by simp [cast, h])
  · intro i j hij
    exact ⟨fun he => (distinct i j hij).1 (funext fun k => by simp [cast, he]),
      fun he => (distinct i j hij).2 (funext fun k => by simp [cast, he])⟩

theorem badSquare_of_charged {y : Sample (m+1) (m+1)} {b : Fin (m+1) → Bool}
    (hy : transpose y 0 = cubeWord b) (hb : b ∈ charged (dropRow 0 y)) : badSquare y := by
  have hle := Matrix.rank_le_height ((mat (dropRow 0 y)).map (Int.castRingHom ℝ))
  unfold charged at hb
  split at hb
  · rename_i hx
    split at hb
    · simp at hb
    · rename_i hp
      have h := (mem_filter.mp hb)
      have hr := (rank_append hy h.1).trans hle
      exact Or.inl ⟨fun he => (Nat.ne_of_lt (Nat.lt_succ_of_le hr))
        ((full_iff_real_rank_eq _).mp he), fresh_columns hy hp, fresh_rows hy hx h.2⟩
  · rename_i hx
    rw [full_iff_real_rank_eq] at hx
    have hr := rank_append hy hb
    right
    omega

end FiniteMath.Boundary.Cube
end
