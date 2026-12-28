module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.ProductCompleteProof.Bounds
public import Review.ProductCompleteProof.Signs

@[expose] public section

/-! # Counting all complete tables

A table without repeated rows or columns is complete if no further distinct row or column can
be adjoined to it at the same rank. The statements bound the number of complete zero-one tables
of rank `d` up to permutations of the rows and of the columns, and the number of complete
tables of signs of rank `d+1` up to permutations and sign changes of the rows and of the
columns. In a table of signs, equal and opposite lines count as repeated. -/

noncomputable section
namespace FiniteMath.Verification.ProductComplete

/-- A table with `a` rows and `b` columns. -/
structure Table where
  a : ℕ
  b : ℕ
  entry : Matrix (Fin a) (Fin b) ℝ

/-- The table with one more row. -/
def addRow {I J : Type} (M : Matrix I J ℝ) (v : J → ℝ) : Matrix (Option I) J ℝ :=
  Matrix.of fun i => i.elim v M

/-- A zero-one table with no repeated rows. Every zero-one row that keeps the rank is present
already. -/
def BinaryRows {I J : Type} [Fintype J] (M : Matrix I J ℝ) : Prop :=
  Function.Injective M.row ∧
    ∀ v : J → ℝ, (∀ j, v j = 0 ∨ v j = 1) → (addRow M v).rank = M.rank → ∃ i, M.row i = v

/-- The complete zero-one tables of rank `d`. -/
def binary (d : ℕ) : Set Table :=
  {T | T.entry.rank = d ∧ (∀ i j, T.entry i j = 0 ∨ T.entry i j = 1) ∧
    BinaryRows T.entry ∧ BinaryRows T.entry.transpose}

/-- A table of signs with no two equal or opposite rows. For every row of signs that keeps the
rank, this row or its negative is present already. -/
def SignRows {I J : Type} [Fintype J] (M : Matrix I J ℝ) : Prop :=
  (∀ i j, M.row i = M.row j ∨ M.row i = -M.row j → i = j) ∧
    ∀ v : J → ℝ, (∀ j, v j = 1 ∨ v j = -1) → (addRow M v).rank = M.rank →
      ∃ i, M.row i = v ∨ M.row i = -v

/-- The complete tables of signs of rank `r`. -/
def signs (r : ℕ) : Set Table :=
  {T | T.entry.rank = r ∧ (∀ i j, T.entry i j = 1 ∨ T.entry i j = -1) ∧
    SignRows T.entry ∧ SignRows T.entry.transpose}

/-- The tables agree up to permutations of the rows and of the columns. -/
def Permuted (S T : Table) : Prop :=
  ∃ (e : Fin S.a ≃ Fin T.a) (f : Fin S.b ≃ Fin T.b), ∀ i j, S.entry i j = T.entry (e i) (f j)

/-- The tables agree up to permutations and sign changes of the rows and of the columns. -/
def SignPermuted (S T : Table) : Prop :=
  ∃ (e : Fin S.a ≃ Fin T.a) (f : Fin S.b ≃ Fin T.b) (r : Fin S.a → ℝ) (c : Fin S.b → ℝ),
    (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
    ∀ i j, S.entry i j = r i * c j * T.entry (e i) (f j)

/-- The classes of the tables in `S` for the relation `R`. -/
def classes (R : Table → Table → Prop) (S : Set Table) : Set (Set Table) :=
  (fun T => {T' ∈ S | R T T'}) '' S

/-- The number of complete zero-one tables of rank `d`, up to permutations. -/
def binaryCount (d : ℕ) : ℕ := (classes Permuted (binary d)).ncard

/-- The number of complete tables of signs of rank `r`, up to permutations and sign changes. -/
def signCount (r : ℕ) : ℕ := (classes SignPermuted (signs r)).ncard

open SignProjection.Complete

private theorem sign_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem sign_sq {a : ℝ} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> norm_num

/-- Both relations are equivalence relations. -/
theorem relations : Equivalence Permuted ∧ Equivalence SignPermuted := by
  constructor
  · refine ⟨fun S => ⟨.refl _, .refl _, fun _ _ => rfl⟩, ?_, ?_⟩
    · rintro S T ⟨e, f, h⟩
      exact ⟨e.symm, f.symm, fun i j => by rw [h]; simp⟩
    · rintro S T U ⟨e, f, h⟩ ⟨e', f', h'⟩
      exact ⟨e.trans e', f.trans f', fun i j => by rw [h, h']; rfl⟩
  · refine ⟨fun S => ⟨.refl _, .refl _, 1, 1, fun _ => .inl rfl, fun _ => .inl rfl,
      fun _ _ => by simp⟩, ?_, ?_⟩
    · rintro S T ⟨e, f, r, c, hr, hc, h⟩
      refine ⟨e.symm, f.symm, r ∘ e.symm, c ∘ f.symm, fun i => hr _, fun j => hc _,
        fun i j => ?_⟩
      rw [h, e.apply_symm_apply, f.apply_symm_apply]
      have a := sign_sq (hr (e.symm i))
      have b := sign_sq (hc (f.symm j))
      simp only [Function.comp_apply]
      linear_combination (-(c (f.symm j) * c (f.symm j)) * T.entry i j) * a - T.entry i j * b
    · rintro S T U ⟨e, f, r, c, hr, hc, h⟩ ⟨e', f', r', c', hr', hc', h'⟩
      refine ⟨e.trans e', f.trans f', fun i => r i * r' (e i), fun j => c j * c' (f j),
        fun i => sign_mul (hr _) (hr' _), fun j => sign_mul (hc _) (hc' _), fun i j => ?_⟩
      rw [h, h']
      simp only [Equiv.trans_apply]
      ring

private theorem same_rank {I J : Type} [Finite I] [Fintype J] (M : Matrix I J ℝ) {v : J → ℝ}
    (h : v ∈ Submodule.span ℝ (Set.range M.row)) : (addRow M v).rank = M.rank := by
  haveI := Fintype.ofFinite I
  have e : Set.range (addRow M v).row = insert v (Set.range M.row) := by
    ext w
    constructor
    · rintro ⟨_ | i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row M, e,
    Submodule.span_insert_eq_span h]

private theorem full {d : ℕ} {T : Table} (h : T ∈ binary d) : Full T.entry :=
  ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, fun v bv hv => h.2.2.1.2 v bv (same_rank _ hv),
    fun v bv hv => h.2.2.2.2 v bv (same_rank T.entry.transpose hv)⟩

private theorem full_signs {r : ℕ} {T : Table} (h : T ∈ signs r) : FullSigns T.entry :=
  ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, fun v bv hv => h.2.2.1.2 v bv (same_rank _ hv),
    fun v bv hv => h.2.2.2.2 v bv (same_rank T.entry.transpose hv)⟩

private theorem binary_classes (d : ℕ) :
    (classes Permuted (binary d)).Finite ∧ binaryCount d ≤ bound d := by
  have h := classes_le relations.1 (binary d) (fun T (c : Code d) => Coded T.entry c)
    (fun T hT => exists_code (full hT) ⟨inferInstance, hT.1⟩)
    fun T hT T' hT' c hc hc' => same_code (full hT) (full hT') hc hc'
  rw [card_code] at h
  exact h

private theorem sign_classes (d : ℕ) :
    (classes SignPermuted (signs (d+1))).Finite ∧ signCount (d+1) ≤ bound d := by
  have h := classes_le relations.2 (signs (d+1)) (fun T (c : Code d) =>
      ∃ (N : Matrix (Fin T.a) (Fin T.b) ℝ) (s : Fin T.a → ℝ) (t : Fin T.b → ℝ),
        (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧ Full N ∧
        (∀ i j, T.entry i j = s i * t j * (1 - 2 * N i j)) ∧ Coded N c)
    (fun T hT => by
      obtain ⟨N, s, t, hs, ht, fN, rk, eq⟩ := to_binary (full_signs hT) hT.1
      obtain ⟨c, hc⟩ := exists_code fN ⟨inferInstance, rk⟩
      exact ⟨c, N, s, t, hs, ht, fN, eq, hc⟩)
    fun T _ T' _ c ⟨N, s, t, hs, ht, fN, eq, hc⟩ ⟨N', s', t', hs', ht', fN', eq', hc'⟩ => by
      obtain ⟨e, f, h⟩ := same_code fN fN' hc hc'
      refine ⟨e, f, fun i => s i * s' (e i), fun j => t j * t' (f j),
        fun i => sign_mul (hs _) (hs' _), fun j => sign_mul (ht _) (ht' _), fun i j => ?_⟩
      rw [eq, eq', h]
      have a := sign_sq (hs' (e i))
      have b := sign_sq (ht' (f j))
      linear_combination
        (-(s i * t j * (1 - 2 * N' (e i) (f j)) * (t' (f j) * t' (f j)))) * a -
          s i * t j * (1 - 2 * N' (e i) (f j)) * b
  rw [card_code] at h
  exact h

/-- The numbers are finite and satisfy the bound. -/
theorem complete_tables {d p : ℕ} (pos : 1 ≤ d) (hp : p = (d+1).choose 2) :
    (classes Permuted (binary d)).Finite ∧ (classes SignPermuted (signs (d+1))).Finite ∧
    binaryCount d ≤ 2^(d * (d + ⌊(d/2 : ℝ) * Real.logb 2 d⌋₊)) * (p+1)^p ∧
    signCount (d+1) ≤ 2^(d * (d + ⌊(d/2 : ℝ) * Real.logb 2 d⌋₊)) * (p+1)^p := by
  subst hp
  exact ⟨(binary_classes d).1, (sign_classes d).1, (binary_classes d).2, (sign_classes d).2⟩

#print axioms complete_tables

private theorem log_le {n d : ℕ} (pos : 1 ≤ d) (h : n ≤ bound d) :
    Real.log n ≤ 7/2 * (d^2 * Real.log (2*d)) := by
  refine le_trans ?_ (log_bound pos)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (1 : ℝ) ≤ bound d := by exact_mod_cast bound_pos d
    simpa using Real.log_nonneg this
  · exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)

/-- Both logarithms are at most a constant times `d ^ 2 * log (2 * d)`. -/
theorem logarithms : ∃ C : ℝ, ∀ d : ℕ, 1 ≤ d →
    Real.log (binaryCount d) ≤ C * (d^2 * Real.log (2*d)) ∧
    Real.log (signCount (d+1)) ≤ C * (d^2 * Real.log (2*d)) :=
  ⟨7/2, fun d pos => ⟨log_le pos (binary_classes d).2, log_le pos (sign_classes d).2⟩⟩

/-- All complete tables of signs of the ranks `1` to `r`, counted twice for the two choices of
the side that is called the rows. -/
theorem all_ranks {r : ℕ} (pos : 1 ≤ r) :
    (∀ j ∈ Finset.Icc 1 r, (classes SignPermuted (signs j)).Finite) ∧
    ∑ j ∈ Finset.Icc 1 r, 2 * signCount j ≤ 2^(4 * r^2 * Nat.clog 2 (2*r)) := by
  have key (j) (hj : j ∈ Finset.Icc 1 r) :
      (classes SignPermuted (signs j)).Finite ∧ signCount j ≤ bound (j - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
    exact sign_classes d
  refine ⟨fun j hj => (key j hj).1, le_trans (Finset.sum_le_sum fun j hj => ?_) (sum_bound pos)⟩
  exact Nat.mul_le_mul_left _ (key j hj).2

end FiniteMath.Verification.ProductComplete
