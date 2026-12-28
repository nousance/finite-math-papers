module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # The largest maximal minor of a family of integer vectors

For the peeling step in the proof of Theorem 10.1: appending `h` vectors with entries in
`{-1,0,1}` to `d'` vectors multiplies the largest maximal minor by at most `(d'+h)^h`. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset Module
open scoped Classical

variable {s d : ℕ}

/-- The square matrix of the coordinates `f` of the vectors `A`, vectors in columns. -/
def sub (A : Fin d → Fin s → ℤ) (f : Fin d → Fin s) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i k => A k (f i)

/-- The largest maximal minor. -/
def topMinor (A : Fin d → Fin s → ℤ) : ℕ :=
  univ.sup fun f : Fin d → Fin s => (sub A f).det.natAbs

theorem le_topMinor (A : Fin d → Fin s → ℤ) (f : Fin d → Fin s) :
    (sub A f).det.natAbs ≤ topMinor A :=
  Finset.le_sup (f := fun f : Fin d → Fin s => (sub A f).det.natAbs) (mem_univ f)

theorem topMinor_zero (A : Fin 0 → Fin s → ℤ) : topMinor A = 1 := by
  have : ∀ f : Fin 0 → Fin s, (sub A f).det.natAbs = 1 := fun f => by simp
  unfold topMinor
  simp

theorem topMinor_attained (A : Fin d → Fin s → ℤ) (h : 1 ≤ topMinor A) :
    ∃ f, (sub A f).det.natAbs = topMinor A := by
  have hne : (univ : Finset (Fin d → Fin s)).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    unfold topMinor at h
    rw [h0, Finset.sup_empty] at h
    simp at h
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_eq_sup univ hne
    (fun f : Fin d → Fin s => (sub A f).det.natAbs)
  exact ⟨f, hf.symm⟩

/-- One more vector with entries in `{-1,0,1}`. -/
theorem topMinor_snoc (A : Fin (d+1) → Fin s → ℤ) (h1 : ∀ i, |A (Fin.last d) i| ≤ 1) :
    topMinor A ≤ (d+1) * topMinor (fun k : Fin d => A k.castSucc) := by
  refine Finset.sup_le fun f _ => ?_
  have key : |(sub A f).det| ≤ (d+1) * topMinor (fun k : Fin d => A k.castSucc) := by
    rw [Matrix.det_succ_column _ (Fin.last d)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin (d+1), (topMinor (fun k : Fin d => A k.castSucc) : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have e : (sub A f).submatrix i.succAbove (Fin.last d).succAbove =
              sub (fun k : Fin d => A k.castSucc) (fun j => f (i.succAbove j)) := by
            ext a b; simp [sub]
          rw [e]
          have h2 := le_topMinor (fun k : Fin d => A k.castSucc) (fun j => f (i.succAbove j))
          have h3 : |(sub (fun k : Fin d => A k.castSucc) (fun j => f (i.succAbove j))).det| ≤
              (topMinor (fun k : Fin d => A k.castSucc) : ℤ) := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast h2
          have h4 : |sub A f i (Fin.last d)| ≤ 1 := h1 (f i)
          calc _ ≤ 1 * (topMinor (fun k : Fin d => A k.castSucc) : ℤ) :=
                mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
            _ = _ := one_mul _
      _ = _ := by simp
  rw [Int.abs_eq_natAbs] at key
  exact_mod_cast key

/-- `h` more vectors with entries in `{-1,0,1}`. -/
theorem topMinor_append (n h : ℕ) (hn : d + h ≤ n) (A : Fin (d+h) → Fin s → ℤ)
    (h1 : ∀ k i, |A (Fin.natAdd d k) i| ≤ 1) :
    topMinor A ≤ n ^ h * topMinor (fun k : Fin d => A (Fin.castAdd h k)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e1 := topMinor_snoc (d := d+h) A (fun i => h1 (Fin.last h) i)
    have e2 := ih (by omega) (fun k => A k.castSucc) (fun k i => h1 k.castSucc i)
    calc topMinor A ≤ (d+h+1) * topMinor (fun k : Fin (d+h) => A k.castSucc) := e1
      _ ≤ n * (n^h * topMinor (fun k : Fin d => A (Fin.castAdd (h+1) k))) :=
          Nat.mul_le_mul (by omega) e2
      _ = _ := by ring

/-- An independent family extends to a basis by members of a spanning set. -/
theorem extend_fin {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (S : Set V) (hS : Submodule.span ℚ S = ⊤) (u : Fin d → V) (hu : LinearIndependent ℚ u)
    (h : ℕ) (hd : d + h ≤ finrank ℚ V) :
    ∃ E : Fin (d+h) → V, LinearIndependent ℚ E ∧ (∀ k, E (Fin.castAdd h k) = u k) ∧
      ∀ k, E (Fin.natAdd d k) ∈ S := by
  induction h with
  | zero => exact ⟨u, hu, fun k => rfl, fun k => k.elim0⟩
  | succ h ih =>
    obtain ⟨E, hE, hu', hS'⟩ := ih (by omega)
    have : ∃ v ∈ S, v ∉ Submodule.span ℚ (Set.range E) := by
      by_contra hc
      push Not at hc
      have h1 : Submodule.span ℚ (Set.range E) = ⊤ := by
        rw [eq_top_iff, ← hS, Submodule.span_le]; exact hc
      have h2 := finrank_span_eq_card hE
      rw [h1, finrank_top, Fintype.card_fin] at h2
      omega
    obtain ⟨v, hv, hvn⟩ := this
    refine ⟨(Fin.snoc E v : Fin (d+h+1) → V), linearIndependent_finSnoc.mpr ⟨hE, hvn⟩, ?_, ?_⟩
    · intro k
      have : Fin.castAdd (h+1) k = (Fin.castAdd h k).castSucc := rfl
      rw [this, Fin.snoc_castSucc]; exact hu' k
    · intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have : Fin.natAdd d (Fin.last h) = Fin.last (d+h) := rfl
        rw [this, Fin.snoc_last]; exact hv
      · have : Fin.natAdd d j.castSucc = (Fin.natAdd d j).castSucc := rfl
        rw [this, Fin.snoc_castSucc]; exact hS' j

/-- The coordinate rows of independent vectors span. -/
theorem rows_span (A : Fin d → Fin s → ℤ)
    (hA : LinearIndependent ℚ fun k i => (A k i : ℚ)) :
    Submodule.span ℚ (Set.range fun i k => (A k i : ℚ)) = ⊤ := by
  let M : Matrix (Fin d) (Fin s) ℚ := Matrix.of fun k i => (A k i : ℚ)
  have h1 : M.rank = d := by
    have := LinearIndependent.rank_matrix (M := M) hA
    simpa using this
  rw [← Matrix.finrank_span_range_col] at h1
  exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h1)

theorem det_ne_of_li (M : Matrix (Fin d) (Fin d) ℤ)
    (h : LinearIndependent ℚ fun i k => (M i k : ℚ)) : M.det ≠ 0 := by
  have h1 : IsUnit (M.map (Int.cast : ℤ → ℚ)) :=
    Matrix.linearIndependent_row_iff_isUnit.mp h
  rw [Matrix.isUnit_iff_isUnit_det] at h1
  intro h0
  have : (M.map (Int.cast : ℤ → ℚ)).det = ((M.det : ℤ) : ℚ) := by
    have := (Int.castRingHom ℚ).map_det M
    simpa using this.symm
  rw [this, h0] at h1
  simp at h1

theorem topMinor_pos (A : Fin d → Fin s → ℤ)
    (hA : LinearIndependent ℚ fun k i => (A k i : ℚ)) : 1 ≤ topMinor A := by
  obtain ⟨E, hE, -, hS⟩ := extend_fin (d := 0) _ (rows_span A hA) (fun k => k.elim0)
    linearIndependent_empty_type d (by simp)
  choose f hf using hS
  let f' : Fin d → Fin s := f
  have : (sub A f').det ≠ 0 := by
    apply det_ne_of_li
    have h2 := hE.comp (Fin.natAdd 0) (Fin.natAdd_injective _ _)
    have : (fun i k => ((sub A f' i k : ℤ) : ℚ)) = E ∘ Fin.natAdd 0 := by
      funext i; exact hf i
    rw [this]; exact h2
  exact (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr this)).trans (le_topMinor A f')

theorem card_le_of_li (A : Fin d → Fin s → ℤ)
    (hA : LinearIndependent ℚ fun k i => (A k i : ℚ)) : d ≤ s := by
  simpa using hA.fintype_card_le_finrank

end FiniteMath.SymmNaming
