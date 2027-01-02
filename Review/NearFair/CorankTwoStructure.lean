module

public import Review.NearFair.CopyCover
public import Review.NearFair.Analytic.OneRow

@[expose] public section

/-!
# Deterministic corank-two case cover

Outside the canonical structured union, deleting one member of a signed
copy pair leaves no proportional rows. The rank is unchanged. Thus all
unstructured corank-two matrices with a row or column pair reduce to the
pairless rectangular event; the remaining matrices are pairless on both
sides.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic

noncomputable section

def SignedCopy {ι κ : Type*} (A : ι → κ → Bool) (i j : ι) (s : Bool) : Prop :=
  ∀ k, A j k = xor s (A i k)

theorem xor_copy_symm (s a b : Bool) (h : a = xor s b) : b = xor s a := by
  cases s <;> cases a <;> cases b <;> simp_all

theorem signedCopy_symm {ι κ : Type*} (A : ι → κ → Bool) (i j : ι) (s : Bool)
    (h : SignedCopy A i j s) : SignedCopy A j i s := fun k => xor_copy_symm s _ _ (h k)

def embeddingThree {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fin 3 ↪ Fin n := ⟨![i, j, k], by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all⟩

def embeddingFour {n : ℕ} (i j u v : Fin n) (hij : i ≠ j) (hiu : i ≠ u) (hiv : i ≠ v)
    (hju : j ≠ u) (hjv : j ≠ v) (huv : u ≠ v) : Fin 4 ↪ Fin n := ⟨![i, j, u, v], by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all⟩

theorem triple_rows_have_label {m n : ℕ} (A : Fin m → Fin n → Bool)
    (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : Bool)
    (ha : SignedCopy A i j a) (hb : SignedCopy A i k b) :
    ∃ l : Copy2Label m, columnEvent (copy2Pattern l) A := by
  let e := embeddingThree i j k hij hik hjk
  obtain ⟨l, hl⟩ := triplePattern_has_canonical_label e a b
  refine ⟨l, fun t => (hl (fun r => A r t)).mp ?_⟩
  exact ⟨ha t, hb t⟩

theorem disjoint_pairs_have_label {m n : ℕ} (A : Fin m → Fin n → Bool)
    (i j u v : Fin m) (hij : i ≠ j) (hiu : i ≠ u) (hiv : i ≠ v)
    (hju : j ≠ u) (hjv : j ≠ v) (huv : u ≠ v) (a b : Bool)
    (ha : SignedCopy A i j a) (hb : SignedCopy A u v b) :
    ∃ l : Copy2Label m, columnEvent (copy2Pattern l) A := by
  let e := embeddingFour i j u v hij hiu hiv hju hjv huv
  obtain ⟨l, hl⟩ := pairPattern_has_canonical_label e a b
  refine ⟨l, fun t => (hl (fun r => A r t)).mp ?_⟩
  exact ⟨ha t, hb t⟩

/-- A second pair avoiding the chosen deleted row would already give a
canonical structured label. This is the needed uniqueness statement. -/
theorem copy_and_avoiding_pair_have_label {m n : ℕ} (A : Fin m → Fin n → Bool)
    (i j u v : Fin m) (hij : i ≠ j) (huv : u ≠ v) (huj : u ≠ j) (hvj : v ≠ j)
    (a b : Bool) (ha : SignedCopy A i j a) (hb : SignedCopy A u v b) :
    ∃ l : Copy2Label m, columnEvent (copy2Pattern l) A := by
  by_cases hui : u = i
  · subst u
    exact triple_rows_have_label A i j v hij huv hvj.symm a b ha hb
  · by_cases hvi : v = i
    · subst v
      exact triple_rows_have_label A i j u hij (Ne.symm hui) huj.symm a b ha
        (signedCopy_symm A u i b hb)
    · exact disjoint_pairs_have_label A i j u v hij (Ne.symm hui) (Ne.symm hvi) huj.symm hvj.symm huv a b ha hb

theorem proportional_sign_rows_are_copies {m n : ℕ} (hn : 0 < n)
    (A : Fin m → Fin n → Bool) (i j : Fin m) (c : ℝ)
    (h : signMatrixRect A j = c • signMatrixRect A i) :
    ∃ s : Bool, SignedCopy A i j s := by
  let k : Fin n := ⟨0, hn⟩
  have hk := congrFun h k
  change (if A j k then (1 : ℝ) else -1) = c * (if A i k then 1 else -1) at hk
  have hc : c = 1 ∨ c = -1 := by
    cases hjk : A j k <;> cases hik : A i k <;> norm_num [hjk, hik] at hk
    all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  rcases hc with rfl | rfl
  · refine ⟨false, fun t => ?_⟩
    have ht := congrFun h t
    change (if A j t then (1 : ℝ) else -1) = 1 * (if A i t then 1 else -1) at ht
    cases hj : A j t <;> cases hi : A i t <;> norm_num [hj, hi] at ht <;> norm_num [hj, hi]
  · refine ⟨true, fun t => ?_⟩
    have ht := congrFun h t
    change (if A j t then (1 : ℝ) else -1) = -1 * (if A i t then 1 else -1) at ht
    cases hj : A j t <;> cases hi : A i t <;> norm_num [hj, hi] at ht <;> norm_num [hj, hi]

theorem noProportionalRows_iff_no_copy {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n → Bool) :
    NoProportionalRows (signMatrixRect A) ↔
      ∀ i j : Fin m, i ≠ j → ∀ s : Bool, ¬SignedCopy A i j s := by
  constructor
  · intro h i j hij s hs
    exact h j i hij.symm (copySign s) (signMatrix_rows_proportional_of_xor A s i j hs)
  · intro h i j hij c hc
    obtain ⟨s, hs⟩ := proportional_sign_rows_are_copies hn A j i c hc
    exact h j i hij.symm s hs

theorem drop_copy_pairless {m n : ℕ} (hn : 0 < n) (A : Fin (m + 1) → Fin n → Bool)
    (i j : Fin (m + 1)) (hij : i ≠ j) (s : Bool) (hcopy : SignedCopy A i j s)
    (hstructured : ¬∃ l : Copy2Label (m + 1), columnEvent (copy2Pattern l) A) :
    NoProportionalRows (signMatrixRect (dropRow j A)) := by
  apply (noProportionalRows_iff_no_copy hn (dropRow j A)).mpr
  intro u v huv t ht
  apply hstructured
  exact copy_and_avoiding_pair_have_label A i j (j.succAbove u) (j.succAbove v) hij
    (Fin.succAbove_right_injective.ne huv) (Fin.succAbove_ne j u) (Fin.succAbove_ne j v) s t hcopy ht

theorem drop_copy_rank_eq {m n : ℕ} (A : Fin (m + 1) → Fin n → Bool)
    (i j : Fin (m + 1)) (hij : i ≠ j) (s : Bool) (hcopy : SignedCopy A i j s) :
    (signMatrixRect (dropRow j A)).rank = (signMatrixRect A).rank := by
  have hrel := UniformCorank.proportional_row_vecMul_eq_zero (signMatrixRect A) (copySign s)
    (signMatrix_rows_proportional_of_xor A s i j hcopy)
  have hj : (copyRelation (copySign s) i j) j ≠ 0 := by simp [copyRelation, Ne.symm hij]
  have hker := dropRow_kernel_iff A (copyRelation (copySign s) i j) hrel hj
  apply UniformCorank.rank_eq_of_ker_mulVecLin_eq (signMatrixRect A) (signMatrixRect (dropRow j A))
  ext x
  exact hker x

end

end NearFair
