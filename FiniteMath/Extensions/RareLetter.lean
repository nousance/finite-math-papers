module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Deleting the support of a sparse matrix.

For an indicator of a rare letter, the zero rectangle below omits
the letter. The field and the shape of the table are arbitrary.
-/
namespace GridProduct

open Finset Matrix Module

variable {I J K : Type*} [Fintype I] [Fintype J] [Field K] [DecidableEq K]

def supportOn (f : J → K) : Finset J := univ.filter (fun j => f j ≠ 0)

private theorem light (w : I → ℕ) (n t : ℕ) (hn : 0 < n)
    (hs : 4 * t * ∑ i, w i ≤ Fintype.card I * n) :
    ∃ P : Finset I, Fintype.card I ≤ 2 * P.card ∧
      ∀ i ∈ P, 2 * t * w i ≤ n := by
  classical
  let H := univ.filter (fun i => n < 2 * t * w i)
  have hb : H.card * n ≤ 2 * t * ∑ i, w i := by
    calc
      _ = ∑ _i ∈ H, n := by simp
      _ ≤ ∑ i ∈ H, 2 * t * w i := by
          exact Finset.sum_le_sum fun _ hi => ((mem_filter.mp hi).2).le
      _ ≤ ∑ i, 2 * t * w i :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = _ := (Finset.mul_sum ..).symm
  have h : 2 * H.card ≤ Fintype.card I := by
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith only [hb, hs]
  refine ⟨univ \ H, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  · intro i hi
    exact le_of_not_gt fun bad => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, bad⟩)

private theorem common_zero (A : Matrix I J K) (t : ℕ) (P : Finset I)
    (hr : A.rank ≤ t)
    (hw : ∀ i ∈ P, 2*t*(supportOn (A i)).card ≤ Fintype.card J) :
    ∃ Q : Finset J, Fintype.card J ≤ 2 * Q.card ∧
      ∀ i ∈ P, ∀ j ∈ Q, A i j = 0 := by
  classical
  let v : P → J → K := fun i => A i.val
  obtain ⟨ι, f, hf, hspan, hlin⟩ := exists_linearIndependent' K v
  let _ : Fintype ι := Fintype.ofInjective f hf
  have hb : Fintype.card ι ≤ t := by
    rw [← finrank_span_eq_card hlin, hspan]
    rw [← Matrix.finrank_span_range_row] at hr
    refine le_trans (Submodule.finrank_mono ?_) hr
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  let T := univ.biUnion (fun k : ι => supportOn (v (f k)))
  have hsize : 2 * T.card ≤ Fintype.card J := by
    by_cases ht : t = 0
    · have he : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
      simp [T]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ht)
    calc
      _ = 2 * t * T.card := by ring
      _ ≤ 2 * t * (∑ k : ι, (supportOn (v (f k))).card) :=
           Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ k : ι, 2 * t * (supportOn (v (f k))).card := Finset.mul_sum ..
      _ ≤ ∑ _k : ι, Fintype.card J :=
        Finset.sum_le_sum fun k _ => hw _ (f k).property
      _ = Fintype.card ι * Fintype.card J := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  refine ⟨univ \ T, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  · intro i hi j hj
    have hmem : A i ∈ Submodule.span K (Set.range (v ∘ f)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    refine Submodule.span_induction (p := fun x _ => x j = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨k, rfl⟩
      by_contra h
      exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨k, mem_univ k,
        mem_filter.mpr ⟨mem_univ j, h⟩⟩)
    · rfl
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ hx
      simp [hx]

/-- A table with rank at most t and at most 1/(4t) of its entries nonzero
has a zero rectangle retaining at least half of each side. -/
theorem sparse_rectangle (A : Matrix I J K) (t : ℕ) (hr : A.rank ≤ t)
    (hs : 4 * t * ∑ i, (supportOn (A i)).card ≤ Fintype.card I * Fintype.card J) :
    ∃ P : Finset I, ∃ Q : Finset J, Fintype.card I ≤ 2 * P.card ∧
      Fintype.card J ≤ 2 * Q.card ∧ ∀ i ∈ P, ∀ j ∈ Q, A i j = 0 := by
  classical
  by_cases hn : 0 < Fintype.card J
  · obtain ⟨P, hp, hw⟩ := light (fun i => (supportOn (A i)).card) _ t hn hs
    obtain ⟨Q, hq, hz⟩ := common_zero A t P hr hw
    exact ⟨P, Q, hp, hq, hz⟩
  · exact ⟨univ, ∅, by rw [card_univ]; omega, by omega, by simp⟩

#print axioms sparse_rectangle
end GridProduct

namespace GridProduct

open Finset Matrix Module

variable {I J K : Type*} [Fintype I] [Fintype J] [Field K]

omit [Fintype J] in
private theorem product_mem {U V : Type*} (a : U → J → K) (b : V → J → K)
    (x y : J → K) (hx : x ∈ Submodule.span K (Set.range a))
    (hy : y ∈ Submodule.span K (Set.range b)) :
    x*y ∈ Submodule.span K (Set.range fun uv : U × V => a uv.1*b uv.2) := by
  let P := Submodule.span K (Set.range fun uv : U × V => a uv.1*b uv.2)
  refine Submodule.span_induction (p := fun u _ => u*y ∈ P) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    refine Submodule.span_induction (p := fun v _ => a i*v ∈ P) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨(i,j), rfl⟩
    · rw [mul_zero]
      exact P.zero_mem
    · intro w z _ _ hw hz
      rw [mul_add]
      exact P.add_mem hw hz
    · intro c z _ hz
      rw [mul_smul_comm]
      exact P.smul_mem _ hz
  · rw [zero_mul]
    exact P.zero_mem
  · intro w z _ _ hw hz
    rw [add_mul]
    exact P.add_mem hw hz
  · intro c z _ hz
    rw [smul_mul_assoc]
    exact P.smul_mem _ hz

def pointwise (A B : Matrix I J K) : Matrix I J K :=
  Matrix.of fun i j => A i j * B i j

/-- Rank is submultiplicative for the entrywise product on any rectangle. -/
theorem pointwise_rank (A B : Matrix I J K) :
    (pointwise A B).rank ≤ A.rank * B.rank := by
  classical
  obtain ⟨U, f, hf, hA, lA⟩ := exists_linearIndependent' K A.row
  obtain ⟨V, g, hg, hB, lB⟩ := exists_linearIndependent' K B.row
  let _ : Fintype U := Fintype.ofInjective f hf
  let _ : Fintype V := Fintype.ofInjective g hg
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row A,
    ← Matrix.finrank_span_range_row B, ← hA, ← hB, finrank_span_eq_card lA,
    finrank_span_eq_card lB, ← Fintype.card_prod]
  let F := fun uv : U × V => A.row (f uv.1) * B.row (g uv.2)
  refine le_trans ?_ (finrank_range_le_card (R := K) F)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact product_mem (A.row ∘ f) (B.row ∘ g) (A.row i) (B.row i)
    (hA.symm ▸ Submodule.subset_span (Set.mem_range_self i))
    (hB.symm ▸ Submodule.subset_span (Set.mem_range_self i))

private def shifted (A : Matrix I J K) (s : K) : Matrix I J K :=
  Matrix.of fun i j => A i j - s

private theorem rank_shifted (A : Matrix I J K) (s : K) :
    (shifted A s).rank ≤ A.rank + 1 := by
  classical
  obtain ⟨U, f, hf, hA, lA⟩ := exists_linearIndependent' K A.row
  let _ : Fintype U := Fintype.ofInjective f hf
  let F : Option U → J → K := fun u => Option.elim u (fun _ => s) (A.row ∘ f)
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row A,
    ← hA, finrank_span_eq_card lA, ← Fintype.card_option]
  refine le_trans ?_ (finrank_range_le_card (R := K) F)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h : Submodule.span K (Set.range A.row) ≤ Submodule.span K (Set.range F) := by
    rw [← hA]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨some j,rfl⟩
  exact (Submodule.span K (Set.range F)).sub_mem
    (h (Submodule.subset_span (Set.mem_range_self i))) (Submodule.subset_span ⟨none,rfl⟩)

def avoid (A : Matrix I J K) (S : Finset K) : Matrix I J K :=
  Matrix.of fun i j => ∏ t ∈ S, (A i j - t)

/-- Rank of an entrywise polynomial vanishing at all letters in S. -/
theorem avoid_rank (A : Matrix I J K) (S : Finset K) :
    (avoid A S).rank ≤ (A.rank+1)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero, ← Matrix.finrank_span_range_row]
    let F : Unit → J → K := fun _ _ => 1
    refine le_trans ?_ ((finrank_range_le_card (R := K) F).trans_eq Fintype.card_unit)
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨(), by funext j; simp [F, avoid]⟩
  | @insert s S hs ih =>
    have eq : avoid A (insert s S) = pointwise (shifted A s) (avoid A S) := by
      ext i j
      simp [avoid, pointwise, shifted, Finset.prod_insert hs]
    rw [eq, card_insert_of_notMem hs, pow_succ']
    exact (pointwise_rank _ _).trans (Nat.mul_le_mul (rank_shifted A s) ih)

variable [DecidableEq K]

/-- If the exceptional letter b occurs at most once per 4(rank A + 1)^|S|
entries, a rectangle retaining half of each index set omits it entirely. -/
theorem remove_letter (A : Matrix I J K) (S : Finset K) (b : K) (hb : b ∉ S)
    (alphabet : ∀ i j, A i j = b ∨ A i j ∈ S)
    (sparse : 4 * (A.rank+1)^S.card * ∑ i, (univ.filter fun j => A i j = b).card ≤
      Fintype.card I * Fintype.card J) :
    ∃ P : Finset I, ∃ Q : Finset J, Fintype.card I ≤ 2 * P.card ∧
      Fintype.card J ≤ 2 * Q.card ∧ ∀ i ∈ P, ∀ j ∈ Q, A i j ∈ S := by
  have letters (i : I) (j : J) : avoid A S i j ≠ 0 ↔ A i j = b := by
    simp only [avoid, Matrix.of_apply, Finset.prod_ne_zero_iff, sub_ne_zero]
    constructor
    · intro h
      exact (alphabet i j).resolve_right fun he => h _ he rfl
    · intro he t ht h
      exact hb ((he.symm.trans h).symm ▸ ht)
  have support (i : I) :
      supportOn (avoid A S i) = univ.filter fun j => A i j = b := by
    ext j
    simp [supportOn, letters]
  obtain ⟨P,Q,hP,hQ,zero⟩ := sparse_rectangle (avoid A S) _ (avoid_rank A S)
    (by simp_rw [support]; exact sparse)
  refine ⟨P,Q,hP,hQ,fun i hi j hj => (alphabet i j).resolve_left ?_⟩
  exact fun h => (letters i j).mpr h (zero i hi j hj)

#print axioms remove_letter
end GridProduct
