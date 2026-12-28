module

public import Review.BinaryProductProof.FrontOrderBound

@[expose] public section

/-! # Partitioning the ones by the smaller number of nonzero types

Select representatives only to bound the counts. The partition itself is
on the original labels, with no nonzero or distinctness assumptions. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {I J : Type}

def types (v : I → J → ℝ) := range v \ {0}

private theorem choose_type (v : I → J → ℝ) :
    ∃ f : types v → I, ∀ t, v (f t) = t.val :=
  Classical.axiomOfChoice fun t : types v => t.property.1

private theorem restricted_rows {M : Matrix I J ℝ}
    {s : types M.row → I} {t : types M.col → J}
    (hs : ∀ i, M.row (s i) = i.val) (ht : ∀ j, M.col (t j) = j.val) :
    Function.Injective (M.submatrix s t).row ∧ ∀ i, (M.submatrix s t).row i ≠ 0 := by
  constructor
  · intro x y e
    apply Subtype.ext
    rw [← hs x, ← hs y]
    funext j
    by_cases h : M.col j = 0
    · exact (congrFun h (s x)).trans (congrFun h (s y)).symm
    let k : types M.col := ⟨M.col j, mem_range_self j, h⟩
    have eq : M.col (t k) = M.col j := ht k
    exact (congrFun eq (s x)).symm.trans ((congrFun e k).trans (congrFun eq (s y)))
  · intro x e
    apply x.property.2
    change x.val = 0
    rw [← hs x]
    funext j
    by_cases h : M.col j = 0
    · exact congrFun h (s x)
    let k : types M.col := ⟨M.col j, mem_range_self j, h⟩
    have eq : M.col (t k) = M.col j := ht k
    exact (congrFun eq (s x)).symm.trans (congrFun e k)

def Partition (M : Matrix I J ℝ) (q : ℕ) : Prop :=
  ∃ rows : Fin q → Set I, ∃ cols : Fin q → Set J, ∀ i j,
    (M i j = 1 ↔ ∃ k, i ∈ rows k ∧ j ∈ cols k) ∧
    ∀ k l, i ∈ rows k → j ∈ cols k → i ∈ rows l → j ∈ cols l → k = l

theorem partition_rows {q : ℕ} (M : Matrix I J ℝ)
    (e : types M.row ↪ Fin q) : Partition M q := by
  refine ⟨fun k => {i | ∃ r, e r = k ∧ M.row i = r.val},
    fun k => {j | ∃ r, e r = k ∧ r.val j = 1}, ?_⟩
  intro i j
  constructor
  · constructor
    · intro h
      have ne : M.row i ≠ 0 := fun zero => one_ne_zero (h.symm.trans (congrFun zero j))
      let r : types M.row := ⟨M.row i, mem_range_self i, ne⟩
      exact ⟨e r, ⟨r,rfl,rfl⟩, ⟨r,rfl,h⟩⟩
    · rintro ⟨_, ⟨r,rfl,eq⟩, ⟨t,et,one⟩⟩
      have h := e.injective et
      subst t
      exact (congrFun eq j).trans one
  · rintro _ _ ⟨r,rfl,hr⟩ _ ⟨t,rfl,ht⟩ _
    exact congrArg e (Subtype.ext (hr.symm.trans ht))

theorem partition_cols {q : ℕ} (M : Matrix I J ℝ)
    (e : types M.col ↪ Fin q) : Partition M q := by
  obtain ⟨cols,rows,h⟩ := partition_rows M.transpose e
  refine ⟨rows,cols,fun i j => ?_⟩
  constructor
  · exact (h j i).1.trans (exists_congr fun k => and_comm)
  · exact fun k l a b c d => (h j i).2 k l b a d c

theorem partition_bound [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (bits : ∀ i j, M i j = 0 ∨ M i j = 1) {m k : ℕ} (rank : M.rank ≤ m)
    (best : IsGreatest {n | attained m n n} k) : Partition M k := by
  let _ : Fintype (types M.row) := (show (types M.row).Finite from (Set.finite_range M.row).sdiff).fintype
  let _ : Fintype (types M.col) := (show (types M.col).Finite from (Set.finite_range M.col).sdiff).fintype
  obtain ⟨s,hs⟩ := choose_type M.row
  obtain ⟨t,ht⟩ := choose_type M.col
  obtain ⟨row,nzr⟩ := restricted_rows (M := M) hs ht
  obtain ⟨col,nzc⟩ := restricted_rows (M := M.transpose) ht hs
  have size := both_room (M.submatrix s t) (fun i j => bits _ _) row col nzr nzc
  have bound := raise_size size ((M.rank_submatrix_le s t).trans rank)
  have le : Fintype.card (types M.row) ≤ k ∨ Fintype.card (types M.col) ≤ k := by
    by_contra! h
    have hk : m ≤ k := (basic_sizes.1 best.1).1
    have fits : Below m (k+1+1,k+1+1) :=
      bound.mono (Prod.mk_le_mk.2 ⟨Nat.succ_le_succ h.1,Nat.succ_le_succ h.2⟩)
    have hgt : k+1 ≤ k := best.2 (basic_sizes.2
      ⟨Nat.le_succ_of_le hk,Nat.le_succ_of_le hk,fits⟩)
    omega
  rcases le with h | h
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (types M.row) ≤ Fintype.card (Fin k) by simpa only [Fintype.card_fin])
    exact partition_rows M e
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (types M.col) ≤ Fintype.card (Fin k) by simpa only [Fintype.card_fin])
    exact partition_cols M e

end SignProjection.Front.Parity
