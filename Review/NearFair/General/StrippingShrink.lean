module
public import Review.NearFair.General.StrippingMaximal
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def shrinkParent {n : ℕ} (l : CopyPartition n) (S : Finset (Fin n)) (i : Fin n) : Fin n :=
  if i ∈ S then copyParent l i else i

def shrinkOrientation {n : ℕ} (l : CopyPartition n) (S : Finset (Fin n)) (i : Fin n) : Bool :=
  if i ∈ S then copyOrientation l i else false

theorem shrinkParent_eq_self_iff {n : ℕ} (l : CopyPartition n) (S : Finset (Fin n))
    (hS : S ⊆ copyDependent l) (i : Fin n) : shrinkParent l S i = i ↔ i ∉ S := by
  by_cases hi : i ∈ S
  · have hp := (mem_copyDependent l i).mp (hS hi)
    simp [shrinkParent, hi, hp]
  · simp [shrinkParent, hi]

def shrinkCopyPartition {n : ℕ} (l : CopyPartition n) (S : Finset (Fin n))
    (hS : S ⊆ copyDependent l) : CopyPartition n :=
  ⟨(shrinkParent l S, shrinkOrientation l S), by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · have hp : copyParent l i ∉ S := fun hp => parent_not_mem_copyDependent l i (hS hp)
        simp only [shrinkParent, ite_eq_left hi, ite_eq_right hp]
      · simp only [shrinkParent, ite_eq_right hi]
    · intro i
      by_cases hi : i ∈ S
      · simpa only [shrinkParent, ite_eq_left hi] using copyParent_le l i
      · simp only [shrinkParent, ite_eq_right hi, le_refl]
    · intro i hi
      change shrinkParent l S i = i at hi
      have hn := (shrinkParent_eq_self_iff l S hS i).mp hi
      exact ite_eq_right hn⟩

theorem shrinkCopyPartition_dependent {n : ℕ} (l : CopyPartition n) (S : Finset (Fin n))
    (hS : S ⊆ copyDependent l) : copyDependent (shrinkCopyPartition l S hS) = S := by
  ext i
  rw [mem_copyDependent]
  change (¬shrinkParent l S i = i) ↔ i ∈ S
  rw [shrinkParent_eq_self_iff l S hS i, not_not]

theorem shrinkCopyPartition_defect {n : ℕ} (l : CopyPartition n) (S : Finset (Fin n))
    (hS : S ⊆ copyDependent l) : copyDefect (shrinkCopyPartition l S hS) = S.card := by
  unfold copyDefect
  rw [shrinkCopyPartition_dependent]

theorem copyPartitionPattern_shrink {n : ℕ} (l : CopyPartition n) (S : Finset (Fin n))
    (hS : S ⊆ copyDependent l) (x : Fin n → Bool) (hx : copyPartitionPattern l x) :
    copyPartitionPattern (shrinkCopyPartition l S hS) x := by
  intro i
  change x i = xor (shrinkOrientation l S i) (x (shrinkParent l S i))
  by_cases hi : i ∈ S
  · simpa only [shrinkOrientation, shrinkParent, ite_eq_left hi] using hx i
  · simp only [shrinkOrientation, shrinkParent, ite_eq_right hi, Bool.false_xor]

theorem exists_level_subpartition {n k : ℕ} (l : CopyPartition n) (hk : k ≤ copyDefect l) :
    ∃ q : CopyLevelLabel n k, ∀ x, copyPartitionPattern l x → copyPartitionPattern q.val x := by
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hk
  refine ⟨⟨shrinkCopyPartition l S hS, ?_⟩, fun x hx => copyPartitionPattern_shrink l S hS x hx⟩
  rw [shrinkCopyPartition_defect, hcard]

theorem maximal_defect_lt_of_no_level {m n k : ℕ}
    (W : Fin m → Fin n → Bool)
    (hno : ¬∃ q : CopyLevelLabel m k, columnEvent (copyPartitionPattern q.val) W) :
    copyDefect (canonicalRowPartition W) < k := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_level_subpartition (k := k) (canonicalRowPartition W) (by omega)
  exact hno ⟨q, fun j => hq _ (canonicalRowPartition_event W j)⟩

theorem copyPartition_defect_le_maximal {m n : ℕ} (l : CopyPartition m)
    (W : Fin m → Fin n → Bool) (hW : columnEvent (copyPartitionPattern l) W) :
    copyDefect l ≤ copyDefect (canonicalRowPartition W) := by
  let f : CopyRoot l → CopyRoot (canonicalRowPartition W) :=
    fun i => copyRootIndex (canonicalRowPartition W) i
  have hsurj : Function.Surjective f := by
    intro j
    refine ⟨copyRootIndex l j, ?_⟩
    apply Subtype.ext
    change canonicalCopyParent W (copyParent l j) = j.val
    have hrel : CopyRelated W (copyParent l j) j :=
      ⟨copyOrientation l j, fun t => hW t j⟩
    rw [canonicalCopyParent_eq_of_related W hrel]
    exact copyRoot_parent (canonicalRowPartition W) j
  have hc := Fintype.card_le_of_surjective f hsurj
  rw [card_copyRoot, card_copyRoot] at hc
  have h₁ := copyDefect_le l
  have h₂ := copyDefect_le (canonicalRowPartition W)
  omega

theorem exists_level_iff_maximal_defect {m n k : ℕ} (W : Fin m → Fin n → Bool) :
    (∃ q : CopyLevelLabel m k, columnEvent (copyPartitionPattern q.val) W) ↔
      k ≤ copyDefect (canonicalRowPartition W) := by
  constructor
  · rintro ⟨q, hq⟩
    simpa only [q.property] using copyPartition_defect_le_maximal q.val W hq
  · intro hk
    obtain ⟨q, hq⟩ := exists_level_subpartition (canonicalRowPartition W) hk
    exact ⟨q, fun j => hq _ (canonicalRowPartition_event W j)⟩

end
end NearFair.General
