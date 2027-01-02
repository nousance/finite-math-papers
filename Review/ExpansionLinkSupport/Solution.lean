module

public import Review.ExpansionLinkProof.Mass
public import Review.ExpansionLinkProof.Blocks
public import Review.ExpansionProof.LinkPairFull

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSupport

open Finset Module
open scoped Classical
open FiniteMath.Boundary

/-- A space is maximal exactly when it comes from a signed partition with `m-k` blocks,
and the partition is then unique. -/
theorem maximal_iff_partition (m k : ℕ) (V : Space m) :
    Maximal k V ↔ ∃! S : SignedPartition m, S.blocks + k = m ∧ S.space = V :=
  partition_iff V

#print axioms maximal_iff_partition

/-- The space of a signed partition is spanned by its sign vectors. Two labels lie in one block
exactly when their coordinates are equal or opposite on the space. -/
theorem partition_space (m : ℕ) (S : SignedPartition m) :
    Submodule.span ℝ (signs '' (accepted S.space : Set (Fin m → Bool))) = S.space ∧
      ∀ i j, Same S.space i j ↔ S.least i = S.least j :=
  ⟨span_space S, same_iff S⟩

#print axioms partition_space

/-- There are `2^k S(m,m-k)` maximal spaces. -/
theorem number_of_spaces (m k : ℕ) (hk : k ≤ m) :
    {V : Space m | Maximal k V}.ncard = 2^k * Nat.stirlingSecond m (m-k) :=
  ncard_maximal hk

#print axioms number_of_spaces

/-- In independent fair sign columns every maximal space of codimension `k` has the same chance
`2^(-k n)` of containing all `n` columns. -/
theorem equal_chance (m n k : ℕ) (V : Space m) (hV : Maximal k V) :
    ((univ.filter fun x : Fin n → Fin m → Bool => ∀ j, signs (x j) ∈ V).card : ℝ) / 2^(m*n) =
      (1/2)^(k*n) :=
  chance n hV

#print axioms equal_chance

private theorem letter_eq (i : Fin 3) : ![(0:ℝ),1,-1] i = (letter i : ℝ) := by
  fin_cases i <;> norm_num [letter]

private theorem lazy_eq {m : ℕ} (p : ℝ) (V : Space m) :
    lazy p V = Expansion.actual (1-2*p) p p V := by
  refine sum_congr rfl fun y _ => ?_
  have he : (fun i => ![(0:ℝ),1,-1] (y i)) = Expansion.wordVec y :=
    funext fun i => letter_eq (y i)
  exact ite_congr (congrArg (· ∈ V) he) (fun _ => rfl) (fun _ => rfl)

/-- The lazy bound at a maximal space. Equality means `2k` active labels, equivalently that the
nonsingleton blocks are `k` disjoint pairs. An active label is one that shares its block.
At `p = 0` equality always holds. -/
theorem lazy_equality (m k : ℕ) (V : Space m) (hV : Maximal k V) :
    (∀ p : ℝ, 0 < p → p ≤ 1/32 →
      ((1-2*p)^2 + 2*p^2)^k ≤ lazy p V ∧
      (lazy p V = ((1-2*p)^2 + 2*p^2)^k ↔ (active V).card = 2*k)) ∧
    ((active V).card = 2*k ↔ Pairs k V) ∧
    (∀ i, i ∈ active V ↔ ∃ j ≠ i, Same V i j) ∧
    lazy 0 V = ((1-2*0)^2 + 2*0^2)^k := by
  have hF := maximal_iff_family.mp hV
  refine ⟨fun p hp hle => ?_, ⟨pairs_of_active hV, active_of_pairs hV⟩, ?_, ?_⟩
  · rw [lazy_eq, show (1-2*p)^2 + 2*p^2 = 1-4*p+6*p^2 by ring]
    exact ⟨Links.lazy_lower hF hp.le hle, Links.lazy_equality_iff hF hp hle⟩
  · obtain ⟨t, C, -, rfl⟩ := Expansion.Partition.mem_family.mp hF
    exact active_iff_same C
  · rw [lazy_eq]
    simpa using Links.lazy_zero_mass V

#print axioms lazy_equality

/-- A triple and two disjoint pairs have the same fair mass, and the lazy mass tells them apart. -/
theorem strict_example (m : ℕ) (e : Fin 3 ↪ Fin m) (f : Fin 4 ↪ Fin m) (s t u v : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    fair (tripleSpace e s t) = 1/4 ∧ fair (pairsSpace f u v) = 1/4 ∧
      ∀ p : ℝ, lazy p (tripleSpace e s t) = (1-2*p)^3 + 2*p^3 ∧
        lazy p (pairsSpace f u v) = ((1-2*p)^2 + 2*p^2)^2 ∧
        lazy p (tripleSpace e s t) - lazy p (pairsSpace f u v) = 2*p*(1-2*p)*(1-3*p)^2 := by
  refine ⟨fair_triple e hs ht, fair_pairs f hu hv, fun p =>
    ⟨lazy_triple p e hs ht, lazy_pairs p f hu hv, ?_⟩⟩
  rw [lazy_triple p e hs ht, lazy_pairs p f hu hv]
  ring

#print axioms strict_example

end FiniteMath.Verification.ExpansionLinkSupport
end
