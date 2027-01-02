module

public import Review.ExpansionProof.LinkFiberReview
public import Review.ExpansionProof.LinkFiberLow
public import Review.ExpansionProof.LinkFiberFour

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Fibers

open Filter Finset Topology
open scoped Classical Matrix

/-- Size of the list of distinct labelled spaces on one side. -/
theorem family_size (m d k : ℕ) (hd : d+k=m) :
    (family m k).card = 2^k * Nat.stirlingSecond m d := by
  rw [family_eq,Expansion.Partition.card_family,Expansion.Partition.A,
    ite_eq_left (show k ≤ m by omega),show m-k=d by omega]

#print axioms family_size

/-- Prescribing a row system leaves a full-row-rank array on its representatives.
There is no restriction on the number of columns. -/
theorem row_count (m n d k : ℕ) (hd : d+k=m) (F : Finset (Space m)) (hf : F ⊆ family m k) :
    count m n d (hits F) = F.card * fullCount d n := by
  rw [family_eq] at hf
  exact Links.Fiber.row_count hd hf

#print axioms row_count

/-- Prescribe both sides at their respective deficiencies, even off the diagonal.
Only the square core must have full rank. -/
theorem intersection (m n d k l : ℕ) (hd : d+k=m) (he : d+l=n)
    (F : Finset (Space m)) (G : Finset (Space n))
    (hf : F ⊆ family m k) (hg : G ⊆ family n l) :
    count m n d (fun A => hits F A ∧ hits G Aᵀ) = F.card * G.card * fullCount d d := by
  rw [family_eq] at hf hg
  exact Links.Fiber.both_count hd he hf hg

#print axioms intersection

/-- A fit on one side at exact rank fixes the whole allowed space on that side.
Thus the event excludes all additional fits on the counted list. -/
theorem unique_event (m n d k : ℕ) (hd : d+k=m)
    (F : Finset (Space m)) (G : Finset (Space n))
    (hf : F ⊆ family m k) (hg : G ⊆ columns m n k)
    (A : Board m n) (hr : A.rank = d) :
    uniqueHit k F G A ↔
    ((∃! V, V ∈ family m k ∧ fits V A) ∧ hits F A ∧ ¬ hits (columns m n k) Aᵀ) ∨
    ((∃! W, W ∈ columns m n k ∧ fits W Aᵀ) ∧ hits G Aᵀ ∧ ¬ hits (family m k) A) := by
  rw [family_eq] at hf
  rw [columns_eq] at hg
  rw [uniqueHit_eq,family_eq,columns_eq]
  exact Links.Fiber.unique_iff hd hf hg hr

#print axioms unique_event

/-- The exact union and the count with no other explanation in the full list. -/
theorem finite_counts (m n d k : ℕ) (hd : d+k=m)
    (F : Finset (Space m)) (G : Finset (Space n))
    (hf : F ⊆ family m k) (hg : G ⊆ columns m n k) :
    count m n d (fun A => hits F A ∨ hits G Aᵀ) + F.card * G.card * fullCount d d =
      (F.card + G.card) * fullCount d n ∧
    count m n d (uniqueHit k F G) = (F.card + G.card) *
      (fullCount d n - (columns m n k).card * fullCount d d) := by
  rw [family_eq] at hf
  rw [columns_eq] at hg
  rw [uniqueHit_eq,columns_eq]
  exact ⟨Links.Fiber.count_union hd hf hg, Links.Fiber.count_single hd hf hg⟩

#print axioms finite_counts

/-- At positive rank and deficiency a square admits a unique fit exactly
from rank three on. The one-sided list on proper rectangles always admits one. -/
theorem nonempty_iff (m n d k : ℕ) (hd : d+k=m) (hmn : m ≤ n) (hd₀ : 0 < d) (hk : 0 < k) :
    0 < allSingle m n d k ↔ m < n ∨ 3 ≤ d := by
  rw [allSingle_eq]
  exact Links.Fiber.allSingle_pos hd hmn hd₀ hk

#print axioms nonempty_iff

/-- For a uniformly sampled sign array, conditional on exact rank and a unique
leading witness, that witness is exactly uniform. Both signs and side are recorded. -/
theorem uniform_finite (m n d k : ℕ) (hd : d+k=m)
    (F : Finset (Space m)) (G : Finset (Space n))
    (hf : F ⊆ family m k) (hg : G ⊆ columns m n k)
    (hmn : m ≤ n) (hd₀ : 0 < d) (hk : 0 < k) (h : m < n ∨ 3 ≤ d) :
    0 < allSingle m n d k ∧
    (count m n d (uniqueHit k F G) : ℝ) / allSingle m n d k =
      ((F.card : ℝ) + G.card) / ((family m k).card + ((columns m n k).card : ℝ)) := by
  rw [family_eq] at hf
  rw [columns_eq] at hg
  rw [allSingle_eq,uniqueHit_eq,family_eq,columns_eq]
  exact Links.Fiber.share hd hmn hd₀ hk h hf hg

#print axioms uniform_finite

/-- Up to rank three every sign array has an explanation on at least
one side. Use the actual deficiency of each side on rectangles. -/
theorem low_ranks (m n d k l : ℕ) (hd : d+k=m) (he : d+l=n) (h3 : d ≤ 3) :
    (∀ x : Fin m → Fin n → Bool, (board x).rank = d →
      hits (family m k) (board x) ∨ hits (family n l) (board x)ᵀ) ∧
    count m n d (fun _ => True) +
      (family m k).card * (family n l).card * fullCount d d =
      (family m k).card * fullCount d n + (family n l).card * fullCount d m := by
  rw [family_eq,family_eq]
  exact ⟨Links.Fiber.low_cover hd he h3,Links.Fiber.low_count hd he h3⟩

#print axioms low_ranks

/-- A five-by-five example shows that the rank-three threshold is sharp. -/
theorem failure_at_four :
    ∃ x : Fin 5 → Fin 5 → Bool, (board x).rank = 4 ∧
      ¬ hits (family 5 1) (board x) ∧ ¬ hits (family 5 1) (board x)ᵀ := by
  rw [family_eq]
  exact Links.Fiber.four_miss

#print axioms failure_at_four

end FiniteMath.Boundary.Verification.Fibers
end
