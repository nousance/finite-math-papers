module

public import Review.ExpansionProof.LinkFiberLaw
public import Review.ExpansionProof.LinkFiberPos

@[expose] public section

/-! # Exact uniformity and when the conditioning event is nonempty -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Expansion Finset
open scoped Classical Matrix

variable {m n d k : ℕ} {F : Finset (Core.Space m)} {G : Finset (Core.Space n)}

def allSingle (m n d k : ℕ) : ℕ :=
  count m n d (uniqueHit k (Partition.family m k) (columns m n k))

theorem allSingle_eq (hd : d+k=m) (n : ℕ) :
    allSingle m n d k =
      ((Partition.family m k).card + (columns m n k).card) * perWitness m n d k :=
  count_single hd (Subset.refl _) (Subset.refl _)

/-- A square of rank one or two always has a second side if it has a first.
For positive rank and deficiency these are the only obstructions. -/
theorem allSingle_pos (hd : d+k=m) (hmn : m ≤ n) (hd₀ : 0 < d) (hk : 0 < k) :
    0 < allSingle m n d k ↔ m < n ∨ 3 ≤ d := by
  have hA : 0 < (Partition.family m k).card + (columns m n k).card :=
    (family_nonempty hd hd₀).trans_le (Nat.le_add_right _ _)
  have hmul (a b : ℕ) (ha : 0 < a) : 0 < a*b ↔ 0 < b := by
    refine ⟨fun h => ?_,Nat.mul_pos ha⟩
    by_contra! hb
    rw [show b = 0 by omega,mul_zero] at h
    omega
  rw [allSingle_eq hd, hmul _ _ hA, perWitness, columns]
  rcases hmn.eq_or_lt with rfl|h
  · rw [ite_eq_left rfl, fullCount_sub_pos_iff hd]
    omega
  · rw [ite_eq_right h.ne,card_empty,zero_mul,Nat.sub_zero]
    exact iff_of_true (fullCount_pos (by omega)) (Or.inl h)

/-- No limiting operation. A positive denominator is an explicit
conclusion, including when the selected set is empty. -/
theorem share (hd : d+k=m) (hmn : m ≤ n) (hd₀ : 0 < d) (hk : 0 < k)
    (h : m < n ∨ 3 ≤ d) (hf : F ⊆ Partition.family m k) (hg : G ⊆ columns m n k) :
    0 < allSingle m n d k ∧
      (count m n d (uniqueHit k F G) : ℝ) / allSingle m n d k =
        ((F.card:ℝ) + G.card) / ((Partition.family m k).card + ((columns m n k).card:ℝ)) := by
  have h₁ := (allSingle_pos hd hmn hd₀ hk).mpr h
  refine ⟨h₁,?_⟩
  rw [allSingle_eq hd] at h₁
  have hn : (perWitness m n d k : ℝ) ≠ 0 := by
    have hx : perWitness m n d k ≠ 0 := by
      intro hx
      rw [hx,mul_zero] at h₁
      omega
    exact_mod_cast hx
  rw [count_single hd hf hg, allSingle_eq hd, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_add, Nat.cast_add, mul_div_mul_right _ _ hn]

end FiniteMath.Boundary.Links.Fiber
end
