module

public import Review.ExpansionProof.MarkedAlpha
public import Review.ExpansionProof.GainCount
public import Review.ExpansionProof.CorrectionSum

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked

open Finset Function Core Partition Sixth.Triples
open scoped Classical

/-! # From the actual gain-two family to a sum over assignments

Mark the single block with a middle label, or mark a pair and then one
other block with a nonconstant split. In the two-block term the two
marked roles are distinct, even if both blocks happen to be pairs.
-/

variable {s k d : ℕ}

def maximal (W : Space s) : ℕ := ((Correction.extra W).filter (fun V => gain V = 2)).card

theorem maximal_allowed {D : Presentation s k} (h : D ∈ presentations s k) :
    maximal (allowed D) = directions (sizes D.1) := by
  have he : (normalize h).size = sizes D.1 := by
    funext j
    rw [size_eq]
    rfl
  rw [maximal, allowed_normalize h, Correction.extra_copy, SignedCopy.card_maximal, he]

def markedWeight : Statistic := fun _ l => directions l

/-- The symmetry factor k! counts names of the blocks. The remaining
sign factor is two per deleted copy. -/
theorem count_eq_raw (hs : k + (d+1) = s) :
    2 ^ (d+1) * raw s k markedWeight = count d s * k.factorial := by
  have hm : ∀ D ∈ presentations s k, allowed D ∈ fullFamily s (d+1) := by
    intro D hD
    rw [allowed_normalize hD, fullFamily, mem_filter, mem_family, full_iff]
    refine ⟨⟨_, normalize hD, hs, rfl⟩, fun j => ?_⟩
    rw [size_eq]
    exact mem_presentations.mp hD j
  have htop : ∑ D ∈ presentations s k, maximal (allowed D) =
      count d s * (k.factorial * 2 ^ k) := by
    rw [← sum_fiberwise_of_maps_to hm, count, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    obtain ⟨hw, ha⟩ := mem_filter.mp hW
    obtain ⟨l, C, hl, rfl⟩ := mem_family.mp hw
    have : l = k := by omega
    subst l
    rw [sum_const_nat (m := maximal C.space) (fun D h =>
      congrArg maximal (mem_filter.mp h).2), card_fiber C ha, mul_comm]
    rfl
  have hbot : ∑ D ∈ presentations s k, maximal (allowed D) =
      2 ^ s * raw s k markedWeight := by
    rw [sum_congr rfl (fun D h => maximal_allowed h), presentations, sum_product_right]
    change (∑ _ : Fin s → Bool, raw s k markedWeight) = _
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k)
  rw [mul_assoc (count d s), ← htop, hbot, mul_right_comm, ← pow_add, add_comm (d+1), hs]

theorem coeff_eq_stat (d s : ℕ) : coeff d s = stat (d+1) s markedWeight := by
  by_cases h : d + 1 ≤ s
  · have he : (2 : ℝ)^(d+1) * raw s (s-(d+1)) markedWeight =
        (count d s : ℝ) * (s-(d+1)).factorial :=
      by exact_mod_cast count_eq_raw (Nat.sub_add_cancel h)
    rw [stat, ite_eq_left h, he, coeff]
    field_simp
  · have hl : s < d+1 := by omega
    rw [stat_eq_zero hl]
    simp [coeff, count, fullFamily, family_empty hl]

def middle (l : ℕ) : ℕ := l * (2 ^ (l-2) - 1)

def pair (l : ℕ) : ℕ := if l = 2 then 1 else 0

def split (l : ℕ) : ℕ := 2 ^ l - 2

theorem mark_unit (g : ℕ → ℕ) (k : ℕ) (l : Fin k → ℕ) :
    mark g unitWeight k l = ∑ j, g (l j) := by
  cases k <;> simp [mark, unitWeight]

theorem markedWeight_eq : markedWeight = fun k l =>
    mark middle unitWeight k l + mark pair (mark split unitWeight) k l := by
  funext k l
  rw [markedWeight, directions, mark_unit]
  apply congrArg (fun y => (∑ j, middle (l j)) + y)
  cases k with
  | zero => simp [mark]
  | succ k =>
    rw [mark]
    refine sum_congr rfl (fun j _ => ?_)
    rw [mark_unit, pair]
    by_cases hj : l j = 2
    · rw [ite_eq_left hj, ite_eq_left hj, one_mul]
      apply Nat.add_left_cancel (n := 2 ^ l j - 2)
      rw [add_sum_erase _ (fun i => (2 ^ l i - 2 : ℕ)) (mem_univ j), Fin.sum_univ_succAbove _ j]
      rfl
    · rw [ite_eq_right hj, ite_eq_right hj, zero_mul]

end FiniteMath.Boundary.Expansion.Marked
end
