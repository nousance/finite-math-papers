module

public import Review.ExpansionProof.PartitionSupport
public import Review.ExpansionProof.TriplesCodes

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Partition

open Module Finset Function Core Sixth.Triples
open scoped Classical

variable {m k t : ℕ}

/-! # Maximum support at defect t

On 2t active labels every block is a pair. Ordering each pair gives
a bijection from the labels onto t named blocks times a two-point set.
This computes the highest binomial coefficient without division in ℕ.
-/

/-- Generalize the presentation count on a fully active label set to
all defects, retaining the same block permutation and sign factors. -/
theorem presentation_count (hd : k + t = m) :
    (assignments m k).card * 2 ^ m = aCoeff t m * (k.factorial * 2 ^ k) := by
  have hm : Set.MapsTo (allowed (m := m) (k := k)) (↑(presentations m k)) (↑(fullFamily m t)) := by
    intro D hD
    change D ∈ presentations m k at hD
    change allowed D ∈ fullFamily m t
    rw [allowed_normalize hD, fullFamily, mem_filter, mem_family, full_iff]
    refine ⟨⟨_, normalize hD, hd, rfl⟩, fun j => ?_⟩
    rw [size_eq]
    exact mem_presentations.mp hD j
  have hf (V : Space m) (hV : V ∈ fullFamily m t) :
      ((presentations m k).filter (fun D => allowed D = V)).card = k.factorial * 2 ^ k := by
    obtain ⟨hv, ha⟩ := mem_filter.mp hV
    obtain ⟨l, C, hl, rfl⟩ := mem_family.mp hv
    have : l = k := by omega
    subst l
    exact card_fiber C ha
  have he := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl hf, sum_const, smul_eq_mul] at he
  simpa only [aCoeff, presentations, card_product, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using he

namespace Pairs

variable {f : Fin (2*t) → Fin t}

abbrev Fiber (f : Fin (2*t) → Fin t) (j : Fin t) := {i // f i = j}

theorem card_fiber_two (hf : f ∈ assignments (2*t) t) (j : Fin t) :
    Fintype.card (Fiber f j) = 2 := by
  have hl (j : Fin t) (_ : j ∈ univ) : 2 ≤ (univ.filter fun i => f i = j).card :=
    (mem_filter.mp hf).2 j
  have hs : (∑ _ : Fin t, 2) = ∑ j, (univ.filter fun i => f i = j).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp [mul_comm]
  rw [Fintype.card_subtype]
  exact ((sum_eq_sum_iff_of_le hl).mp hs j (mem_univ _)).symm

abbrev Ordering (t : ℕ) := Fin (2*t) ≃ Fin t × Bool

def blocks (e : Ordering t) (i : Fin (2*t)) : Fin t := (e i).1

theorem blocks_mem (e : Ordering t) : blocks e ∈ assignments (2*t) t := by
  refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
  rw [← Nat.lt_iff_add_one_le, one_lt_card_iff]
  exact ⟨e.symm (j, false), e.symm (j, true),
    mem_filter.mpr ⟨mem_univ _, by simp [blocks]⟩,
    mem_filter.mpr ⟨mem_univ _, by simp [blocks]⟩, by simp⟩

/-- A refinement orders the two labels of every named pair. -/
abbrev Refinement (f : Fin (2*t) → Fin t) := (j : Fin t) → Fiber f j ≃ Bool

def assemble (R : Refinement f) : Ordering t :=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv R)

theorem assemble_snd (R : Refinement f) (j : Fin t) (i : Fiber f j) :
    (assemble R i.val).2 = R j i := by
  rcases i with ⟨i, rfl⟩
  rfl

theorem assemble_injective : Injective (assemble (f := f)) := by
  intro R S he
  funext j
  apply Equiv.ext
  intro i
  rw [← assemble_snd, ← assemble_snd, he]

theorem card_refinements (hf : f ∈ assignments (2*t) t) :
    Fintype.card (Refinement f) = 2 ^ t := by
  have hc (j) : Fintype.card (Fiber f j ≃ Bool) = 2 := by
    have he : Fintype.card (Fiber f j) = Fintype.card Bool := by
      rw [card_fiber_two hf, Fintype.card_bool]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq he), card_fiber_two hf]
    rfl
  rw [Fintype.card_pi]
  simp only [hc, prod_const, card_fin]

theorem card_orderings (hf : f ∈ assignments (2*t) t) :
    ((univ : Finset (Ordering t)).filter (fun e => blocks e = f)).card = 2 ^ t := by
  rw [← card_refinements hf, ← card_univ]
  symm
  refine card_bij (fun R _ => assemble R) (fun _ _ => mem_filter.mpr ⟨mem_univ _, rfl⟩)
    (fun _ _ _ _ h => assemble_injective h) ?_
  intro e he
  have hb (i) : (e i).1 = f i := congrFun (mem_filter.mp he).2 i
  have hi (j) : Bijective (fun i : Fiber f j => (e i.val).2) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [card_fiber_two hf, Fintype.card_bool]⟩
    intro i u h
    exact Subtype.ext (e.injective (Prod.ext (by rw [hb, hb, i.property, u.property]) h))
  refine ⟨fun j => Equiv.ofBijective _ (hi j), mem_univ _, ?_⟩
  apply Equiv.ext
  intro i
  exact Prod.ext (hb i).symm rfl

theorem count (t : ℕ) :
    (assignments (2*t) t).card * 2 ^ t = (2*t).factorial := by
  have hm : Set.MapsTo (blocks (t := t)) (↑(univ : Finset (Ordering t))) (↑(assignments (2*t) t)) :=
    fun e _ => blocks_mem e
  have he := card_eq_sum_card_fiberwise hm
  have hc : Fintype.card (Fin (2*t)) = Fintype.card (Fin t × Bool) := by simp [mul_comm]
  rw [sum_congr rfl (fun _ hf => card_orderings hf), sum_const, smul_eq_mul, card_univ,
    Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_fin] at he
  exact he.symm

end Pairs

/-- There are (2t)!/t! distinct signed matchings on 2t labels. -/
theorem aCoeff_top (t : ℕ) : t.factorial * aCoeff t (2*t) = (2*t).factorial := by
  have he := presentation_count (k := t) (t := t) (m := 2*t) (by omega)
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ t)
  rw [mul_comm t.factorial, mul_assoc, ← he, ← Pairs.count t, mul_assoc, ← pow_add, two_mul]

end FiniteMath.Boundary.Expansion.Partition
end
