module

public import Review.ExpansionProof.TableRows
public import Review.ExpansionProof.TableSupport

@[expose] public section

/-! # Counting all accepted signs of a plane in direction-class form

A sign word is determined by the subset in each block where its signs
agree with the prescribed orientation. Grouping by the cardinality of
the first subset gives the binomial convolution in the supplement.
-/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Finset

variable {s : ℕ}

private def level (S : Finset (Fin s)) (i t : ℕ) :=
  S.powerset.filter fun A => 2*A.card + i = S.card + 2*t

private theorem mem_level {A S : Finset (Fin s)} {i t : ℕ} :
    A ∈ level S i t ↔ A ⊆ S ∧ 2*A.card + i = S.card + 2*t := by
  simp [level]

private theorem card_level (S : Finset (Fin s)) (i t : ℕ) :
    (level S i t).card = layer S.card i t := by
  unfold layer
  dsimp only
  split
  · rw [← card_powersetCard]
    congr 1
    ext A
    rw [mem_level, mem_powersetCard]
    exact and_congr_right' (by omega)
  · rw [card_eq_zero]
    ext A
    simp only [mem_level, notMem_empty, iff_false]
    rintro ⟨_, h⟩
    omega

variable (f : Fin s → Fin 3) (b x : Fin s → Bool)

private def positive (j : Fin 3) :=
  (block f j).filter fun i => x i = b i

private theorem positive_subset (j : Fin 3) :
    positive f b x j ⊆ block f j :=
  filter_subset _ _

private theorem total_signs (j : Fin 3) :
    total f b j (Core.signs x) = 2 * ((positive f b x j).card : ℝ) - (block f j).card := by
  have h (i : Fin s) : Core.sign (b i) * Core.signs x i =
      2 * (if x i = b i then 1 else 0) - 1 := by
    change Core.sign (b i) * Core.sign (x i) = _
    cases b i <;> cases x i <;> norm_num [Core.sign, FiniteMath.Review.ExpansionGeometry.sign]
  simp only [total, h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul,
    mul_one, positive]

private theorem total_iff (j : Fin 3) :
    total f b j (Core.signs x) = total f b 0 (Core.signs x) ↔
    2 * (positive f b x j).card + (block f 0).card =
      (block f j).card + 2 * (positive f b x 0).card := by
  rw [total_signs, total_signs, sub_eq_sub_iff_add_eq_add]
  norm_cast
  omega

private def assemble (A : Fin 3 → Finset (Fin s)) : Fin s → Bool := fun i =>
  if i ∈ A (f i) then b i else !(b i)

private theorem assemble_positive : assemble f b (positive f b x) = x := by
  funext i
  simp only [assemble, positive, mem_filter, mem_block, true_and]
  cases x i <;> cases b i <;> rfl

private theorem positive_assemble (A : Fin 3 → Finset (Fin s)) (j : Fin 3)
    (h : A j ⊆ block f j) : positive f b (assemble f b A) j = A j := by
  ext i
  by_cases hi : f i = j
  · by_cases hA : i ∈ A j <;> simp [positive, assemble, hi, hA]
  · have hn : i ∉ A j := fun hm => hi (mem_block.mp (h hm))
    simp [positive, hi, hn]

private def triples (t : ℕ) :=
  powersetCard t (block f 0) ×ˢ
    (level (block f 1) (block f 0).card t ×ˢ level (block f 2) (block f 0).card t)

private theorem mem_fiber_iff (t : ℕ) :
    x ∈ (Core.accepted (plane f b)).filter (fun y => (positive f b y 0).card = t) ↔
    (positive f b x 0, positive f b x 1, positive f b x 2) ∈ triples f t := by
  simp only [mem_filter, Core.mem_accepted, mem_plane, triples, mem_product, mem_powersetCard,
    mem_level, positive_subset, true_and]
  constructor
  · rintro ⟨⟨h0, h1⟩, rfl⟩
    exact ⟨rfl, (total_iff f b x 1).mp (h1.trans h0.symm), (total_iff f b x 2).mp h0.symm⟩
  · rintro ⟨rfl, h1, h2⟩
    have h0 := ((total_iff f b x 2).mpr h2).symm
    exact ⟨⟨h0, ((total_iff f b x 1).mpr h1).trans h0⟩, rfl⟩

private theorem card_fiber (t : ℕ) :
    ((Core.accepted (plane f b)).filter (fun y => (positive f b y 0).card = t)).card =
    (block f 0).card.choose t *
      (layer (block f 1).card (block f 0).card t * layer (block f 2).card (block f 0).card t) := by
  trans (triples f t).card
  swap
  · unfold triples
    rw [card_product, card_product, card_level, card_level, card_powersetCard]
  refine card_bij (fun x _ => (positive f b x 0, positive f b x 1, positive f b x 2))
    (fun x => (mem_fiber_iff f b x t).mp) ?_ ?_
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    have he : positive f b x = positive f b y := by
      funext j
      fin_cases j
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    exact (Function.LeftInverse.injective (assemble_positive f b)) he
  · rintro ⟨A, B, C⟩ h
    have hs := h
    simp only [triples, mem_product, mem_powersetCard, mem_level] at hs
    let Y : Fin 3 → Finset (Fin s) := ![A, B, C]
    have he : positive f b (assemble f b Y) = Y := by
      funext j
      apply positive_assemble
      fin_cases j
      · exact hs.1.1
      · exact hs.2.1.1
      · exact hs.2.2.1
    refine ⟨assemble f b Y, (mem_fiber_iff f b _ t).mpr ?_, ?_⟩
    · rw [he]
      exact h
    · rw [he]
      rfl

theorem card_accepted_plane :
    (Core.accepted (plane f b)).card =
    count (block f 0).card (block f 1).card (block f 2).card := by
  have hm : Set.MapsTo (fun y => (positive f b y 0).card)
      ↑(Core.accepted (plane f b)) ↑(range ((block f 0).card+1)) :=
    fun y _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (positive_subset f b y 0)))
  rw [card_eq_sum_card_fiberwise hm, count]
  exact sum_congr rfl fun t _ => card_fiber f b t

theorem fair_plane :
    Expansion.fair (plane f b) = mass (block f 0).card (block f 1).card (block f 2).card := by
  rw [Expansion.fair, card_accepted_plane, mass, sum_card_block]

end FiniteMath.Boundary.Classes
end
