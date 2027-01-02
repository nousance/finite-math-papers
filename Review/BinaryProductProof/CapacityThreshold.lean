module

public import Review.BinaryProductProof.CapacityFlats
public import Review.BinaryProductProof.SpanningAnswer
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # The threshold arrangement -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical Nat

variable {r n b q : ℕ}

theorem half_ne_zero (hn : 1 ≤ n) : (0 : Space n) ∉ half n := by
  intro h
  have := (mem_half.mp h).1 ⟨0, hn⟩
  norm_num [IsSign] at this

/-- The normals, described by the last coordinate. -/
theorem half_last (n : ℕ) :
    (half (n+1) : Set (Space (n+1))) = {v | (∀ x, IsSign (v x)) ∧ v (Fin.last n) = 1} := by
  ext v
  rw [mem_coe, mem_half]
  refine and_congr_right fun _ => ⟨fun h => h _ rfl, fun h i hi => ?_⟩
  rwa [show i = Fin.last n from Fin.ext (by simpa using hi)]

theorem trace_span {S : Finset (Space n)} (C : Fin b → Space n) :
    Arrangement.spanSet (trace S C) = rowSpan C := by
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    have h : C i ∈ rowSpan C := Submodule.subset_span ⟨i, rfl⟩
    rcases pick_eq (S := S) (C i) with a | a <;> rw [a]
    · exact h
    · exact Submodule.neg_mem _ h
  · rintro _ ⟨i, rfl⟩
    have h : pick S (C i) ∈ Arrangement.spanSet (trace S C) :=
      Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ (mem_univ i)))
    rcases pick_eq (S := S) (C i) with a | a <;> rw [a] at h
    · exact h
    · exact (Submodule.neg_mem_iff _).mp h

/-- The sets of `b` threshold normals of rank `r` whose span contains `q` of them. -/
theorem threshold_sets (hr : 1 ≤ r) (hb : 1 ≤ b) (n q : ℕ) :
    (#(Arrangement.sets (half (n+1)) r b q) : ℚ) / 2^n =
      ∑ a ∈ Icc 1 (n+1), (Nat.stirlingSecond (n+1) a : ℚ) * (J (r-1) a b q / b !) := by
  have hn : 1 ≤ n+1 := by omega
  -- lists of normals with signs
  have lists : ((#((signed (half (n+1)) b).filter fun C => finrank ℝ (rowSpan C) = r ∧
      #(available (rowSpan C)) = q) : ℕ) : ℚ) =
      (2^b * b ! : ℕ) * #(Arrangement.sets (half (n+1)) r b q) := by
    have h := sum_signed (b := b) (half_proj hn) fun P =>
      if finrank ℝ (Arrangement.spanSet P) = r ∧ #(Arrangement.inside (half (n+1)) (Arrangement.spanSet P)) = q
        then 1 else 0
    have same : ∀ C : Fin b → Space (n+1), (finrank ℝ (Arrangement.spanSet (trace (half (n+1)) C)) = r ∧
        #(Arrangement.inside (half (n+1)) (Arrangement.spanSet (trace (half (n+1)) C))) = q) ↔
        finrank ℝ (rowSpan C) = r ∧ #(available (rowSpan C)) = q := fun C => by rw [trace_span]; rfl
    simp only [same] at h
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h
    exact h
  -- the same lists as matrices
  have matrices : #((signed (half (n+1)) b).filter fun C => finrank ℝ (rowSpan C) = r ∧
      #(available (rowSpan C)) = q) = {X : Fin (n+1) → Fin b → ℝ | (∀ x y, IsSign (X x y)) ∧
        Dis (turned X) ∧ finrank ℝ (columns X) = r ∧ cap X = 2*q}.ncard := by
    rw [turned_ncard, ← Set.ncard_coe_finset]
    congr 1
    ext C
    rw [mem_coe, mem_filter, mem_signed, and_assoc]
    have c := cap_available hn (turned C)
    refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    · constructor
      · exact fun h x y => (half_or hn).mp (h y) x
      · exact fun h y => (half_or hn).mpr fun x => h x y
    · rw [c]
      change _ ↔ 2 * #(available (rowSpan C)) = 2*q
      omega
  have rows : {X : Fin (n+1) → Fin b → ℝ | (∀ x y, IsSign (X x y)) ∧
        Dis (turned X) ∧ finrank ℝ (columns X) = r ∧ cap X = 2*q}.ncard =
      ∑ i ∈ range (n+1), 2^(n+b) * Nat.stirlingSecond (n+1) (i+1) * J (r-1) (i+1) b q := by
    rw [by_types]
    refine sum_congr rfl fun i _ => ?_
    have k := rowKinds_card (r := r) (m := n+1) (b := b) (a := i+1) (q := q) hr (by omega) hb
    apply mul_right_cancel₀ (show (2^(i+1) : ℕ) ≠ 0 by positivity)
    refine k.trans ?_
    rw [show i+1+b-1 = i+b by omega]
    ring
  rw [matrices, rows] at lists
  rw [← sum_from_one (fun a => (Nat.stirlingSecond (n+1) a : ℚ) * (J (r-1) a b q / b !))]
  have f : (b ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
  have e : ∑ i ∈ range (n+1), (Nat.stirlingSecond (n+1) (i+1) : ℚ) * (J (r-1) (i+1) b q / b !) =
      (∑ i ∈ range (n+1), 2^(n+b) * Nat.stirlingSecond (n+1) (i+1) * J (r-1) (i+1) b q : ℕ) /
        (2^(n+b) * b !) := by
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun i _ => by field_simp
  rw [e, lists]
  push_cast
  rw [pow_add]
  field_simp

end SignProjection.Spanning
