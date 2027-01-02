module

public import Review.NearFair.Analytic.BalancedPairFiber

@[expose] public section

/-! Kernel-checked pair tables, reduced by the three coefficient classes. -/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

theorem fiber_44_0_1_3 :
    4 * ((univ : Finset (PairFiber ![0, 1, 3] 1 → Bool)).filter (fiberPairPattern ![0, 1, 3] 1)).card ≤ 9 * 2 ^ 1 ∨ ForcesSignedPair (fiberPairPattern ![0, 1, 3] 1) ∨ ForcesTheta (fiberPairPattern ![0, 1, 3] 1) := by
  right
  left
  refine ⟨(Sum.inl ⟨(1 : Fin 3), ⟨0, by decide⟩⟩), (Sum.inr 0), by decide, false, ?_⟩
  decide +kernel

theorem fiber_44_0_2_2 :
    4 * ((univ : Finset (PairFiber ![0, 2, 2] 2 → Bool)).filter (fiberPairPattern ![0, 2, 2] 2)).card ≤ 9 * 2 ^ 2 ∨ ForcesSignedPair (fiberPairPattern ![0, 2, 2] 2) ∨ ForcesTheta (fiberPairPattern ![0, 2, 2] 2) := by
  right
  right
  let e : Fin 6 ↪ PairFiber ![0, 2, 2] 2 :=
    ⟨![(Sum.inl ⟨(2 : Fin 3), ⟨0, by decide⟩⟩), (Sum.inl ⟨(2 : Fin 3), ⟨1, by decide⟩⟩), (Sum.inl ⟨(1 : Fin 3), ⟨0, by decide⟩⟩), (Sum.inl ⟨(1 : Fin 3), ⟨1, by decide⟩⟩), (Sum.inr 0), (Sum.inr 1)], by decide +kernel⟩
  refine ⟨e, ![false, false, true, true, true, true], ?_⟩
  decide +kernel

theorem fiber_44_0_3_1 :
    4 * ((univ : Finset (PairFiber ![0, 3, 1] 3 → Bool)).filter (fiberPairPattern ![0, 3, 1] 3)).card ≤ 9 * 2 ^ 3 ∨ ForcesSignedPair (fiberPairPattern ![0, 3, 1] 3) ∨ ForcesTheta (fiberPairPattern ![0, 3, 1] 3) := by
  left
  decide +kernel

theorem fiber_44_0_4_0 :
    4 * ((univ : Finset (PairFiber ![0, 4, 0] 4 → Bool)).filter (fiberPairPattern ![0, 4, 0] 4)).card ≤ 9 * 2 ^ 4 ∨ ForcesSignedPair (fiberPairPattern ![0, 4, 0] 4) ∨ ForcesTheta (fiberPairPattern ![0, 4, 0] 4) := by
  left
  decide +kernel

theorem fiber_44_1_1_2 :
    4 * ((univ : Finset (PairFiber ![1, 1, 2] 1 → Bool)).filter (fiberPairPattern ![1, 1, 2] 1)).card ≤ 9 * 2 ^ 1 ∨ ForcesSignedPair (fiberPairPattern ![1, 1, 2] 1) ∨ ForcesTheta (fiberPairPattern ![1, 1, 2] 1) := by
  left
  decide +kernel

theorem fiber_44_1_2_1 :
    4 * ((univ : Finset (PairFiber ![1, 2, 1] 2 → Bool)).filter (fiberPairPattern ![1, 2, 1] 2)).card ≤ 9 * 2 ^ 2 ∨ ForcesSignedPair (fiberPairPattern ![1, 2, 1] 2) ∨ ForcesTheta (fiberPairPattern ![1, 2, 1] 2) := by
  left
  decide +kernel

theorem fiber_44_1_3_0 :
    4 * ((univ : Finset (PairFiber ![1, 3, 0] 3 → Bool)).filter (fiberPairPattern ![1, 3, 0] 3)).card ≤ 9 * 2 ^ 3 ∨ ForcesSignedPair (fiberPairPattern ![1, 3, 0] 3) ∨ ForcesTheta (fiberPairPattern ![1, 3, 0] 3) := by
  left
  decide +kernel

theorem fiber_44_2_1_1 :
    4 * ((univ : Finset (PairFiber ![2, 1, 1] 1 → Bool)).filter (fiberPairPattern ![2, 1, 1] 1)).card ≤ 9 * 2 ^ 1 ∨ ForcesSignedPair (fiberPairPattern ![2, 1, 1] 1) ∨ ForcesTheta (fiberPairPattern ![2, 1, 1] 1) := by
  left
  decide +kernel

theorem fiber_44_2_2_0 :
    4 * ((univ : Finset (PairFiber ![2, 2, 0] 2 → Bool)).filter (fiberPairPattern ![2, 2, 0] 2)).card ≤ 9 * 2 ^ 2 ∨ ForcesSignedPair (fiberPairPattern ![2, 2, 0] 2) ∨ ForcesTheta (fiberPairPattern ![2, 2, 0] 2) := by
  right
  right
  let e : Fin 6 ↪ PairFiber ![2, 2, 0] 2 :=
    ⟨![(Sum.inl ⟨(0 : Fin 3), ⟨0, by decide⟩⟩), (Sum.inl ⟨(0 : Fin 3), ⟨1, by decide⟩⟩), (Sum.inl ⟨(1 : Fin 3), ⟨0, by decide⟩⟩), (Sum.inl ⟨(1 : Fin 3), ⟨1, by decide⟩⟩), (Sum.inr 0), (Sum.inr 1)], by decide +kernel⟩
  refine ⟨e, ![false, false, true, true, false, false], ?_⟩
  decide +kernel

theorem fiber_44_3_1_0 :
    4 * ((univ : Finset (PairFiber ![3, 1, 0] 1 → Bool)).filter (fiberPairPattern ![3, 1, 0] 1)).card ≤ 9 * 2 ^ 1 ∨ ForcesSignedPair (fiberPairPattern ![3, 1, 0] 1) ∨ ForcesTheta (fiberPairPattern ![3, 1, 0] 1) := by
  right
  left
  refine ⟨(Sum.inl ⟨(1 : Fin 3), ⟨0, by decide⟩⟩), (Sum.inr 0), by decide, true, ?_⟩
  decide +kernel

theorem fiber_46_0_0_4 :
    ((univ : Finset (PairFiber ![0, 0, 4] 2 → Bool)).filter (fiberPairPattern ![0, 0, 4] 2)).card ≤ 9 * 2 ^ 0 ∨ ForcesSignedPair (fiberPairPattern ![0, 0, 4] 2) := by
  right
  refine ⟨(Sum.inr 0), (Sum.inr 1), by decide, true, ?_⟩
  decide +kernel

theorem fiber_46_0_1_3 :
    ((univ : Finset (PairFiber ![0, 1, 3] 3 → Bool)).filter (fiberPairPattern ![0, 1, 3] 3)).card ≤ 9 * 2 ^ 1 ∨ ForcesSignedPair (fiberPairPattern ![0, 1, 3] 3) := by
  left
  decide +kernel

theorem fiber_46_0_2_2 :
    ((univ : Finset (PairFiber ![0, 2, 2] 4 → Bool)).filter (fiberPairPattern ![0, 2, 2] 4)).card ≤ 9 * 2 ^ 2 ∨ ForcesSignedPair (fiberPairPattern ![0, 2, 2] 4) := by
  left
  decide +kernel

theorem fiber_46_0_3_1 :
    ((univ : Finset (PairFiber ![0, 3, 1] 5 → Bool)).filter (fiberPairPattern ![0, 3, 1] 5)).card ≤ 9 * 2 ^ 3 ∨ ForcesSignedPair (fiberPairPattern ![0, 3, 1] 5) := by
  left
  decide +kernel

theorem fiber_46_0_4_0 :
    ((univ : Finset (PairFiber ![0, 4, 0] 6 → Bool)).filter (fiberPairPattern ![0, 4, 0] 6)).card ≤ 9 * 2 ^ 4 ∨ ForcesSignedPair (fiberPairPattern ![0, 4, 0] 6) := by
  left
  decide +kernel

theorem fiber_46_1_0_3 :
    ((univ : Finset (PairFiber ![1, 0, 3] 2 → Bool)).filter (fiberPairPattern ![1, 0, 3] 2)).card ≤ 9 * 2 ^ 0 ∨ ForcesSignedPair (fiberPairPattern ![1, 0, 3] 2) := by
  left
  decide +kernel

theorem fiber_46_1_1_2 :
    ((univ : Finset (PairFiber ![1, 1, 2] 3 → Bool)).filter (fiberPairPattern ![1, 1, 2] 3)).card ≤ 9 * 2 ^ 1 ∨ ForcesSignedPair (fiberPairPattern ![1, 1, 2] 3) := by
  left
  decide +kernel

theorem fiber_46_1_2_1 :
    ((univ : Finset (PairFiber ![1, 2, 1] 4 → Bool)).filter (fiberPairPattern ![1, 2, 1] 4)).card ≤ 9 * 2 ^ 2 ∨ ForcesSignedPair (fiberPairPattern ![1, 2, 1] 4) := by
  left
  decide +kernel

theorem fiber_46_1_3_0 :
    ((univ : Finset (PairFiber ![1, 3, 0] 5 → Bool)).filter (fiberPairPattern ![1, 3, 0] 5)).card ≤ 9 * 2 ^ 3 ∨ ForcesSignedPair (fiberPairPattern ![1, 3, 0] 5) := by
  left
  decide +kernel

theorem fiber_46_2_0_2 :
    ((univ : Finset (PairFiber ![2, 0, 2] 2 → Bool)).filter (fiberPairPattern ![2, 0, 2] 2)).card ≤ 9 * 2 ^ 0 ∨ ForcesSignedPair (fiberPairPattern ![2, 0, 2] 2) := by
  left
  decide +kernel

theorem fiber_46_2_1_1 :
    ((univ : Finset (PairFiber ![2, 1, 1] 3 → Bool)).filter (fiberPairPattern ![2, 1, 1] 3)).card ≤ 9 * 2 ^ 1 ∨ ForcesSignedPair (fiberPairPattern ![2, 1, 1] 3) := by
  left
  decide +kernel

theorem fiber_46_2_2_0 :
    ((univ : Finset (PairFiber ![2, 2, 0] 4 → Bool)).filter (fiberPairPattern ![2, 2, 0] 4)).card ≤ 9 * 2 ^ 2 ∨ ForcesSignedPair (fiberPairPattern ![2, 2, 0] 4) := by
  left
  decide +kernel

theorem fiber_46_3_0_1 :
    ((univ : Finset (PairFiber ![3, 0, 1] 2 → Bool)).filter (fiberPairPattern ![3, 0, 1] 2)).card ≤ 9 * 2 ^ 0 ∨ ForcesSignedPair (fiberPairPattern ![3, 0, 1] 2) := by
  left
  decide +kernel

theorem fiber_46_3_1_0 :
    ((univ : Finset (PairFiber ![3, 1, 0] 3 → Bool)).filter (fiberPairPattern ![3, 1, 0] 3)).card ≤ 9 * 2 ^ 1 ∨ ForcesSignedPair (fiberPairPattern ![3, 1, 0] 3) := by
  left
  decide +kernel

theorem fiber_46_4_0_0 :
    ((univ : Finset (PairFiber ![4, 0, 0] 2 → Bool)).filter (fiberPairPattern ![4, 0, 0] 2)).card ≤ 9 * 2 ^ 0 ∨ ForcesSignedPair (fiberPairPattern ![4, 0, 0] 2) := by
  right
  refine ⟨(Sum.inr 0), (Sum.inr 1), by decide, true, ?_⟩
  decide +kernel

theorem fiber_66_0_1_5 :
    ((univ : Finset (PairFiber ![0, 1, 5] 1 → Bool)).filter (fiberPairPattern ![0, 1, 5] 1)).card ≤ 2 ^ (3 + 1) ∨ ForcesSignedPair (fiberPairPattern ![0, 1, 5] 1) := by
  right
  refine ⟨(Sum.inl ⟨(1 : Fin 3), ⟨0, by decide⟩⟩), (Sum.inr 0), by decide, false, ?_⟩
  decide +kernel

theorem fiber_66_0_2_4 :
    ((univ : Finset (PairFiber ![0, 2, 4] 2 → Bool)).filter (fiberPairPattern ![0, 2, 4] 2)).card ≤ 2 ^ (3 + 2) ∨ ForcesSignedPair (fiberPairPattern ![0, 2, 4] 2) := by
  left
  decide +kernel

theorem fiber_66_0_3_3 :
    ((univ : Finset (PairFiber ![0, 3, 3] 3 → Bool)).filter (fiberPairPattern ![0, 3, 3] 3)).card ≤ 2 ^ (3 + 3) ∨ ForcesSignedPair (fiberPairPattern ![0, 3, 3] 3) := by
  left
  decide +kernel

theorem fiber_66_0_4_2 :
    ((univ : Finset (PairFiber ![0, 4, 2] 4 → Bool)).filter (fiberPairPattern ![0, 4, 2] 4)).card ≤ 2 ^ (3 + 4) ∨ ForcesSignedPair (fiberPairPattern ![0, 4, 2] 4) := by
  left
  decide +kernel

theorem fiber_66_0_5_1 :
    ((univ : Finset (PairFiber ![0, 5, 1] 5 → Bool)).filter (fiberPairPattern ![0, 5, 1] 5)).card ≤ 2 ^ (3 + 5) ∨ ForcesSignedPair (fiberPairPattern ![0, 5, 1] 5) := by
  left
  decide +kernel

theorem fiber_66_0_6_0 :
    ((univ : Finset (PairFiber ![0, 6, 0] 6 → Bool)).filter (fiberPairPattern ![0, 6, 0] 6)).card ≤ 2 ^ (3 + 6) ∨ ForcesSignedPair (fiberPairPattern ![0, 6, 0] 6) := by
  left
  decide +kernel

theorem fiber_66_1_1_4 :
    ((univ : Finset (PairFiber ![1, 1, 4] 1 → Bool)).filter (fiberPairPattern ![1, 1, 4] 1)).card ≤ 2 ^ (3 + 1) ∨ ForcesSignedPair (fiberPairPattern ![1, 1, 4] 1) := by
  left
  decide +kernel

theorem fiber_66_1_2_3 :
    ((univ : Finset (PairFiber ![1, 2, 3] 2 → Bool)).filter (fiberPairPattern ![1, 2, 3] 2)).card ≤ 2 ^ (3 + 2) ∨ ForcesSignedPair (fiberPairPattern ![1, 2, 3] 2) := by
  left
  decide +kernel

theorem fiber_66_1_3_2 :
    ((univ : Finset (PairFiber ![1, 3, 2] 3 → Bool)).filter (fiberPairPattern ![1, 3, 2] 3)).card ≤ 2 ^ (3 + 3) ∨ ForcesSignedPair (fiberPairPattern ![1, 3, 2] 3) := by
  left
  decide +kernel

theorem fiber_66_1_4_1 :
    ((univ : Finset (PairFiber ![1, 4, 1] 4 → Bool)).filter (fiberPairPattern ![1, 4, 1] 4)).card ≤ 2 ^ (3 + 4) ∨ ForcesSignedPair (fiberPairPattern ![1, 4, 1] 4) := by
  left
  decide +kernel

theorem fiber_66_1_5_0 :
    ((univ : Finset (PairFiber ![1, 5, 0] 5 → Bool)).filter (fiberPairPattern ![1, 5, 0] 5)).card ≤ 2 ^ (3 + 5) ∨ ForcesSignedPair (fiberPairPattern ![1, 5, 0] 5) := by
  left
  decide +kernel

theorem fiber_66_2_1_3 :
    ((univ : Finset (PairFiber ![2, 1, 3] 1 → Bool)).filter (fiberPairPattern ![2, 1, 3] 1)).card ≤ 2 ^ (3 + 1) ∨ ForcesSignedPair (fiberPairPattern ![2, 1, 3] 1) := by
  left
  decide +kernel

theorem fiber_66_2_2_2 :
    ((univ : Finset (PairFiber ![2, 2, 2] 2 → Bool)).filter (fiberPairPattern ![2, 2, 2] 2)).card ≤ 2 ^ (3 + 2) ∨ ForcesSignedPair (fiberPairPattern ![2, 2, 2] 2) := by
  left
  decide +kernel

theorem fiber_66_2_3_1 :
    ((univ : Finset (PairFiber ![2, 3, 1] 3 → Bool)).filter (fiberPairPattern ![2, 3, 1] 3)).card ≤ 2 ^ (3 + 3) ∨ ForcesSignedPair (fiberPairPattern ![2, 3, 1] 3) := by
  left
  decide +kernel

theorem fiber_66_2_4_0 :
    ((univ : Finset (PairFiber ![2, 4, 0] 4 → Bool)).filter (fiberPairPattern ![2, 4, 0] 4)).card ≤ 2 ^ (3 + 4) ∨ ForcesSignedPair (fiberPairPattern ![2, 4, 0] 4) := by
  left
  decide +kernel

theorem fiber_66_3_1_2 :
    ((univ : Finset (PairFiber ![3, 1, 2] 1 → Bool)).filter (fiberPairPattern ![3, 1, 2] 1)).card ≤ 2 ^ (3 + 1) ∨ ForcesSignedPair (fiberPairPattern ![3, 1, 2] 1) := by
  left
  decide +kernel

theorem fiber_66_3_2_1 :
    ((univ : Finset (PairFiber ![3, 2, 1] 2 → Bool)).filter (fiberPairPattern ![3, 2, 1] 2)).card ≤ 2 ^ (3 + 2) ∨ ForcesSignedPair (fiberPairPattern ![3, 2, 1] 2) := by
  left
  decide +kernel

theorem fiber_66_3_3_0 :
    ((univ : Finset (PairFiber ![3, 3, 0] 3 → Bool)).filter (fiberPairPattern ![3, 3, 0] 3)).card ≤ 2 ^ (3 + 3) ∨ ForcesSignedPair (fiberPairPattern ![3, 3, 0] 3) := by
  left
  decide +kernel

theorem fiber_66_4_1_1 :
    ((univ : Finset (PairFiber ![4, 1, 1] 1 → Bool)).filter (fiberPairPattern ![4, 1, 1] 1)).card ≤ 2 ^ (3 + 1) ∨ ForcesSignedPair (fiberPairPattern ![4, 1, 1] 1) := by
  left
  decide +kernel

theorem fiber_66_4_2_0 :
    ((univ : Finset (PairFiber ![4, 2, 0] 2 → Bool)).filter (fiberPairPattern ![4, 2, 0] 2)).card ≤ 2 ^ (3 + 2) ∨ ForcesSignedPair (fiberPairPattern ![4, 2, 0] 2) := by
  left
  decide +kernel

theorem fiber_66_5_1_0 :
    ((univ : Finset (PairFiber ![5, 1, 0] 1 → Bool)).filter (fiberPairPattern ![5, 1, 0] 1)).card ≤ 2 ^ (3 + 1) ∨ ForcesSignedPair (fiberPairPattern ![5, 1, 0] 1) := by
  right
  refine ⟨(Sum.inl ⟨(1 : Fin 3), ⟨0, by decide⟩⟩), (Sum.inr 0), by decide, true, ?_⟩
  decide +kernel

theorem fiber_44_bound (u z v : ℕ) (hsum : u + z + v = 4) (hz : 0 < z) :
    4 * ((univ : Finset (PairFiber ![u, z, v] (z) → Bool)).filter (fiberPairPattern ![u, z, v] (z))).card ≤ 9 * 2 ^ z ∨ ForcesSignedPair (fiberPairPattern ![u, z, v] (z)) ∨ ForcesTheta (fiberPairPattern ![u, z, v] (z)) := by
  have hu : u ≤ 4 := by omega
  have hzle : z ≤ 4 := by omega
  have hv : v = 4 - u - z := by omega
  subst v
  interval_cases u <;> interval_cases z <;> try omega
  · exact fiber_44_0_1_3
  · exact fiber_44_0_2_2
  · exact fiber_44_0_3_1
  · exact fiber_44_0_4_0
  · exact fiber_44_1_1_2
  · exact fiber_44_1_2_1
  · exact fiber_44_1_3_0
  · exact fiber_44_2_1_1
  · exact fiber_44_2_2_0
  · exact fiber_44_3_1_0

theorem fiber_46_bound (u z v : ℕ) (hsum : u + z + v = 4) :
    ((univ : Finset (PairFiber ![u, z, v] (2 + z) → Bool)).filter (fiberPairPattern ![u, z, v] (2 + z))).card ≤ 9 * 2 ^ z ∨ ForcesSignedPair (fiberPairPattern ![u, z, v] (2 + z)) := by
  have hu : u ≤ 4 := by omega
  have hzle : z ≤ 4 := by omega
  have hv : v = 4 - u - z := by omega
  subst v
  interval_cases u <;> interval_cases z <;> try omega
  · exact fiber_46_0_0_4
  · exact fiber_46_0_1_3
  · exact fiber_46_0_2_2
  · exact fiber_46_0_3_1
  · exact fiber_46_0_4_0
  · exact fiber_46_1_0_3
  · exact fiber_46_1_1_2
  · exact fiber_46_1_2_1
  · exact fiber_46_1_3_0
  · exact fiber_46_2_0_2
  · exact fiber_46_2_1_1
  · exact fiber_46_2_2_0
  · exact fiber_46_3_0_1
  · exact fiber_46_3_1_0
  · exact fiber_46_4_0_0

theorem fiber_66_bound (u z v : ℕ) (hsum : u + z + v = 6) (hz : 0 < z) :
    ((univ : Finset (PairFiber ![u, z, v] (z) → Bool)).filter (fiberPairPattern ![u, z, v] (z))).card ≤ 2 ^ (3 + z) ∨ ForcesSignedPair (fiberPairPattern ![u, z, v] (z)) := by
  have hu : u ≤ 6 := by omega
  have hzle : z ≤ 6 := by omega
  have hv : v = 6 - u - z := by omega
  subst v
  interval_cases u <;> interval_cases z <;> try omega
  · exact fiber_66_0_1_5
  · exact fiber_66_0_2_4
  · exact fiber_66_0_3_3
  · exact fiber_66_0_4_2
  · exact fiber_66_0_5_1
  · exact fiber_66_0_6_0
  · exact fiber_66_1_1_4
  · exact fiber_66_1_2_3
  · exact fiber_66_1_3_2
  · exact fiber_66_1_4_1
  · exact fiber_66_1_5_0
  · exact fiber_66_2_1_3
  · exact fiber_66_2_2_2
  · exact fiber_66_2_3_1
  · exact fiber_66_2_4_0
  · exact fiber_66_3_1_2
  · exact fiber_66_3_2_1
  · exact fiber_66_3_3_0
  · exact fiber_66_4_1_1
  · exact fiber_66_4_2_0
  · exact fiber_66_5_1_0

end FiniteMath.NearFair.Analytic
