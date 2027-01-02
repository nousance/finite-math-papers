module
public import Review.NearFair.General.ScaledInduction
public import Review.NearFair.SecondRemainder
public import Review.NearFair.RectangularScales
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

theorem secondPattern_forces_copy {n : ℕ} (l : SecondLabel n) :
    ∃ i j : Fin n, i ≠ j ∧ ∃ s : Bool, ∀ x,
      secondPattern l x → x j = xor s (x i) := by
  cases l with
  | inl l =>
    cases l with
    | inl l =>
      rcases l with ⟨B, a, b⟩
      obtain ⟨j, hj, s, hs⟩ := triplePattern_neighbor a b 0
      exact ⟨selectedRows B j, selectedRows B 0, (selectedRows B).injective.ne hj,
        s, fun x hx => hs (fun i => x (selectedRows B i)) hx⟩
    | inr l =>
      rcases l with ⟨B, t, a, b⟩
      obtain ⟨j, hj, s, hs⟩ := pairPattern_neighbor t a b 0
      exact ⟨selectedRows B j, selectedRows B 0, (selectedRows B).injective.ne hj,
        s, fun x hx => hs (fun i => x (selectedRows B i)) hx⟩
  | inr l =>
    exact ⟨selectedRows l.1 0, selectedRows l.1 1,
      (selectedRows l.1).injective.ne (by decide), l.2.1, fun _ hx => hx.1⟩

theorem pairless_not_secondStructured {n : ℕ} (W : Fin n → Fin n → Bool)
    (hW : PairlessRankDefect 2 W) : ¬secondStructuredEvent n W := by
  rintro ⟨⟨side, l⟩, hl⟩
  obtain ⟨i, j, hij, s, hs⟩ := secondPattern_forces_copy l
  cases side
  · exact hW.2.1 j i hij.symm (copySign s)
      (signMatrix_rows_proportional_of_xor W s i j (fun c => hs (fun t => W t c) (hl c)))
  · exact hW.2.2 j i hij.symm (copySign s)
      (signMatrix_rows_proportional_of_xor (fun c r => W r c) s i j
        (fun c => hs (fun t => W c t) (hl c)))

theorem uniformExp_U_two_second : UniformExp (fun n p => U p 2 n) (89 / 500) := by
  obtain ⟨w, hw, hwc, N, _, hN⟩ := exists_second_remainder_of_rectangular rectangular_second_bound
  refine ⟨w, 1, hw, hwc, by norm_num, N, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (fun W (hW : PairlessRankDefect 2 W) =>
      show (signMatrixRect W).rank + 2 ≤ n ∧ ¬secondStructuredEvent n W from
        ⟨hW.1, pairless_not_secondStructured W hW⟩)
  simpa only [one_mul, U, D] using hm.trans (hN n hn p hp)

/-- A normalized 0.73 rate holds at every corank; the eventual window may
shrink with the fixed corank. This keeps an absolute gap below the 0.75
second-scale mass. -/
theorem strictRate_pairless_second_all {k : ℕ} (hk : 2 ≤ k) :
    StrictRate (fun n p => U p k n) ((73 / 100 : ℝ) * (1 / 2) ^ k) := by
  apply strictRate_pairless_scaled_all (by norm_num : (3 / 5 : ℝ) < 73 / 100)
    (by norm_num : (73 / 100 : ℝ) ≤ 1) (j := 2) (by omega) ?_ k hk
  exact ⟨89 / 500, by norm_num, by norm_num, uniformExp_U_two_second⟩

end
end NearFair.General
