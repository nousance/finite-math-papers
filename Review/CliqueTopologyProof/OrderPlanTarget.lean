module

public import Review.CliqueTopologyProof.Side
public import Review.CliqueTopologyProof.OrderPlanCount
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # From a plan to an order with a given number of antichains

The data bits fix the low digits, and correction points on the free side give the rest. A certificate
is a plan whose bound for the number of antichains fits the target. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

namespace Plan

variable {p : Plan} {m κ : ℕ} {c : ℕ → Bool}

theorem sum_Icc_fin (K : ℕ) (f : ℕ → ℕ) : ∑ k ∈ Icc 1 K, f k = ∑ k : Fin K, f (k.val+1) := by
  rw [Fin.sum_univ_eq_sum_range fun k => f (k+1)]
  induction K with
  | zero => simp
  | succ K ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

theorem points_card (p : Plan) (adm : p.Admissible m) : Fintype.card p.Points = p.points := by
  unfold points
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, sum_Icc_fin]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h := adm.2.1 (k+1) (by omega) k.2
  exact (block_numbers h.1 h.2.1).1

/-- The units on the side that does not contain the last one see only the first `b` core points. -/
theorem free_side (adm : p.Admissible m) {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F)
    (x : p.Points) (side : 0 < F.level x ↔ ¬Even p.K) : ∀ v ∈ F.sees x, v.val < p.b := by
  intro v hv
  rw [h.level_eq] at side
  rcases x with j | ⟨k, y⟩
  · have h1 := side.mp ((Nat.cast_nonneg p.K).trans_lt (p.level_single j))
    have h2 := ((h.1 j).2 v).mp hv
    have := Bool.toNat_le (c j)
    have := j.2
    have hK : p.K ≠ 0 := fun e => h1 (e ▸ Even.zero)
    have h3 : p.last 0 ≤ p.last (p.K-1) := by
      rcases Nat.eq_zero_or_pos (p.K-1) with e | e
      · rw [e]
      · obtain ⟨d, hd⟩ := Nat.not_even_iff_odd.mp h1
        obtain ⟨d, rfl⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
        have h4 := last_le_shift adm (i := 0) d (by omega)
        have h5 := shift_le_last adm (k := p.K-2) (by omega)
        rw [show p.K-2+1 = p.K-1 by omega] at h5
        rw [show 0+2*(d+1) = p.K-1 by omega] at h4
        exact h4.trans h5
    have h4 := adm.2.2.2 (by omega)
    have h5 : p.last 0 = p.a₀ := rfl
    omega
  · rw [p.level_side] at side
    obtain ⟨-, group, -, out, block⟩ := h.2 k
    have h1 : v.val < p.last (k+1) := by
      by_contra hlt
      have h2 := (block.2.2.2 v y).mp hv
      rw [(out v).mpr (by omega)] at h2
      exact h2
    have hk := k.2
    have h3 : p.last (k+1) ≤ p.last (p.K-1) := by
      have parity : (k.val+1) % 2 ≠ p.K % 2 := by
        simp only [Nat.even_iff] at side
        omega
      rcases Nat.eq_or_lt_of_le (show k.val+1 ≤ p.K-1 by omega) with e | e
      · rw [e]
      · obtain ⟨d, hd⟩ : ∃ d, p.K-1 = k.val+1 + 2*(d+1) := ⟨(p.K-1-(k.val+1))/2-1, by omega⟩
        have h4 := last_le_shift adm (i := k.val+1) d (by omega)
        have h5 := shift_le_last adm (k := p.K-2) (by omega)
        rw [show p.K-2+1 = p.K-1 by omega] at h5
        rw [← hd] at h4
        exact h4.trans h5
    have h4 := adm.2.2.2 (by omega)
    omega

/-- The condition on the number `n` of points. -/
def Room (p : Plan) (n z : ℕ) : Prop :=
  2*z + p.points + 3 ≤ n + p.b ∧ n + 2 ≤ z + p.points + 2^(z-1-p.b)

/-- The proposition on plans, as in the paper. -/
theorem plan_to_order (p : Plan) {m n z : ℕ} (adm : p.Admissible m) (hz : m + 2 ≤ z)
    (few : ∀ c, ∀ F : Frame (Fin (z-2)) p.Points, p.IsFrame c F → F.meeting ≤ 2^(z-2))
    (room : p.Room n z) {y : ℕ} (hy : Nat.log 2 y = z) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  obtain ⟨κ, rfl⟩ : ∃ κ, z = κ+2 := ⟨z-2, by omega⟩
  rw [Nat.add_sub_cancel] at few
  obtain ⟨F, isF, -, hit⟩ := p.plan_frame adm (show m ≤ κ by omega)
  obtain ⟨c, hc⟩ := hit y
  have hb : p.b ≤ κ := (b_le adm).trans (by omega)
  have hf := few c (F c) (isF c)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have low : 2^(κ+2) ≤ y := hy ▸ Nat.pow_log_le_self 2 hy0
  have high : y < 2^(κ+3) := by
    have := Nat.lt_pow_succ_log_self one_lt_two y
    rwa [hy] at this
  have count : (F c).count = 2^κ + (F c).meeting := by
    rw [Frame.count, Fintype.card_fin]
  have e1 : 2^(κ+1) = 2*2^κ := by rw [pow_succ]; ring
  have e2 : 2^(κ+2) = 4*2^κ := by rw [pow_add]; ring
  have le : (F c).count ≤ y := by omega
  obtain ⟨r1, r2⟩ := room
  rw [show κ+2-1-p.b = κ+1-p.b by omega] at r2
  obtain ⟨F', -, -, hF'⟩ := corrections (F c) (¬Even p.K) hb (ν := n - κ - p.points)
    (Δ := y - (F c).count) (free_side adm (isF c)) ((Nat.modEq_iff_dvd' le).mp hc) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨P, hP⟩ := @anti_mem n (Fin κ ⊕ (p.Points ⊕ Fin (n - κ - p.points))) F'.order _ (by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, p.points_card adm,
      Fintype.card_fin, Fintype.card_fin]
    omega)
  refine ⟨P, hP.trans (F'.count_anti.trans ?_)⟩
  omega

/-- The bound `U` for the number of antichains that meet the further points. -/
def bound (p : Plan) : ℕ :=
  2^(p.a₀+1) + ∑ k ∈ Icc 1 p.K, blockBound (p.shift k) (p.ℓ k) (p.t k) (p.g k)

/-- A certificate for the pair `(n, z)`. -/
def Certifies (p : Plan) (n z : ℕ) : Prop :=
  1 ≤ p.K ∧ (∃ m, p.Admissible m ∧ m + 2 ≤ z) ∧ p.bound ≤ 2^(z-2) ∧ p.Room n z

theorem singles_le (hκ : p.a₀ ≤ κ) {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F) :
    ∑ j, F.part {.inl j} ≤ 2^(p.a₀+1) := by
  have geometric (n : ℕ) : ∑ j ∈ range n, 2^(j+1) ≤ 2^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ 2 (n+1)]; omega
  calc ∑ j, F.part {.inl j} ≤ ∑ j : Fin p.a₀, 2^(j.val+1) := by
        refine sum_le_sum fun j _ => ?_
        rw [h.single_part hκ]
        have := Bool.toNat_le (c j)
        exact Nat.pow_le_pow_right two_pos (by omega)
    _ = ∑ j ∈ range p.a₀, 2^(j+1) := Fin.sum_univ_eq_sum_range (fun j => 2^(j+1)) _
    _ ≤ _ := geometric _

/-- The bound holds for all data. -/
theorem meeting_le (adm : p.Admissible m) (hκ : m ≤ κ) {F : Frame (Fin κ) p.Points}
    (h : p.IsFrame c F) : F.meeting ≤ p.bound := by
  rw [h.meeting_sum, bound, sum_Icc_fin]
  refine Nat.add_le_add (singles_le (adm.1.trans hκ) h) (sum_le_sum fun k _ => ?_)
  have ht := (adm.2.1 (k+1) (by omega) k.2).2.1
  exact (Nat.le_add_right _ _).trans ((h.block_sum k).le.trans (all_le _ ht _))

/-- The proposition on certificates, as in the paper. -/
theorem certified {n z : ℕ} (_ : 1 ≤ n) (_ : 1 ≤ z) (h : ∃ p : Plan, p.Certifies n z) {y : ℕ}
    (hy : Nat.log 2 y = z) : ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  obtain ⟨p, -, ⟨m, adm, hm⟩, hU, room⟩ := h
  exact p.plan_to_order adm hm
    (fun c F hF => (meeting_le adm (by omega) hF).trans hU) room hy

end Plan
end CliqueTopology
