module

public import Review.CliqueTopologyProof.OrderPlanTarget
public import Review.CliqueTopologyProof.OrderSchedule
public import Review.CliqueTopologyProof.SmallOrders

@[expose] public section

/-! # An interval of numbers of antichains -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

/-- The constant `e` of the theorem on the interval. -/
def orderOverhead (s g : ℕ) : ℕ := 2*g + 10*2^s - 9

/-- The constant `Q` of the theorem on the interval. The quotient is rounded down. -/
def orderReserve (s g N : ℕ) : ℕ :=
  N*(N+s+2*orderOverhead s g)/(2*s) + 2*(N+orderOverhead s g) + (2*s+1)*(2*s+3*g+18) + 412*g + 647

namespace Plan

variable {p : Plan} {m κ : ℕ} {c : ℕ → Bool}

/-- The points of a block see only the first `m` core points. -/
theorem block_sees (adm : p.Admissible m) {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F)
    (k : Fin p.K) (y) : ∀ v ∈ F.sees (.inr ⟨k, y⟩), v.val < m := by
  intro v hv
  obtain ⟨-, group, -, out, block⟩ := h.2 k
  by_contra hlt
  have h1 := (adm.2.1 (k+1) (by omega) k.2).2.2.2.1
  have h2 := (block.2.2.2 v y).mp hv
  rw [(out v).mpr (by omega)] at h2
  exact h2

/-- A simple bound for the number of antichains that meet the further points. -/
theorem meeting_small (adm : p.Admissible m) (hκ : m ≤ κ) {B g : ℕ} (hB : 1 ≤ B)
    (size : ∀ k, 1 ≤ k → k ≤ p.K → p.ℓ k+1+2*p.g k+2*p.t k ≤ B) (hK : p.K + 1 ≤ 2^g)
    {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F) : F.meeting ≤ 2^(g+(B+m)) := by
  rw [h.meeting_sum]
  have block (k : Fin p.K) : F.part (univ.map (p.unit k)) ≤ 2^(B+m) := by
    refine (F.part_le _ m ?_).trans (Nat.pow_le_pow_right two_pos ?_)
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.mp hx
      exact block_sees adm h k y
    · rw [card_map, card_univ]
      have hk := adm.2.1 (k+1) (by omega) k.2
      rw [(block_numbers hk.1 hk.2.1).1]
      exact Nat.add_le_add_right (size (k+1) (by omega) k.2) m
  calc _ ≤ 2^(p.a₀+1) + ∑ _k : Fin p.K, 2^(B+m) :=
        Nat.add_le_add (singles_le (adm.1.trans hκ) h) (sum_le_sum fun k _ => block k)
    _ ≤ 2^(B+m) + ∑ _k : Fin p.K, 2^(B+m) := by
        have := adm.1
        exact Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (by omega)) _
    _ = (p.K+1) * 2^(B+m) := by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ 2^g * 2^(B+m) := by gcongr
    _ = _ := (pow_add ..).symm

end Plan

/-- The theorem on the interval, as in the paper. -/
theorem order_interval {s g N n : ℕ} (hs : 0 < s) (hg : 0 < g) (hN : 0 < N) (hNg : N ≤ 2^g)
    (hn : n ≤ 2^N) {y : ℕ} (hy : n < y) (room : Nat.log 2 y + orderReserve s g N ≤ n) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  unfold orderReserve at room
  have below : Nat.log 2 y < 2^N := by
    generalize N*(N+s+2*orderOverhead s g)/(2*s) = A at room
    omega
  have plan := Plan.order_plan (s := s) (g := g) (N := N) (m := Nat.log 2 y - 2 -
    (N + orderOverhead s g + 2*g + 29)) hs hg hN hNg (by omega)
  change ∃ p : Plan, _ at plan
  have fold : 2*g + 10*2^s - 9 = orderOverhead s g := rfl
  rw [fold] at plan
  generalize orderOverhead s g = e at *
  generalize N*(N+s+2*e)/(2*s) = A at *
  generalize (2*s+1)*(2*s+3*g+18) = B at *
  rcases Nat.lt_or_ge (Nat.log 2 y) (N+e+2*g+29+2) with small | large
  · exact (small_orders (by omega)).2 n (by omega) hy
  generalize hz : Nat.log 2 y = z at *
  obtain ⟨m, rfl⟩ : ∃ m, z = m + (N+e+2*g+29) + 2 := ⟨z - (N+e+2*g+29+2), by omega⟩
  rw [show m + (N+e+2*g+29) + 2 - 2 - (N+e+2*g+29) = m by omega] at plan
  obtain ⟨p, adm, all, left, hK, size, points⟩ := plan
  have hb := Plan.b_le adm
  refine p.plan_to_order adm (by omega) (fun c F hF => ?_) ⟨by omega, ?_⟩ hz
  · refine (Plan.meeting_small adm (by omega) (B := N+e+g+26) (g := g) (by omega) ?_ (by omega)
      hF).trans (Nat.pow_le_pow_right two_pos (by omega))
    intro k h1 h2
    rw [all k h1 h2]
    exact size k h1 h2
  · have h1 : 2^(N+1) ≤ 2^(m + (N+e+2*g+29) + 2 - 1 - p.b) :=
      Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ] at h1
    omega

end CliqueTopology
