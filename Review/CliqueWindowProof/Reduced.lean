module

public import Review.CliqueWindowProof.Short
public import Review.CliqueTopologyProof.OrderPlanTarget

@[expose] public section

/-! # The point budget

A window after the last place of a plan, and up to seven points that see the whole core, replace the
correction points. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

/-- Points that see the whole core. -/
theorem tops {κ : ℕ} : ∀ u, Fits κ κ 0 u u
  | 0 => Fits.zero
  | u+1 => by
    have h := (Fits.single (κ := κ) (j := κ) (w := 0) le_rfl).append (w' := 0) (tops u)
    rw [pow_zero, one_mul, add_comm 1] at h
    exact h

/-- The powers of two of a binary expansion. -/
theorem ones_list {D : ℕ} : ∀ {b v : ℕ}, v < 2^D →
    ∃ l : List ℕ, l.length = ones v ∧ (∀ i ∈ l, b ≤ i ∧ i < b+D) ∧ (l.map (2^·)).sum = 2^b*v := by
  induction D with
  | zero =>
    intro b v h
    obtain rfl : v = 0 := by simpa using h
    exact ⟨[], by rw [ones_zero]; rfl, by simp, by simp⟩
  | succ D ih =>
    intro b v h
    rw [pow_succ] at h
    obtain ⟨l, h1, h2, h3⟩ := ih (b := b+1) (v := v/2) (by omega)
    rw [pow_succ] at h3
    rcases Nat.mod_two_eq_zero_or_one v with e | e
    · refine ⟨l, by rw [ones_step, e, h1, zero_add], fun i hi => ?_, ?_⟩
      · have := h2 i hi
        omega
      · rw [h3, mul_assoc]
        congr 1
        omega
    · refine ⟨b :: l, by rw [ones_step, e, List.length_cons, h1, add_comm], fun i hi => ?_, ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := h2 i hi
          omega
      · rw [List.map_cons, List.sum_cons, h3]
        calc 2^b + 2^b*2*(v/2) = 2^b*(2*(v/2)+1) := by ring
          _ = _ := by congr 1; omega

/-- A window up to the end of the core and `u` points that see the whole core. -/
theorem fill {κ b D v u ν : ℕ} (hκ : b + D = κ) (hv : v < 2^D)
    (h1 : u + min (Windows.cap D) (ones v) ≤ ν) (h2 : ν ≤ v + 2^D*u) :
    Fits κ b D (v+2^D*u) ν := by
  rcases Nat.lt_or_ge (u + ones v) ν with many | few
  · obtain ⟨l, l1, l2, l3⟩ := ones_list (b := b) hv
    obtain ⟨l', k1, k2, k3⟩ := longer_list (b := b) (κ := κ) (ν := ν) (D := 2^b*(v+2^D*u))
      (by rw [mul_comm]; exact Nat.mul_le_mul_left _ h2) (l ++ List.replicate u κ)
      (by rw [List.length_append, List.length_replicate, l1]; omega)
      (by
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · have := l2 i hi
          omega
        · rw [List.eq_of_mem_replicate hi]
          omega)
      (by
        rw [List.map_append, List.sum_append, l3, List.map_replicate, List.sum_replicate, ← hκ,
          pow_add, smul_eq_mul]
        ring)
    have perm := List.mergeSort_perm l' (· ≤ ·)
    have h := Fits.powers (κ := κ) (j := b) (l := l'.mergeSort (· ≤ ·))
      (by
        have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
          (by intro a b c; simp; omega) (by intro a b; simp; omega) l'
        simpa using this)
      (fun i hi => k2 i (perm.mem_iff.mp hi)) (by omega) (v+2^D*u)
      (by rw [(perm.map _).sum_eq, k3])
    rw [perm.length_eq, k1, show κ - b = D by omega] at h
    exact h
  · obtain ⟨a, rfl⟩ : ∃ a, ν = a+u := ⟨ν-u, by omega⟩
    have h := (Windows.window (κ := κ) (j := b) (w := D) (v := v) (ν := a) hκ.le hv (by omega)
      (by omega)).append (w' := 0) (v' := u) (ν' := u) (by rw [hκ]; exact tops u)
    exact h

/-- An order from a frame. -/
theorem order_of {κ : ℕ} {X : Type} [Fintype X] (F : Frame (Fin κ) X) {n y : ℕ}
    (hn : κ + Fintype.card X = n) (hy : F.count = y) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  obtain ⟨P, hP⟩ := @anti_mem n (Fin κ ⊕ X) F.order _ (by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    exact hn)
  exact ⟨P, hP.trans (F.count_anti.trans hy)⟩

/-- The first case of the point budget, without a plan. -/
theorem budget_small {n y : ℕ} (hy : n < y)
    (room : Nat.log 2 y + min (Windows.cap (Nat.log 2 y)) (ones y - 1) ≤ n) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  have hy0 : y ≠ 0 := by omega
  generalize hz : Nat.log 2 y = z at room
  have low : 2^z ≤ y := hz ▸ Nat.pow_log_le_self 2 hy0
  have high : y < 2^(z+1) := by
    have := Nat.lt_pow_succ_log_self one_lt_two y
    rwa [hz] at this
  rw [pow_succ] at high
  rcases Nat.lt_or_ge n (z + ones y - 1) with few | many
  · obtain ⟨v, rfl⟩ : ∃ v, y = v + 2^z*1 := ⟨y - 2^z, by omega⟩
    have hv : v < 2^z := by omega
    have ho := ones_add z v 1 hv
    have o1 : ones 1 = 1 := by decide +kernel
    rw [o1] at ho
    rw [ho, Nat.add_sub_cancel] at room
    obtain ⟨G, -, -, -, hG⟩ := Windows.window (κ := z) (j := 0) (w := z) (v := v) (ν := n-z)
      (by omega) hv (by omega) (by omega)
    refine order_of G (by rw [Fintype.card_fin]; omega) ?_
    rw [Frame.count, hG, Fintype.card_fin, pow_zero]
    omega
  · refine (small_orders (by omega)).1 n ?_ hy
    rw [hz]
    change z + ones y ≤ n+1
    omega

namespace Plan

/-- The condition of the point budget on the number `n` of points. -/
def Tight (p : Plan) (n z : ℕ) : Prop :=
  z + p.points + 5 + Windows.cap (z-2-p.b) ≤ n ∧ n + 2 ≤ z + p.points + 2^(z-1-p.b)

/-- The second case of the point budget. -/
theorem budget_plan (p : Plan) {m n z : ℕ} (adm : p.Admissible m) (hz : m + 2 ≤ z)
    (few : ∀ c, ∀ F : Frame (Fin (z-2)) p.Points, p.IsFrame c F → F.meeting ≤ 2^(z-2))
    (room : p.Tight n z) {y : ℕ} (hy : Nat.log 2 y = z) :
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
  have e2 : 2^(κ+2) = 4*2^κ := by rw [pow_add]; ring
  have e3 : 2^(κ+3) = 8*2^κ := by rw [pow_add]; ring
  have le : (F c).count ≤ y := by omega
  obtain ⟨Δ, hΔ⟩ : 2^p.b ∣ y - (F c).count := (Nat.modEq_iff_dvd' le).mp hc
  obtain ⟨D, rfl⟩ : ∃ D, κ = p.b + D := ⟨κ - p.b, by omega⟩
  obtain ⟨r1, r2⟩ := room
  rw [show p.b+D+2-1-p.b = D+1 by omega] at r2
  rw [show p.b+D+2-2-p.b = D by omega] at r1
  have hB := Nat.two_pow_pos p.b
  have eκ : 2^(p.b+D) = 2^p.b*2^D := pow_add ..
  have b1 : 2*2^D ≤ Δ := by
    refine Nat.le_of_mul_le_mul_left ?_ hB
    calc 2^p.b*(2*2^D) = 2*2^(p.b+D) := by rw [eκ]; ring
      _ ≤ 2^p.b*Δ := by omega
  have b2 : Δ < 8*2^D := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2^p.b) ?_
    calc 2^p.b*Δ < 8*2^(p.b+D) := by omega
      _ = _ := by rw [eκ]; ring
  have hD := Nat.two_pow_pos D
  have u1 : Δ/2^D ≤ 7 := by
    have := (Nat.div_lt_iff_lt_mul hD).mpr b2
    omega
  have e : Δ%2^D + 2^D*(Δ/2^D) = Δ := Nat.mod_add_div _ _
  obtain ⟨G, g1, g2, -, g4⟩ := fill (κ := p.b+D) (b := p.b) (D := D) (v := Δ%2^D) (u := Δ/2^D)
    (ν := n - (p.b+D) - p.points) rfl (Nat.mod_lt _ hD) (by omega) (by
      rw [e]
      rw [pow_succ] at r2
      omega)
  rw [e] at g4
  obtain ⟨F', -, -, hF'⟩ := (F c).merge (¬Even p.K) G g1 fun x hx y v hv =>
    g2 y v (free_side adm (isF c) x hx v hv)
  refine order_of F' ?_ ?_
  · rw [Fintype.card_sum, p.points_card adm, Fintype.card_fin]
    omega
  · rw [Frame.count, hF', g4, Fintype.card_fin]
    omega

/-- The second case of the point budget, with the bound `U`. -/
theorem budget {p : Plan} {m n z : ℕ} (adm : p.Admissible m) (hm : m + 2 ≤ z)
    (hU : p.bound ≤ 2^(z-2)) (room : p.Tight n z) {y : ℕ} (hy : Nat.log 2 y = z) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y :=
  p.budget_plan adm hm (fun _ _ hF => (meeting_le adm (by omega) hF).trans hU) room hy

end Plan
end CliqueTopology
