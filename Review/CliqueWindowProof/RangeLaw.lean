module

public import Review.CliqueWindowProof.Large
public import Review.CliqueWindowProof.RangeData1
public import Review.CliqueWindowProof.RangeData2
public import Review.CliqueWindowProof.RangeData3
public import Review.CliqueWindowProof.RangeData4
public import Review.CliqueWindowProof.RangeData5
public import Review.CliqueWindowProof.RangeData6
public import Review.CliqueTopologyProof.RangesSound
public import Mathlib.Tactic.Qify

@[expose] public section

/-! # The ranges with a point budget -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

namespace Budget

theorem cap_cost (w : ℕ) : Windows.cap w ≤ cost w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w 10 with h | h
    · interval_cases w <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, w = k+9 := ⟨w-9, by omega⟩
      rw [Windows.cap_step k (by omega)]
      have := ih k (by omega)
      unfold cost at *
      omega

theorem cost_mono : Monotone cost := by
  intro a b h
  unfold cost
  omega

theorem room_sound {first x b : ℕ} : ∀ {k : ℕ}, room first x b k = true → ∀ z, first ≤ z → z < first+k →
    z + x + cost (z-b) ≤ least z
  | 0, _, z, h1, h2 => by omega
  | k+1, h, z, h1, h2 => by
    simp only [room, Bool.and_eq_true, Nat.ble_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with h2 | rfl
    · exact room_sound h.2 z h1 h2
    · exact h.1

/-- The pairs `(n, z)` that the two tables need. -/
def Need (n z : ℕ) : Prop := least z ≤ n ∨ ∃ p ∈ pairs, p.1 = n ∧ z < p.2

theorem special_sound {first last x b n z : ℕ} (h : pairs.all (special first last x b) = true)
    (r : ∀ z, first ≤ z → z ≤ last → z + x + cost (z-b) ≤ least z) (h1 : first ≤ z) (h2 : z ≤ last)
    (hz : n < 2*z) (need : Need n z) : z + x + cost (z-b) ≤ n := by
  rcases need with need | ⟨p, hp, rfl, h3⟩
  · exact (r z h1 h2).trans need
  · have h := List.all_eq_true.mp h p hp
    simp only [special, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    have := cost_mono (show z-b ≤ min last (p.2-1) - b by omega)
    omega

/-- One row. -/
theorem good_sound {n z : ℕ} {p : ℕ × ℕ × List (ℕ × ℕ × ℕ)} (h : good p = true) (h1 : p.1 ≤ z)
    (h2 : z ≤ p.2.1) (hz : n < 2*z) (need : Need n z) {y : ℕ} (hy : Nat.log 2 y = z) (hn : n < y) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  obtain ⟨first, last, l⟩ := p
  rcases l with _ | ⟨a, l⟩
  · simp only [good, Bool.and_eq_true] at h
    have := special_sound h.2 (fun z h1 h2 => room_sound h.1 z h1 (by omega)) h1 h2 hz need
    rw [Nat.sub_zero] at this
    have := cap_cost z
    refine budget_small hn ?_
    rw [hy]
    omega
  · simp only [good] at h
    split at h
    · cases h
    · rename_i b top U X hl
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := h
      have := special_sound c5 (fun z h1 h2 => room_sound c4 z h1 (by omega)) h1 h2 hz need
      obtain ⟨q, -, q2, rfl, rfl, rfl⟩ := Plan.numbers_sound hl
      have hb := Plan.b_le q2
      have h1 : first ≤ z := h1
      refine Plan.budget q2 (c1.trans h1)
        (c2.trans (Nat.pow_le_pow_right two_pos (by omega))) ⟨?_, ?_⟩ hy
      · have := cap_cost (z-2-q.b)
        rw [show z-(q.b+2) = z-2-q.b by omega] at *
        omega
      · have := power_step (first-1-q.b) (z-first)
        rw [show first-1-q.b+(z-first) = z-1-q.b by omega] at this
        omega

theorem all_rows {z : ℕ} (h1 : 6 ≤ z) (h2 : z < 130417) : ∃ p, good p = true ∧ p.1 ≤ z ∧ z ≤ p.2.1 := by
  have use {a e : ℕ} {rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))} (c : Ranges.cover a rows = some e)
      (g : rows.all good = true) (h1 : a ≤ z) (h2 : z < e) : ∃ p, good p = true ∧ p.1 ≤ z ∧ z ≤ p.2.1 := by
    obtain ⟨p, hp, h⟩ := cover_sound c z h1 h2
    exact ⟨p, List.all_eq_true.mp g p hp, h⟩
  rcases lt_or_ge z 10649 with h | h
  · exact use cover1 good1 h1 h
  rcases lt_or_ge z 24875 with h' | h'
  · exact use cover2 good2 h h'
  rcases lt_or_ge z 50602 with h | h
  · exact use cover3 good3 h' h
  rcases lt_or_ge z 57256 with h' | h'
  · exact use cover4 good4 h h'
  rcases lt_or_ge z 75715 with h | h
  · exact use cover5 good5 h' h
  · exact use cover6 good6 h h2

/-! ## The two tables -/

/-- The columns of the first table. -/
def columns : List (ℕ × ℚ) := [(10, 2/3), (216, 7/10), (357, 3/4), (468, 4/5), (1253, 9/10),
  (3210, 19/20), (9791, 49/50), (22153, 99/100), (50809, 199/200)]

theorem least_eq (z : ℕ) : least z =
    if 99*50808 < 100*z then max 50809 ((200*z+198)/199) else
    if 49*22152 < 50*z then max 22153 ((100*z+98)/99) else
    if 19*9790 < 20*z then max 9791 ((50*z+48)/49) else
    if 9*3209 < 10*z then max 3210 ((20*z+18)/19) else
    if 4*1252 < 5*z then max 1253 ((10*z+8)/9) else
    if 3*467 < 4*z then max 468 ((5*z+3)/4) else
    if 7*356 < 10*z then max 357 ((4*z+2)/3) else
    if 2*215 < 3*z then max 216 ((10*z+6)/7) else max 10 ((3*z+1)/2) := by
  unfold least
  simp only [Bool.cond_eq_ite, Nat.blt_eq]

theorem least1 {n z : ℕ} (hn : 10 ≤ n) (h : 3*z ≤ 2*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem least2 {n z : ℕ} (hn : 216 ≤ n) (h : 10*z ≤ 7*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem least3 {n z : ℕ} (hn : 357 ≤ n) (h : 4*z ≤ 3*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem least4 {n z : ℕ} (hn : 468 ≤ n) (h : 5*z ≤ 4*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem least5 {n z : ℕ} (hn : 1253 ≤ n) (h : 10*z ≤ 9*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem least6 {n z : ℕ} (hn : 3210 ≤ n) (h : 20*z ≤ 19*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem least7 {n z : ℕ} (hn : 9791 ≤ n) (h : 50*z ≤ 49*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem least8 {n z : ℕ} (hn : 22153 ≤ n) (h : 100*z ≤ 99*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem least9 {n z : ℕ} (hn : 50809 ≤ n) (h : 200*z ≤ 199*n) : least z ≤ n := by
  rw [least_eq]
  split_ifs <;> omega

theorem column_cases {n z : ℕ} {c : ℕ × ℚ} (hc : c ∈ columns) (hn : c.1 ≤ n) (h : (z:ℚ) ≤ c.2*n) :
    least z ≤ n ∧ 200*z ≤ 199*n ∧ 10 ≤ n := by
  simp only [columns, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h hn
  · have h : 3*z ≤ 2*n := by exact_mod_cast (by linarith : (3*z : ℚ) ≤ 2*n)
    exact ⟨least1 hn h, by omega, by omega⟩
  · have h : 10*z ≤ 7*n := by exact_mod_cast (by linarith : (10*z : ℚ) ≤ 7*n)
    exact ⟨least2 hn h, by omega, by omega⟩
  · have h : 4*z ≤ 3*n := by exact_mod_cast (by linarith : (4*z : ℚ) ≤ 3*n)
    exact ⟨least3 hn h, by omega, by omega⟩
  · have h : 5*z ≤ 4*n := by exact_mod_cast (by linarith : (5*z : ℚ) ≤ 4*n)
    exact ⟨least4 hn h, by omega, by omega⟩
  · have h : 10*z ≤ 9*n := by exact_mod_cast (by linarith : (10*z : ℚ) ≤ 9*n)
    exact ⟨least5 hn h, by omega, by omega⟩
  · have h : 20*z ≤ 19*n := by exact_mod_cast (by linarith : (20*z : ℚ) ≤ 19*n)
    exact ⟨least6 hn h, by omega, by omega⟩
  · have h : 50*z ≤ 49*n := by exact_mod_cast (by linarith : (50*z : ℚ) ≤ 49*n)
    exact ⟨least7 hn h, by omega, by omega⟩
  · have h : 100*z ≤ 99*n := by exact_mod_cast (by linarith : (100*z : ℚ) ≤ 99*n)
    exact ⟨least8 hn h, by omega, by omega⟩
  · have h : 200*z ≤ 199*n := by exact_mod_cast (by linarith : (200*z : ℚ) ≤ 199*n)
    exact ⟨least9 hn h, by omega, by omega⟩

/-- The first table, for orders. -/
theorem rates {c : ℕ × ℚ} (hc : c ∈ columns) {n y : ℕ} (hn : c.1 ≤ n) (hy : n < y)
    (h : (Nat.log 2 y : ℚ) ≤ c.2*n) : ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  obtain ⟨h1, h2, h3⟩ := column_cases hc hn h
  rcases Nat.lt_or_ge n (2*Nat.log 2 y) with hz | hz
  · rcases Nat.lt_or_ge (2^17) n with large | small
    · exact large_orders large hz h2
    · obtain ⟨p, p1, p2, p3⟩ := all_rows (z := Nat.log 2 y) (by omega) (by omega)
      exact good_sound p1 p2 p3 hz (.inl h1) rfl hy
  · exact (small_orders (by omega)).2 n hz hy

/-- The second table, for orders. -/
theorem table : ∀ p ∈ pairs, ∀ y, p.1 < y → y < 2^p.2 →
    ∃ P : PartialOrder (Fin p.1), antichainCount P = y := by
  intro p hp y hy h
  have h1 : Nat.log 2 y < p.2 := Nat.log_lt_of_lt_pow (by omega) h
  have h2 : 512 ≤ p.1 ∧ p.2 ≤ 65292 :=
    (by decide : ∀ p ∈ pairs, 512 ≤ p.1 ∧ p.2 ≤ 65292) p hp
  rcases Nat.lt_or_ge p.1 (2*Nat.log 2 y) with hz | hz
  · obtain ⟨q, q1, q2, q3⟩ := all_rows (z := Nat.log 2 y) (by omega) (by omega)
    exact good_sound q1 q2 q3 hz (.inr ⟨p, hp, rfl, h1⟩) rfl hy
  · exact (small_orders (by omega)).2 p.1 hz hy

/-- An order with `y` antichains gives a T₀ topology with `y` open sets. -/
theorem topology_of {n y : ℕ} (h : ∃ P : PartialOrder (Fin n), antichainCount P = y) :
    ∃ t : TopologicalSpace (Fin n), @T0Space (Fin n) t ∧ openCount t = y := by
  have : y ∈ T₀ n := by
    rw [T₀_eq]
    exact h
  exact this

end Budget
end CliqueTopology
