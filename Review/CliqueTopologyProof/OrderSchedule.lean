module

public import Review.CliqueTopologyProof.OrderPlan
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # A schedule for the blocks of a plan

The blocks are added one by one. Each truncated plan is admissible, and `State` keeps what the next
block needs: about four to five times `2^ℓ` places are left, where `ℓ` belongs to the last block. -/

noncomputable section
namespace CliqueTopology
namespace Plan

open Finset

/-! ## One more block -/

/-- The plan with one more block. -/
def push (p : Plan) (ℓ t : ℕ) : Plan where
  a₀ := p.a₀
  K := p.K+1
  ℓ := Function.update p.ℓ (p.K+1) ℓ
  t := Function.update p.t (p.K+1) t
  g := p.g

variable {p : Plan} {ℓ t m : ℕ}

theorem push_old {k : ℕ} (hk : k ≤ p.K) : (p.push ℓ t).ℓ k = p.ℓ k ∧ (p.push ℓ t).t k = p.t k :=
  ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩

theorem push_new : (p.push ℓ t).ℓ (p.K+1) = ℓ ∧ (p.push ℓ t).t (p.K+1) = t :=
  ⟨Function.update_self .., Function.update_self ..⟩

theorem push_place {k : ℕ} (hk : k ≤ p.K) : (p.push ℓ t).place (k+1) = p.place (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [place_succ, place_succ, ih (by omega), (push_old hk).1, (push_old hk).2]

theorem push_b : (p.push ℓ t).b = p.b + t*2^ℓ := by
  change (p.push ℓ t).place (p.K+2) = _
  rw [place_succ, push_place le_rfl, push_new.1, push_new.2]
  rfl

theorem push_last {k : ℕ} (hk : k ≤ p.K) : (p.push ℓ t).last k = p.last k := by
  rcases k with _ | k
  · rfl
  · rw [last_succ, last_succ, (push_old hk).1, (push_old hk).2, push_place hk]
    rfl

theorem push_last_new : (p.push ℓ t).last (p.K+1) = p.b + t*2^ℓ + 2^ℓ + t*(2*p.g (p.K+1)+2) := by
  rw [last_succ, push_new.1, push_new.2]
  exact congrArg (· + _ + _) push_b

theorem push_shift {k : ℕ} (hk : k < p.K) : (p.push ℓ t).shift (k+1) = p.shift (k+1) := by
  unfold shift
  rw [push_place hk.le, (push_old hk).2]
  rfl

theorem push_shift_new : (p.push ℓ t).shift (p.K+1) = p.b + 1 - t*(2*p.g (p.K+1)+3) := by
  unfold shift
  rw [push_place le_rfl, push_new.2]
  rfl

theorem push_points : (p.push ℓ t).points = p.points + (ℓ+1+2*p.g (p.K+1)+2*t) := by
  unfold points
  change p.a₀ + ∑ k ∈ Icc 1 (p.K+1), _ = _
  rw [sum_Icc_succ_top (by omega), push_new.1, push_new.2, ← add_assoc]
  refine congrArg (p.a₀ + · + _) (sum_congr rfl fun k hk => ?_)
  rw [(push_old (mem_Icc.mp hk).2).1, (push_old (mem_Icc.mp hk).2).2]
  rfl

theorem push_admissible (adm : p.Admissible m) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t)
    (room : ℓ ≤ 2^p.g (p.K+1)) (h1 : p.b + t*2^ℓ + 2^ℓ + t*(2*p.g (p.K+1)+2) ≤ m)
    (h2 : t*(2*p.g (p.K+1)+3) ≤ p.b + 1)
    (h3 : 1 ≤ p.K → p.last (p.K-1) + t*(2*p.g (p.K+1)+3) ≤ p.b + 1)
    (h4 : p.last p.K ≤ p.b + t*2^ℓ) : (p.push ℓ t).Admissible m := by
  refine ⟨adm.1, fun k hk1 hk2 => ?_, fun k hk => ?_, fun _ => ?_⟩
  · have hk2 : k ≤ p.K+1 := hk2
    rcases Nat.lt_or_eq_of_le hk2 with hk | rfl
    · have hk : k ≤ p.K := by omega
      obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      rw [(push_old hk).1, (push_old hk).2, push_last hk, push_place (by omega)]
      exact adm.2.1 (k+1) hk1 hk
    · rw [push_new.1, push_new.2, push_last_new, push_place le_rfl]
      exact ⟨hℓ, ht, room, h1, h2⟩
  · have hk : k+2 ≤ p.K+1 := hk
    rw [push_last (by omega)]
    rcases Nat.lt_or_eq_of_le hk with hk | hk
    · rw [push_shift (k := k+1) (by omega)]
      exact adm.2.2.1 k (by omega)
    · have := h3 (by omega)
      rw [show p.K-1 = k by omega] at this
      rw [show k+2 = p.K+1 from hk, push_shift_new]
      omega
  · change (p.push ℓ t).last (p.K+1-1) ≤ _
    rw [Nat.add_sub_cancel, push_last le_rfl, push_b]
    exact h4

/-! ## The state of the schedule -/

/-- What is known after a block with `q = 2^ℓ`, if places are left for the next one. -/
structure State (g N B m : ℕ) (p : Plan) (ℓ : ℕ) : Prop where
  all : ∀ k, p.g k = g
  adm : p.Admissible m
  pos : 1 ≤ p.K
  ell : p.ℓ p.K = ℓ
  big : 20*(2*g+3) ≤ 2^ℓ
  low : p.b + 4*2^ℓ ≤ m
  high : m < p.b + 5*2^ℓ
  light : 4*(p.t p.K*(2*g+3)) ≤ 2^ℓ
  slack : 8*p.last (p.K-1) + 2^ℓ ≤ 8*p.b
  count : p.K + ℓ ≤ N
  size : ∀ k, 1 ≤ k → k ≤ p.K → p.ℓ k+1+2*g+2*p.t k ≤ B

variable {g N B i : ℕ}

theorem ell_pos (big : 20*(2*g+3) ≤ 2^ℓ) : 1 ≤ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h
  · rw [pow_zero] at big
    omega
  · exact h

/-- One step, from `ℓ+i` to `ℓ`. A short step has `i = 1`, a long one `i = s`. -/
theorem State.step (S : State g N B m p (ℓ+i)) (hi : 1 ≤ i) (hN : N ≤ 2^g)
    (room : (2^i-1)*(20*(2*g+3)) ≤ 2^ℓ) (hB : ℓ+1+2*g+10*(2^i-1) ≤ B) :
    ∃ p' : Plan, State g N B m p' ℓ ∧ p'.points ≤ p.points + (ℓ+1+2*g+10*(2^i-1)) := by
  obtain ⟨w, hw⟩ : ∃ w, 2^i = w+1 := ⟨2^i-1, by have := Nat.two_pow_pos i; omega⟩
  have hw1 : 1 ≤ w := by
    have : 2^1 ≤ 2^i := Nat.pow_le_pow_right two_pos hi
    omega
  rw [hw, Nat.add_sub_cancel] at room hB ⊢
  obtain ⟨all, adm, pos, ell, big, low, high, light, slack, count, size⟩ := S
  have big' : 20*(2*g+3) ≤ 2^ℓ := (Nat.le_mul_of_pos_left _ hw1).trans room
  have hℓ := ell_pos big'
  have hlast : p.last p.K = p.b + 2^(ℓ+i) + p.t p.K*(2*g+2) := by
    obtain ⟨k, hk⟩ : ∃ k, p.K = k+1 := ⟨p.K-1, by omega⟩
    unfold b
    rw [hk] at ell ⊢
    rw [last_succ, ell, all]
  rw [pow_add, hw] at low high light slack hlast
  have hQ : 0 < 2^ℓ := Nat.two_pow_pos ℓ
  generalize hq : 2^ℓ = q at *
  -- the number of places per value of `r`
  obtain ⟨d, hd⟩ : ∃ d, m = p.b + d := ⟨m - p.b, by omega⟩
  have x1 : 4*(w+1) ≤ d/q := (Nat.le_div_iff_mul_le hQ).mpr (by
    have : 4*(w+1)*q = 4*(q*(w+1)) := by ring
    omega)
  have x2 : d/q < 5*(w+1) := (Nat.div_lt_iff_lt_mul hQ).mpr (by
    have : 5*(w+1)*q = 5*(q*(w+1)) := by ring
    omega)
  have x3 := Nat.div_mul_le_self d q
  have x4 := Nat.lt_mul_div_succ d hQ
  obtain ⟨t, ht⟩ : ∃ t, d/q = t+4 := ⟨d/q-4, by omega⟩
  rw [ht] at x1 x2 x3 x4
  have x3 : t*q + 4*q ≤ d := by rw [← add_mul]; exact x3
  have x4 : d < t*q + 5*q := by
    have : q*(t+4+1) = t*q + 5*q := by ring
    omega
  have ht5 : t ≤ 5*w := by omega
  have light' : 4*(t*(2*g+3)) ≤ q := by
    calc 4*(t*(2*g+3)) ≤ 4*(5*w*(2*g+3)) := by gcongr
      _ = w*(20*(2*g+3)) := by ring
      _ ≤ q := room
  have twice : 2*q ≤ q*(w+1) := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have e1 : t*(2*g+3) = t*(2*g+2) + t := by ring
  have e2 : p.t p.K*(2*g+3) = p.t p.K*(2*g+2) + p.t p.K := by ring
  generalize q*(w+1) = Q at *
  have new : (p.push ℓ t).Admissible m := by
    refine push_admissible adm hℓ (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [all]
      exact (show ℓ ≤ N by omega).trans hN
    · rw [all, hq]
      omega
    · rw [all]
      omega
    · intro _
      rw [all]
      omega
    · rw [hq]
      omega
  refine ⟨p.push ℓ t, ⟨all, new, Nat.succ_pos _, push_new.1, hq ▸ big', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [push_b, hq]
    omega
  · rw [push_b, hq]
    omega
  · change 4*((p.push ℓ t).t (p.K+1)*(2*g+3)) ≤ _
    rw [push_new.2, hq]
    exact light'
  · change 8*(p.push ℓ t).last (p.K+1-1) + _ ≤ _
    rw [Nat.add_sub_cancel, push_last le_rfl, push_b, hq]
    omega
  · change p.K+1+ℓ ≤ N
    omega
  · intro k hk1 hk2
    have hk2 : k ≤ p.K+1 := hk2
    rcases Nat.lt_or_eq_of_le hk2 with hk | rfl
    · rw [(push_old (by omega)).1, (push_old (by omega)).2]
      exact size k hk1 (by omega)
    · rw [push_new.1, push_new.2]
      omega
  · rw [push_points, all]
    omega

/-- The long steps. -/
theorem State.long {s e : ℕ} (hs : 0 < s) (hN : N ≤ 2^g) (he : 1+2*g+10*(2^s-1) = e)
    (hB : N+e ≤ B) (j : ℕ) : ∀ p : Plan, State g N B m p (j+s) →
      ∃ p' j', State g N B m p' (j'+s) ∧ 2^j' < (2^s-1)*(20*(2*g+3)) ∧
        2*s*p'.points + j'*(j'+s+2*e) ≤ 2*s*p.points + j*(j+s+2*e) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro p S
    rcases Nat.lt_or_ge (2^j) ((2^s-1)*(20*(2*g+3))) with h | h
    · exact ⟨p, j, S, h, le_rfl⟩
    · have hsj : s < j := by
        refine (Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_lt_of_le ?_ h)
        have : 2^1 ≤ 2^s := Nat.pow_le_pow_right two_pos hs
        have : (2^s-1)*2 ≤ (2^s-1)*(20*(2*g+3)) := Nat.mul_le_mul_left _ (by omega)
        have : (2^s-1)*60 ≤ (2^s-1)*(20*(2*g+3)) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hc := S.count
      obtain ⟨p₁, S₁, h₁⟩ := S.step hs hN h (by omega)
      obtain ⟨i, rfl⟩ : ∃ i, j = i+s := ⟨j-s, by omega⟩
      obtain ⟨p', j', S', h', hp⟩ := ih i (by omega) p₁ S₁
      refine ⟨p', j', S', h', hp.trans ?_⟩
      calc 2*s*p₁.points + i*(i+s+2*e) ≤ 2*s*(p.points + (i+s+e)) + i*(i+s+2*e) := by
            gcongr
            omega
        _ = _ := by ring

/-- The short steps. -/
theorem State.short {r D : ℕ} (hN : N ≤ 2^g) (hr : 20*(2*g+3) ≤ 2^r) (j : ℕ) :
    ∀ p : Plan, State g N B m p (r+j) → r+j+11+2*g ≤ D+1 → D ≤ B →
      ∃ p', State g N B m p' r ∧ p'.points ≤ p.points + j*D := by
  induction j with
  | zero => exact fun p S _ _ => ⟨p, S, by simp⟩
  | succ j ih =>
    intro p S hD hB
    have S : State g N B m p (r+j+1) := S
    obtain ⟨p₁, S₁, h₁⟩ := State.step (i := 1) S le_rfl hN
      (by simpa using hr.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right r j))) (by omega)
    obtain ⟨p', S', h'⟩ := ih p₁ S₁ (by omega) hB
    refine ⟨p', S', ?_⟩
    rw [add_mul, one_mul]
    omega

/-- The first block. -/
theorem first_state (hN : N ≤ 2^g) (hm : m < 2^N) (big : 20*(2*g+3) ≤ 2^ℓ)
    (low : 10*g+14 + 5*2^ℓ ≤ m) (high : m < 10*g+14 + 10*2^ℓ) (hB : N+10+2*g ≤ B) :
    ∃ p : Plan, State g N B m p ℓ ∧ p.points ≤ 10*g+14 + (N+10+2*g) := by
  have hℓ := ell_pos big
  have hℓN : ℓ < N := (Nat.pow_lt_pow_iff_right one_lt_two).mp (by omega)
  have hQ : 0 < 2^ℓ := Nat.two_pow_pos ℓ
  obtain ⟨d, hd⟩ : ∃ d, m = 10*g+14 + d := ⟨m - (10*g+14), by omega⟩
  let p₀ : Plan := ⟨10*g+14, 0, fun _ => 0, fun _ => 0, fun _ => g⟩
  have b₀ : p₀.b = 10*g+14 := rfl
  have adm₀ : p₀.Admissible m :=
    ⟨by change 10*g+14 ≤ m; omega, fun k h1 h2 => absurd (h1.trans h2) (Nat.not_succ_le_zero 0),
      fun k h => absurd h (by change ¬(k+2 ≤ 0); omega), fun h => absurd h (Nat.not_succ_le_zero 0)⟩
  generalize hq : 2^ℓ = q at *
  have x1 : 5 ≤ d/q := (Nat.le_div_iff_mul_le hQ).mpr (by omega)
  have x2 : d/q < 10 := (Nat.div_lt_iff_lt_mul hQ).mpr (by omega)
  have x3 := Nat.div_mul_le_self d q
  have x4 := Nat.lt_mul_div_succ d hQ
  obtain ⟨t, ht⟩ : ∃ t, d/q = t+4 := ⟨d/q-4, by omega⟩
  rw [ht] at x1 x2 x3 x4
  have x3 : t*q + 4*q ≤ d := by rw [← add_mul]; exact x3
  have x4 : d < t*q + 5*q := by
    have : q*(t+4+1) = t*q + 5*q := by ring
    omega
  have light : t*(2*g+3) ≤ 5*(2*g+3) := Nat.mul_le_mul_right _ (by omega)
  have e1 : t*(2*g+3) = t*(2*g+2) + t := by ring
  have one : q ≤ t*q := Nat.le_mul_of_pos_left _ (by omega)
  have new : (p₀.push ℓ t).Admissible m := by
    refine push_admissible adm₀ hℓ (by omega) ?_ ?_ ?_ ?_ ?_
    · exact hℓN.le.trans hN
    · change 10*g+14 + t*2^ℓ + 2^ℓ + t*(2*g+2) ≤ m
      rw [hq]
      omega
    · change t*(2*g+3) ≤ 10*g+14+1
      omega
    · exact fun h => absurd h (Nat.not_succ_le_zero 0)
    · exact Nat.le_add_right _ _
  refine ⟨p₀.push ℓ t, ⟨fun _ => rfl, new, le_rfl, push_new.1, hq ▸ big, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [push_b, hq, b₀]
    omega
  · rw [push_b, hq, b₀]
    omega
  · change 4*((p₀.push ℓ t).t (0+1)*(2*g+3)) ≤ _
    rw [show (p₀.push ℓ t).t (0+1) = t from push_new.2, hq]
    omega
  · change 8*(10*g+14) + _ ≤ _
    rw [push_b, hq, b₀]
    omega
  · change 0+1+ℓ ≤ N
    omega
  · intro k hk1 hk2
    obtain rfl : k = 0+1 := le_antisymm hk2 hk1
    rw [show (p₀.push ℓ t).t (0+1) = t from push_new.2,
      show (p₀.push ℓ t).ℓ (0+1) = ℓ from push_new.1]
    omega
  · rw [push_points]
    change 10*g+14 + 0 + (ℓ+1+2*g+2*t) ≤ _
    omega

theorem theta_lt (g : ℕ) (hg : 0 < g) : 20*(2*g+3) < 2^(g+7) := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g _ ih =>
    rw [show g+1+7 = (g+7)+1 by ring, pow_succ]
    omega

/-- The proposition on the schedule, as in the paper. -/
theorem order_plan {s g N m : ℕ} (hs : 0 < s) (hg : 0 < g) (hN : 0 < N) (hNg : N ≤ 2^g)
    (hm : m < 2^N) :
    let e := 2*g + 10*2^s - 9
    ∃ p : Plan, p.Admissible m ∧ (∀ k, 1 ≤ k → k ≤ p.K → p.g k = g) ∧
      m < p.b + 200*(2*g+3) ∧ p.K < N ∧
      (∀ k, 1 ≤ k → k ≤ p.K → p.ℓ k+1+2*g+2*p.t k ≤ N+e+g+26) ∧
      p.points ≤ 10*g + 14 + N + e + N*(N+s+2*e)/(2*s) + (2*s+1)*(2*s+3*g+18) := by
  intro e
  have hM : s + 1 ≤ 2^s := Nat.lt_two_pow_self
  have he : 1+2*g+10*(2^s-1) = e := by
    change _ = 2*g + 10*2^s - 9
    omega
  clear_value e
  -- a plan without blocks
  have none (a : ℕ) (ha : a ≤ m) (ha' : a ≤ 10*g+14) (left : m < a + 200*(2*g+3)) :
      ∃ p : Plan, p.Admissible m ∧ (∀ k, 1 ≤ k → k ≤ p.K → p.g k = g) ∧
        m < p.b + 200*(2*g+3) ∧ p.K < N ∧
        (∀ k, 1 ≤ k → k ≤ p.K → p.ℓ k+1+2*g+2*p.t k ≤ N+e+g+26) ∧
        p.points ≤ 10*g + 14 + N + e + N*(N+s+2*e)/(2*s) + (2*s+1)*(2*s+3*g+18) := by
    refine ⟨⟨a, 0, fun _ => 0, fun _ => 0, fun _ => g⟩, ⟨ha, ?_, ?_, ?_⟩, ?_, left, hN, ?_, ?_⟩
    · exact fun k h1 h2 => absurd (h1.trans h2) (Nat.not_succ_le_zero 0)
    · exact fun k h => absurd h (by change ¬(k+2 ≤ 0); omega)
    · exact fun h => absurd h (Nat.not_succ_le_zero 0)
    · exact fun _ _ _ => rfl
    · exact fun k h1 h2 => absurd (h1.trans h2) (Nat.not_succ_le_zero 0)
    · change a + 0 ≤ _
      generalize N*(N+s+2*e)/(2*s) = x
      omega
  rcases Nat.lt_or_ge m (10*g+14) with small | small
  · exact none m le_rfl small.le (by omega)
  obtain ⟨d, hd⟩ : ∃ d, m = 10*g+14 + d := ⟨m - (10*g+14), by omega⟩
  have high := Nat.lt_pow_succ_log_self one_lt_two (d/5)
  rw [pow_succ] at high
  rcases Nat.lt_or_ge (2^Nat.log 2 (d/5)) (20*(2*g+3)) with h | big
  · exact none (10*g+14) small le_rfl (by omega)
  have hd5 : d/5 ≠ 0 := by
    intro h
    rw [h] at big
    simp at big
    omega
  have low := Nat.pow_log_le_self 2 hd5
  obtain ⟨p₁, S₁, h₁⟩ := first_state (B := N+e+g+26) (ℓ := Nat.log 2 (d/5)) hNg hm big (by omega)
    (by omega) (by omega)
  -- the long steps
  obtain ⟨p₂, ℓ, S₂, up, h₂⟩ : ∃ p₂ ℓ, State g N (N+e+g+26) m p₂ ℓ ∧
      2^ℓ < 2^(2*s)*(20*(2*g+3)) ∧ p₂.points ≤ p₁.points + N*(N+s+2*e)/(2*s) := by
    have grow : 2^(2*s) = 2^s*2^s := by rw [← pow_add]; congr 1; ring
    rcases Nat.lt_or_ge (Nat.log 2 (d/5)) s with h | h
    · refine ⟨p₁, _, S₁, ?_, Nat.le_add_right _ _⟩
      calc 2^Nat.log 2 (d/5) < 2^s := Nat.pow_lt_pow_right one_lt_two h
        _ ≤ 2^(2*s) := Nat.pow_le_pow_right two_pos (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    · obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (d/5) = j+s := ⟨_, (Nat.sub_add_cancel h).symm⟩
      rw [hj] at S₁
      obtain ⟨p₂, j', S₂, h', hp⟩ := State.long hs hNg he (by omega) j p₁ S₁
      refine ⟨p₂, j'+s, S₂, ?_, ?_⟩
      · rw [pow_add, grow, mul_comm (2^j'), mul_assoc]
        refine Nat.mul_lt_mul_of_pos_left (h'.trans_le ?_) (Nat.two_pow_pos s)
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      · have hc := S₁.count
        have hjN : j*(j+s+2*e) ≤ N*(N+s+2*e) := by gcongr <;> omega
        have h2s : 0 < 2*s := by omega
        rw [← Nat.mul_add_div h2s, Nat.le_div_iff_mul_le h2s, mul_comm _ (2*s)]
        omega
  -- the short steps
  obtain ⟨r, hr1, hr2⟩ : ∃ r, 20*(2*g+3) ≤ 2^r ∧ 2^r < 2*(20*(2*g+3)) := by
    refine ⟨Nat.clog 2 (20*(2*g+3)), Nat.le_pow_clog one_lt_two _, ?_⟩
    have h1 := Nat.pow_pred_clog_lt_self 2 (x := 20*(2*g+3)) (by omega)
    have h2 : 0 < Nat.clog 2 (20*(2*g+3)) := Nat.clog_pos one_lt_two (by omega)
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 (20*(2*g+3)) = c+1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
    rw [hc, Nat.pred_succ] at h1
    rw [hc, pow_succ]
    omega
  have hrℓ : r ≤ ℓ := by
    have h1 := S₂.big
    have : 2^r < 2^(ℓ+1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right one_lt_two).mp this
    omega
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = r+j := ⟨ℓ-r, by omega⟩
  have hj : j < 2*s := by
    refine (Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_mul_lt_mul_left (a := 2^r) ?_ (Nat.zero_le _))
    rw [← pow_add, mul_comm]
    exact up.trans_le (Nat.mul_le_mul_left _ hr1)
  have hℓ : r+j < 2*s+(g+7) := by
    refine (Nat.pow_lt_pow_iff_right one_lt_two).mp (up.trans ?_)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (theta_lt g hg) (Nat.two_pow_pos _)
  obtain ⟨p, S, h⟩ := State.short (D := 2*s+3*g+18) hNg hr1 j p₂ S₂ (by omega) (by omega)
  have h3 : j*(2*s+3*g+18) ≤ (2*s+1)*(2*s+3*g+18) := Nat.mul_le_mul_right _ (by omega)
  have h4 := S.high
  have h5 := S.count
  have h6 := ell_pos hr1
  refine ⟨p, S.adm, fun k _ _ => S.all k, by omega, by omega, S.size, ?_⟩
  generalize N*(N+s+2*e)/(2*s) = x at *
  omega

end Plan
end CliqueTopology
