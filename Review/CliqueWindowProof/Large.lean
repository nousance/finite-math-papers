module

public import Review.CliqueWindowProof.Reduced
public import Review.CliqueTopologyProof.OrderInterval

@[expose] public section

/-! # Large orders

For more than `2^17` points the blocks are chosen by one rule: the number of addresses is halved at each
step. -/

noncomputable section
namespace CliqueTopology
namespace Plan

open Finset

/-- What is known after a block with `2^ℓ` addresses. -/
structure Halved (g N m : ℕ) (p : Plan) (ℓ : ℕ) : Prop where
  all : ∀ k, p.g k = g
  adm : p.Admissible m
  pos : 1 ≤ p.K
  ell : p.ℓ p.K = ℓ
  tee : p.t p.K ≤ 5
  low : p.b + 4*2^ℓ ≤ m
  high : m < p.b + 5*2^ℓ
  slack : p.last (p.K-1) + 5*(2*g+3) ≤ p.b + 1
  count : p.K + ℓ ≤ N
  size : ∀ k, 1 ≤ k → k ≤ p.K → p.ℓ k+1+2*g+2*p.t k ≤ N+11+2*g

theorem room_pow {g : ℕ} (hg : 5 ≤ g) : 10*g+14 ≤ 2^(g+1) := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g _ ih => rw [pow_succ]; omega

variable {p : Plan} {g N m ℓ : ℕ}

/-- One step, from `ℓ + 1` to `ℓ`. -/
theorem Halved.step (S : Halved g N m p (ℓ+1)) (hg : 5 ≤ g) (hN : N ≤ 2^g) (hℓ : g+1 ≤ ℓ) :
    ∃ p', Halved g N m p' ℓ ∧ p'.points ≤ p.points + (ℓ+11+2*g) := by
  obtain ⟨all, adm, pos, ell, tee, low, high, slack, count, size⟩ := S
  have big : 10*g+14 ≤ 2^ℓ := (room_pow hg).trans (Nat.pow_le_pow_right two_pos hℓ)
  have hlast : p.last p.K = p.b + 2^(ℓ+1) + p.t p.K*(2*g+2) := by
    obtain ⟨k, hk⟩ : ∃ k, p.K = k+1 := ⟨p.K-1, by omega⟩
    unfold b
    rw [hk] at ell ⊢
    rw [last_succ, ell, all]
  have tee' : p.t p.K*(2*g+2) ≤ 5*(2*g+2) := Nat.mul_le_mul_right _ tee
  rw [pow_succ] at low high hlast
  have hQ : 0 < 2^ℓ := Nat.two_pow_pos ℓ
  generalize hq : 2^ℓ = q at *
  obtain ⟨d, hd⟩ : ∃ d, m = p.b + d := ⟨m - p.b, by omega⟩
  have x1 : 8 ≤ d/q := (Nat.le_div_iff_mul_le hQ).mpr (by omega)
  have x2 : d/q < 10 := (Nat.div_lt_iff_lt_mul hQ).mpr (by omega)
  have x3 := Nat.div_mul_le_self d q
  have x4 := Nat.lt_mul_div_succ d hQ
  obtain ⟨t, ht⟩ : ∃ t, d/q = t+4 := ⟨d/q-4, by omega⟩
  rw [ht] at x1 x2 x3 x4
  have ht : t = 4 ∨ t = 5 := by omega
  have ht5 : t*(2*g+3) ≤ 5*(2*g+3) := Nat.mul_le_mul_right _ (by omega)
  have ht6 : t*(2*g+2) ≤ 5*(2*g+2) := Nat.mul_le_mul_right _ (by omega)
  have bounds : 4*q ≤ t*q ∧ t*q + 4*q ≤ d ∧ d < t*q + 5*q := by
    rcases ht with rfl | rfl <;> omega
  have new : (p.push ℓ t).Admissible m := by
    refine push_admissible adm (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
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
  refine ⟨p.push ℓ t, ⟨all, new, Nat.succ_pos _, push_new.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (p.push ℓ t).t (p.K+1) ≤ 5
    rw [push_new.2]
    omega
  · rw [push_b, hq]
    omega
  · rw [push_b, hq]
    omega
  · change (p.push ℓ t).last (p.K+1-1) + _ ≤ _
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

/-- All steps down to `g + 1`. -/
theorem Halved.run (hg : 5 ≤ g) (hN : N ≤ 2^g) (j : ℕ) : ∀ p : Plan, Halved g N m p (g+1+j) →
    ∃ p', Halved g N m p' (g+1) ∧
      2*p'.points + (g*(g+1) + 2*g*(11+2*g)) ≤ 2*p.points + ((g+j)*(g+j+1) + 2*(g+j)*(11+2*g)) := by
  induction j with
  | zero => exact fun p S => ⟨p, S, le_rfl⟩
  | succ j ih =>
    intro p S
    obtain ⟨p₁, S₁, h₁⟩ := Halved.step (ℓ := g+1+j) S hg hN (by omega)
    obtain ⟨p', S', h'⟩ := ih p₁ S₁
    refine ⟨p', S', h'.trans ?_⟩
    calc 2*p₁.points + ((g+j)*(g+j+1) + 2*(g+j)*(11+2*g))
        ≤ 2*(p.points + (g+1+j+11+2*g)) + ((g+j)*(g+j+1) + 2*(g+j)*(11+2*g)) := by gcongr
      _ = _ := by ring

/-- The first block. -/
theorem first_halved (hg : 5 ≤ g) (hN : N ≤ 2^g) (hℓ : g+1 ≤ ℓ) (hℓN : ℓ + 1 ≤ N)
    (low : 10*g+14 + 5*2^ℓ ≤ m) (high : m < 10*g+14 + 10*2^ℓ) :
    ∃ p : Plan, Halved g N m p ℓ ∧ p.points ≤ 10*g+14 + (ℓ+11+2*g) := by
  have big : 10*g+14 ≤ 2^ℓ := (room_pow hg).trans (Nat.pow_le_pow_right two_pos hℓ)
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
  have ht5 : t*(2*g+3) ≤ 5*(2*g+3) := Nat.mul_le_mul_right _ (by omega)
  have ht6 : t*(2*g+2) ≤ 5*(2*g+2) := Nat.mul_le_mul_right _ (by omega)
  have one : q ≤ t*q := Nat.le_mul_of_pos_left _ (by omega)
  have new : (p₀.push ℓ t).Admissible m := by
    refine push_admissible adm₀ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · exact (show ℓ ≤ N by omega).trans hN
    · change 10*g+14 + t*2^ℓ + 2^ℓ + t*(2*g+2) ≤ m
      rw [hq]
      omega
    · change t*(2*g+3) ≤ 10*g+14+1
      omega
    · exact fun h => absurd h (Nat.not_succ_le_zero 0)
    · exact Nat.le_add_right _ _
  refine ⟨p₀.push ℓ t, ⟨fun _ => rfl, new, le_rfl, push_new.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (p₀.push ℓ t).t (0+1) ≤ 5
    rw [show (p₀.push ℓ t).t (0+1) = t from push_new.2]
    omega
  · rw [push_b, hq, b₀]
    omega
  · rw [push_b, hq, b₀]
    omega
  · change 10*g+14 + _ ≤ _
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

/-- The plan of the rule. -/
theorem halving (hg : 5 ≤ g) (hN : N ≤ 2^g) (hN3 : 3 ≤ N) (hm : m < 2^N)
    (low : 10*g+14 + 10*2^g ≤ m) :
    ∃ p : Plan, Halved g N m p (g+1) ∧
      2*p.points + (g*(g+1) + 2*g*(11+2*g)) ≤ 2*(10*g+14) + ((N-3)*(N-2) + 2*(N-3)*(11+2*g)) := by
  obtain ⟨d, hd⟩ : ∃ d, m = 10*g+14 + d := ⟨m - (10*g+14), by omega⟩
  have hd5 : 2^(g+1) ≤ d/5 := by
    rw [pow_succ]
    omega
  have h0 : d/5 ≠ 0 := by
    have := Nat.two_pow_pos (g+1)
    omega
  have l1 := Nat.pow_log_le_self 2 h0
  have l2 := Nat.lt_pow_succ_log_self one_lt_two (d/5)
  have l3 : g+1 ≤ Nat.log 2 (d/5) := Nat.le_log_of_pow_le one_lt_two hd5
  generalize Nat.log 2 (d/5) = ℓ at *
  rw [pow_succ] at l2
  have l4 : ℓ + 3 ≤ N := by
    have : 2^(ℓ+2) < 2^N := by
      rw [pow_add]
      omega
    have := (Nat.pow_lt_pow_iff_right one_lt_two).mp this
    omega
  obtain ⟨p₁, S₁, h₁⟩ := first_halved (m := m) hg hN l3 (by omega) (by omega) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = g+1+j := ⟨ℓ-(g+1), by omega⟩
  obtain ⟨p, S, h⟩ := Halved.run hg hN j p₁ S₁
  refine ⟨p, S, h.trans ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = g+1+j+M+3 := ⟨N-(g+1+j)-3, by omega⟩
  rw [show g+1+j+M+3-3 = g+1+j+M by omega, show g+1+j+M+3-2 = g+1+j+M+1 by omega]
  calc 2*p₁.points + ((g+j)*(g+j+1) + 2*(g+j)*(11+2*g))
      ≤ 2*(10*g+14 + (g+1+j+11+2*g)) + ((g+j)*(g+j+1) + 2*(g+j)*(11+2*g)) := by gcongr
    _ = 2*(10*g+14) + ((g+1+j)*(g+1+j+1) + 2*(g+1+j)*(11+2*g)) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
        (Nat.mul_le_mul (by omega) le_rfl)) _

end Plan

theorem cap_le (w : ℕ) : Windows.cap w ≤ w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w 10 with h | h
    · interval_cases w <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, w = k+9 := ⟨w-9, by omega⟩
      rw [Windows.cap_step k (by omega)]
      have := ih k (by omega)
      omega

theorem quick_one {N : ℕ} (hN : 18 ≤ N) : 35*N + 58 ≤ 2^(N-2) := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ N hN ih =>
    rw [show N+1-2 = (N-2)+1 by omega, pow_succ]
    omega

theorem quick_two {N : ℕ} (hN : 19 ≤ N) : 200*(7*N^2 + 234*N + 354) ≤ 6*2^(N-1) := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ N hN ih =>
    rw [show N+1-1 = (N-1)+1 by omega, pow_succ 2 (N-1),
      show (N+1)^2 = N^2 + 2*N + 1 by ring]
    generalize N^2 = x at *
    generalize 2^(N-1) = w at *
    linarith

theorem clog_third {N : ℕ} (hN : 18 ≤ N) : 3*Nat.clog 2 N ≤ N := by
  have key : ∀ M, 6 ≤ M → 3*M+3 ≤ 2^M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => decide
    | succ M _ ih => rw [pow_succ]; omega
  have h : N ≤ 2^(N/3) := by
    rcases Nat.lt_or_ge N 33 with h | h
    · have : N ≤ 2^(18/3) := by
        change N ≤ 64
        omega
      exact this.trans (Nat.pow_le_pow_right two_pos (by omega))
    · have := key (N/3) (by omega)
      omega
  have := Nat.clog_le_of_le_pow h
  omega

/-- More than `2^17` points. -/
theorem large_orders {n y : ℕ} (hn : 2^17 < n) (h2 : n < 2*Nat.log 2 y)
    (h : 200*Nat.log 2 y ≤ 199*n) : ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  generalize hz : Nat.log 2 y = z at *
  have n1 : n ≤ 2^Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have n2 : 2^(Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 (by omega)
  have n3 : 18 ≤ Nat.clog 2 n := by
    by_contra! hlt
    have := n1.trans (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp hlt))
    omega
  generalize Nat.clog 2 n = N at *
  have g1 : N ≤ 2^Nat.clog 2 N := Nat.le_pow_clog one_lt_two N
  have g2 : 2^(Nat.clog 2 N - 1) < N := Nat.pow_pred_clog_lt_self 2 (by omega)
  have g3 := clog_third n3
  have g4 : 5 ≤ Nat.clog 2 N := by
    by_contra! hlt
    have := g1.trans (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp hlt))
    omega
  have eight : N = 18 → Nat.clog 2 N = 5 := by
    rintro rfl
    refine le_antisymm (Nat.clog_le_of_le_pow (by decide)) g4
  generalize Nat.clog 2 N = g at *
  have g5 : 2^g < 2*N := by
    obtain ⟨g, rfl⟩ : ∃ k, g = k+1 := ⟨g-1, by omega⟩
    rw [Nat.add_sub_cancel] at g2
    rw [pow_succ]
    omega
  have q1 := quick_one n3
  have e1 : 2^(N-1) = 2*2^(N-2) := by
    rw [show N-1 = (N-2)+1 by omega, pow_succ]
    ring
  obtain ⟨m, rfl⟩ : ∃ m, z = m + (N+4*g+40) + 2 := ⟨z - (N+4*g+42), by omega⟩
  obtain ⟨p, S, hp⟩ := Plan.halving (m := m) g4 g1 (by omega) (by omega) (by omega)
  have hb := Plan.b_le S.adm
  have hh := S.high
  have hc := S.count
  rw [pow_succ] at hh
  refine p.budget_plan S.adm (by omega) (fun c F hF => ?_) ⟨?_, ?_⟩ hz
  · refine (Plan.meeting_small S.adm (by omega) (B := N+11+2*g) (g := g) (by omega) ?_ (by omega)
      hF).trans (Nat.pow_le_pow_right two_pos (by omega))
    intro k h1 h2
    rw [S.all k]
    exact S.size k h1 h2
  · rcases Nat.lt_or_eq_of_le n3 with n3 | n3
    · have := cap_le (m + (N+4*g+40) + 2 - 2 - p.b)
      have q2 := quick_two n3
      obtain ⟨M, rfl⟩ : ∃ M, N = M+3 := ⟨N-3, by omega⟩
      rw [show M+3-3 = M by omega, show M+3-2 = M+1 by omega] at hp
      have main : 6*(p.points + 5 + (M+3+4*g+40 + 10*2^g)) ≤ 7*(M+3)^2 + 234*(M+3) + 354 := by
        nlinarith [Nat.mul_le_mul_left M g3]
      omega
    · subst n3
      obtain rfl := eight rfl
      have := Windows.cap_mono (show m + (18+4*5+40) + 2 - 2 - p.b ≤ 397 by omega)
      have e : Windows.cap 397 ≤ 178 := by decide +kernel
      omega
  · have h1 : 2^(N+1) ≤ 2^(m + (N+4*g+40) + 2 - 1 - p.b) := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ] at h1
    omega

end CliqueTopology
