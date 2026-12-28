module

public import Review.CliqueTopologyProof.OrderPlanTarget
public import Review.CliqueTopologyProof.OrderSchedule
public import Review.CliqueTopologyProof.RangesDefs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # The check of a list of blocks proves that the plan is a certificate

The function `scan` goes through the list from left to right. Each block that it accepts is one more
block of a plan. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

/-! ## The bound for one block -/

theorem positions_eq (t j : ℕ) :
    Ranges.positions t j = ∏ i ∈ range j, (1 + 2^(t*2^(i+1))) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [prod_range_succ, ← ih]; rfl

theorem blockBound_eq (h ℓ t g : ℕ) : Ranges.blockBound h ℓ t g = blockBound h ℓ t g := by
  have e : ∏ p : Names ℓ g, (1 + 2^weight t p) =
      (1+2^(3*t)) * (1+2^(2*t)) * Ranges.positions t (ℓ-1) * (1+2^(2*t))^(2*g) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool, positions_eq,
      ← Fin.prod_univ_eq_prod_range fun i => 1 + 2^(t*2^(i+1))]
    have checks : ∏ p : Fin g × Bool, (1 + 2^weight (ℓ := ℓ) (g := g) t (.inr (.inr p))) =
        (1+2^(2*t))^(2*g) := by
      simp only [weight, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [mul_comm g 2]
    rw [checks]
    simp only [weight, ite_true, Bool.false_eq_true, ite_false]
    ring
  unfold Ranges.blockBound blockBound
  rw [e]
  ring

/-! ## One more block -/

namespace Plan

variable {p : Plan} {ℓ t m m₁ : ℕ}

theorem Admissible.mono (adm : p.Admissible m) (h : m ≤ m₁) : p.Admissible m₁ :=
  ⟨adm.1.trans h, fun k h1 h2 =>
    let ⟨a, b, c, d, e⟩ := adm.2.1 k h1 h2
    ⟨a, b, c, d.trans h, e⟩, adm.2.2⟩

theorem push_bound : (p.push ℓ t).bound =
    p.bound + blockBound (p.b + 1 - t*(2*p.g (p.K+1)+3)) ℓ t (p.g (p.K+1)) := by
  unfold bound
  change 2^(p.a₀+1) + ∑ k ∈ Icc 1 (p.K+1), _ = _
  rw [sum_Icc_succ_top (by omega), push_new.1, push_new.2, push_shift_new, ← add_assoc]
  refine congrArg (2^(p.a₀+1) + · + _) (sum_congr rfl fun k hk => ?_)
  obtain ⟨h1, h2⟩ := mem_Icc.mp hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [(push_old h2).1, (push_old h2).2, push_shift (by omega)]
  rfl

/-- The blocks that `scan` accepts can be added to the plan `p` that belongs to its arguments. -/
theorem scan_sound {b top' U' X' : ℕ} (l : List (ℕ × ℕ × ℕ)) :
    ∀ (p : Plan) (a m m' top U X : ℕ), p.b = a → p.last p.K = m →
      (1 ≤ p.K → p.last (p.K-1) = m') → (m' ≤ a → p.Admissible top) → p.bound = U → p.points = X →
      (∀ i, p.g (p.K+1+i) = (l.getD i (0, 0, 0)).2.2) →
      Ranges.scan l a m m' top U X = some (b, top', U', X') →
      ∃ q : Plan, q.K = p.K + l.length ∧ q.Admissible top' ∧ q.b = b ∧ q.bound = U' ∧ q.points = X' := by
  induction l with
  | nil =>
    intro p a m m' top U X hb hm hm' adm hU hX hg h
    simp only [Ranges.scan, Bool.cond_eq_ite, Nat.ble_eq] at h
    split_ifs at h with h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨p, rfl, adm h1, hb, hU, hX⟩
  | cons x l ih =>
    obtain ⟨ℓ, t, g⟩ := x
    intro p a m m' top U X hb hm hm' adm hU hX hg h
    simp only [Ranges.scan, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
    split_ifs at h with h1
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := h1
    have g0 : p.g (p.K+1) = g := hg 0
    have low : 1 ≤ t*(2*g+3) := Nat.mul_pos c2 (by omega)
    have old := adm (by omega)
    refine (ih (p.push ℓ t) (a+t*2^ℓ) (a+t*2^ℓ+2^ℓ+t*(2*g+2)) m (max top (a+t*2^ℓ+2^ℓ+t*(2*g+2)))
      (U + Ranges.blockBound (a+1-t*(2*g+3)) ℓ t g) (X+ℓ+1+2*g+2*t)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ h).imp fun q ⟨q1, q2⟩ => ⟨q1.trans ?_, q2⟩
    · rw [push_b, hb]
    · change (p.push ℓ t).last (p.K+1) = _
      rw [push_last_new, hb, g0]
    · intro _
      change (p.push ℓ t).last (p.K+1-1) = _
      rw [Nat.add_sub_cancel, push_last le_rfl, hm]
    · intro h4
      refine push_admissible (old.mono (le_max_left _ _)) c1 c2 ?_ ?_ ?_ ?_ ?_
      · rw [g0]
        exact c3
      · rw [g0, hb]
        exact le_max_right _ _
      · rw [g0, hb]
        exact c4
      · intro hK
        rw [g0, hb, hm' hK]
        omega
      · rw [hm, hb]
        exact h4
    · rw [push_bound, hU, hb, g0, blockBound_eq]
    · rw [push_points, hX, g0]
      omega
    · intro i
      change p.g (p.K+1+1+i) = _
      have := hg (i+1)
      rw [show p.K+1+(i+1) = p.K+1+1+i by omega] at this
      rw [this]
      rfl
    · change p.K+1+l.length = p.K+(l.length+1)
      omega

/-- The numbers of a list are those of an admissible plan. -/
theorem numbers_sound {l : List (ℕ × ℕ × ℕ)} {b top U X : ℕ}
    (h : Ranges.numbers l = some (b, top, U, X)) :
    ∃ q : Plan, 1 ≤ q.K ∧ q.Admissible top ∧ q.b = b ∧ q.bound = U ∧ q.points = X := by
  rcases l with _ | ⟨⟨ℓ, t, g⟩, l⟩
  · cases h
  · let a := t*(2*g+3)-1
    let p : Plan := ⟨a, 0, fun _ => 0, fun _ => 0,
      fun k => (((ℓ, t, g) :: l).getD (k-1) (0, 0, 0)).2.2⟩
    have start : p.Admissible a := by
      refine ⟨le_rfl, fun k h1 h2 => absurd (h1.trans h2) (Nat.not_succ_le_zero 0), fun k h => ?_,
        fun h => absurd h (Nat.not_succ_le_zero 0)⟩
      exact absurd h (Nat.not_succ_le_zero (k+1))
    have first (i : ℕ) : p.g (p.K+1+i) = (((ℓ, t, g) :: l).getD i (0, 0, 0)).2.2 := by
      change (((ℓ, t, g) :: l).getD (0+1+i-1) (0, 0, 0)).2.2 = _
      rw [show 0+1+i-1 = i by omega]
    obtain ⟨q, q1, q2⟩ := scan_sound ((ℓ, t, g) :: l) p a a 0 a (2^(a+1)) a rfl rfl
      (fun h => absurd h (Nat.not_succ_le_zero 0)) (fun _ => start) rfl rfl first h
    refine ⟨q, ?_, q2⟩
    rw [q1]
    change 1 ≤ 0 + (l.length+1)
    omega

end Plan

/-! ## Certificates -/

/-- What an accepted list gives for one pair `(n, z)`. -/
theorem serve {l : List (ℕ × ℕ × ℕ)} {b top U X n z : ℕ}
    (h : Ranges.numbers l = some (b, top, U, X)) (h1 : top + 2 ≤ z) (h2 : U ≤ 2^(z-2))
    (h3 : 2*z + X + 3 ≤ n + b) (h4 : n + 2 ≤ z + X + 2^(z-1-b)) {y : ℕ} (hy : Nat.log 2 y = z) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  obtain ⟨q, q1, q2, rfl, rfl, rfl⟩ := Plan.numbers_sound h
  have := Plan.b_le q2
  exact Plan.certified (by omega) (by omega) ⟨q, q1, ⟨top, q2, h1⟩, h2, h3, h4⟩ hy

/-- Moving a power up by `j` places adds at least `j`. -/
theorem power_step (c j : ℕ) : 2^c + j ≤ 2^(c+j) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have := Nat.two_pow_pos (c+j)
    rw [← add_assoc c, pow_succ]
    omega

/-- One plan for one number of points and an interval of values `z`. -/
theorem goodFor_sound {n z : ℕ} {p : ℕ × ℕ × List (ℕ × ℕ × ℕ)} (h : Ranges.goodFor n p = true)
    (h1 : p.1 ≤ z) (h2 : z ≤ p.2.1) {y : ℕ} (hy : Nat.log 2 y = z) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  unfold Ranges.goodFor at h
  split at h
  · cases h
  · rename_i b top U X hl
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
    refine serve hl (c1.trans h1) (c2.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) ?_ hy
    have : 2^(p.1-1-b) ≤ 2^(z-1-b) := Nat.pow_le_pow_right two_pos (by omega)
    omega

theorem room_sound {first X b : ℕ} : ∀ {k : ℕ}, Ranges.room first X b k = true → ∀ j < k,
    2*(first+j)+X+3 ≤ Ranges.least (first+j)+b
  | k+1, h, j, hj => by
    simp only [Ranges.room, Bool.and_eq_true, Nat.ble_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact room_sound h.2 j hj
    · exact h.1

/-- One plan for all numbers of points below `2z`. -/
theorem good_sound {n z : ℕ} {p : ℕ × ℕ × List (ℕ × ℕ × ℕ)} (h : Ranges.good p = true)
    (h1 : p.1 ≤ z) (h2 : z ≤ p.2.1) (hn : Ranges.least z ≤ n) (hz : n < 2*z) {y : ℕ}
    (hy : Nat.log 2 y = z) : ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  unfold Ranges.good at h
  split at h
  · cases h
  · rename_i b top U X hl
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
    have hb : b ≤ top := by
      obtain ⟨q, -, q2, rfl, -⟩ := Plan.numbers_sound hl
      exact Plan.b_le q2
    have c4 := room_sound c4 (z-p.1) (by omega)
    rw [Nat.add_sub_of_le h1] at c4
    refine serve hl (c1.trans h1) (c2.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) ?_ hy
    have := power_step (p.1-1-b) (z-p.1)
    rw [show p.1-1-b+(z-p.1) = z-1-b by omega] at this
    omega

/-- Intervals that follow one another leave no gap. -/
theorem cover_sound {e : ℕ} : ∀ {l : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))} {z : ℕ},
    Ranges.cover z l = some e → ∀ w, z ≤ w → w < e → ∃ p ∈ l, p.1 ≤ w ∧ w ≤ p.2.1
  | [], z, h, w, h1, h2 => by
    simp only [Ranges.cover, Option.some.injEq] at h
    omega
  | (first, last, b) :: l, z, h, w, h1, h2 => by
    simp only [Ranges.cover, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    split_ifs at h with c
    obtain ⟨rfl, c⟩ := c
    rcases Nat.lt_or_ge last w with hw | hw
    · obtain ⟨p, hp, h⟩ := cover_sound h w hw h2
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
    · exact ⟨_, List.mem_cons_self .., h1, hw⟩

end CliqueTopology
