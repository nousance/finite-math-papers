module

public import Review.BinaryProductProof.SpanningDefs

@[expose] public section

/-! # Hyperplanes and sign conditions in the cube

All counts use flips of blocks of coordinates. A block flip is an involution of the cube. -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical

variable {r : ℕ}

def turn (B : Finset (Fin r)) (v : Space r) : Space r := fun j => if j ∈ B then -v j else v j

theorem turn_turn (B : Finset (Fin r)) (v : Space r) : turn B (turn B v) = v := by
  funext j
  by_cases h : j ∈ B <;> simp [turn, h]

theorem turn_mem (B : Finset (Fin r)) {v : Space r} (h : v ∈ cube (Fin r)) :
    turn B v ∈ cube (Fin r) := by
  rw [mem_cube] at h ⊢
  intro j
  unfold turn
  split
  · exact (h j).opp
  · exact h j

/-- The part of a scalar product on a block. -/
def part (B : Finset (Fin r)) (f v : Space r) : ℝ := ∑ j ∈ B, f j * v j

theorem dot_turn (B : Finset (Fin r)) (f v : Space r) :
    f ⬝ᵥ turn B v = f ⬝ᵥ v - 2 * part B f v := by
  unfold dotProduct part turn
  rw [mul_sum, ← univ_inter B, ← sum_ite_mem, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ B
  · simp only [mem_inter, mem_univ, true_and, h, ite_true]; ring
  · simp only [mem_inter, mem_univ, true_and, h, ite_false]; ring

theorem part_turn {B C : Finset (Fin r)} (d : Disjoint B C) (f v : Space r) :
    part B f (turn C v) = part B f v := by
  refine sum_congr rfl fun j hj => ?_
  simp [turn, disjoint_left.mp d hj]

/-! ## Counting with free flips -/

theorem sum_turn {H : Finset (Space r)} {B : Finset (Fin r)} (closed : ∀ v ∈ H, turn B v ∈ H)
    (g : Space r → ℕ) : ∑ v ∈ H, g (turn B v) = ∑ v ∈ H, g v :=
  sum_nbij' (turn B) (turn B) closed closed (fun v _ => turn_turn B v) (fun v _ => turn_turn B v)
    (fun _ _ => rfl)

theorem card_turn {H : Finset (Space r)} {B : Finset (Fin r)} (closed : ∀ v ∈ H, turn B v ∈ H)
    (p : Space r → Prop) : #(H.filter fun v => p (turn B v)) = #(H.filter p) := by
  rw [card_filter, card_filter]
  exact sum_turn closed fun v => if p v then 1 else 0

theorem toggle {H : Finset (Space r)} {B : Finset (Fin r)} (closed : ∀ v ∈ H, turn B v ∈ H)
    {p : Space r → Prop} (h : ∀ v ∈ H, p (turn B v) ↔ ¬ p v) : 2 * #(H.filter p) = #H := by
  have e : H.filter (fun v => p (turn B v)) = H.filter fun v => ¬ p v := filter_congr h
  have a := card_turn closed p
  have b := card_filter_add_card_filter_not (s := H) p
  rw [e] at a
  omega

theorem three_of_four {H : Finset (Space r)} {B C : Finset (Fin r)}
    (closedB : ∀ v ∈ H, turn B v ∈ H) (closedC : ∀ v ∈ H, turn C v ∈ H) {p : Space r → Prop}
    (h : ∀ v ∈ H, p v → p (turn B v) → p (turn C v) → p (turn B (turn C v)) → False) :
    4 * #(H.filter p) ≤ 3 * #H := by
  let g : Space r → ℕ := fun v => if p v then 1 else 0
  have a := sum_turn closedB g
  have b := sum_turn closedC g
  have c := (sum_turn closedC fun v => g (turn B v)).trans a
  have bound : ∑ v ∈ H, (g v + g (turn B v) + g (turn C v) + g (turn B (turn C v))) ≤ ∑ _v ∈ H, 3 := by
    refine sum_le_sum fun v hv => ?_
    have := h v hv
    simp only [g]
    split_ifs <;> simp_all
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, a, b, c, sum_const, smul_eq_mul] at bound
  rw [card_filter]
  change 4 * ∑ v ∈ H, g v ≤ _
  omega

/-! ## A form with three nonzero coefficients -/

def ind (x : ℝ) : ℕ := if x = 0 then 1 else 0

def both (g : ℝ → ℕ) (a K : ℝ) : ℕ := g K + g (K - 2*a)

theorem both_neg (g : ℝ → ℕ) (a K : ℝ) : both g a K = both g (-a) (K - 2*a) := by
  unfold both
  rw [show K - 2*a - 2*(-a) = K by ring, Nat.add_comm]

theorem chain4 {x y z w : ℝ} (a : y < x) (b : z < y) (c : w < z) :
    ind x + ind y + ind z + ind w ≤ 1 := by
  unfold ind
  split_ifs <;> first | omega | (exfalso; linarith)

theorem chain2 {x y : ℝ} (a : y < x) : ind x + ind y ≤ 1 := by
  unfold ind
  split_ifs <;> first | omega | (exfalso; linarith)

theorem three_of_eight_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (K : ℝ) :
    both (both (both ind c) b) a K ≤ 3 := by
  have x := chain4 (x := K) (y := K-2*c) (z := K-2*b-2*c) (w := K-2*a-2*b-2*c)
    (by linarith) (by linarith) (by linarith)
  have y := chain2 (x := K-2*b) (y := K-2*a-2*b) (by linarith)
  have z := chain2 (x := K-2*a) (y := K-2*a-2*c) (by linarith)
  unfold both
  omega

theorem three_of_eight {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (K : ℝ) :
    both (both (both ind c) b) a K ≤ 3 := by
  have C : ∃ c' : ℝ, 0 < c' ∧ ∃ t, ∀ K, both ind c K = both ind c' (K - t) := by
    rcases hc.lt_or_gt with h | h
    · exact ⟨-c, by linarith, 2*c, fun K => both_neg _ _ _⟩
    · exact ⟨c, h, 0, fun K => by rw [sub_zero]⟩
  obtain ⟨c', hc', t, ht⟩ := C
  have B : ∃ b' : ℝ, 0 < b' ∧ ∃ t, ∀ K, both (both ind c) b K = both (both ind c') b' (K - t) := by
    have e : ∀ K, both (both ind c) b K = both (both ind c') b (K - t) := by
      intro K
      unfold both at ht ⊢
      rw [ht, ht, show K - 2*b - t = K - t - 2*b by ring]
    rcases hb.lt_or_gt with h | h
    · exact ⟨-b, by linarith, t + 2*b, fun K => by
        rw [e, both_neg, show K - t - 2*b = K - (t+2*b) by ring]⟩
    · exact ⟨b, h, t, e⟩
  obtain ⟨b', hb', s, hs⟩ := B
  have e : both (both (both ind c) b) a K = both (both (both ind c') b') a (K - s) := by
    have hs' := hs
    unfold both at hs ⊢
    rw [hs, hs, show K - 2*a - s = K - s - 2*a by ring]
  rw [e]
  rcases ha.lt_or_gt with h | h
  · rw [both_neg]
    exact three_of_eight_pos (by linarith) hb' hc' _
  · exact three_of_eight_pos h hb' hc' _

/-- A hyperplane involving three coordinates has at most three eighths of the sign vectors. -/
theorem three_eighths (f : Space r) {i j k : Fin r} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : f i ≠ 0) (hj : f j ≠ 0) (hk : f k ≠ 0) :
    8 * #((cube (Fin r)).filter fun x => f ⬝ᵥ x = 0) ≤ 3 * #(cube (Fin r)) := by
  set H := cube (Fin r)
  let g : Space r → ℕ := fun v => ind (f ⬝ᵥ v)
  have cl : ∀ B : Finset (Fin r), ∀ v ∈ H, turn B v ∈ H := fun B v hv => turn_mem B hv
  have pointwise : ∀ v ∈ H, (g v + g (turn {k} v)) + (g (turn {j} v) + g (turn {j} (turn {k} v))) +
      ((g (turn {i} v) + g (turn {i} (turn {k} v))) +
        (g (turn {i} (turn {j} v)) + g (turn {i} (turn {j} (turn {k} v))))) ≤ 3 := by
    intro v hv
    have nz : ∀ l, v l ≠ 0 := fun l => sign_ne_zero (mem_cube.mp hv l)
    have h := three_of_eight (mul_ne_zero hi (nz i)) (mul_ne_zero hj (nz j))
      (mul_ne_zero hk (nz k)) (f ⬝ᵥ v)
    have dij : Disjoint ({i} : Finset (Fin r)) {j} := by simpa using ij
    have dik : Disjoint ({i} : Finset (Fin r)) {k} := by simpa using ik
    have djk : Disjoint ({j} : Finset (Fin r)) {k} := by simpa using jk
    have one : ∀ l (w : Space r), part {l} f w = f l * w l := fun l w => by simp [part]
    simp only [g, dot_turn, part_turn dij, part_turn dik, part_turn djk, one]
    unfold both at h
    refine le_of_eq_of_le ?_ h
    ring_nf
  have total := sum_le_sum pointwise
  simp only [sum_add_distrib] at total
  have k1 : ∑ v ∈ H, g (turn {k} v) = ∑ v ∈ H, g v := sum_turn (cl {k}) g
  have j1 : ∑ v ∈ H, g (turn {j} v) = ∑ v ∈ H, g v := sum_turn (cl {j}) g
  have i1 : ∑ v ∈ H, g (turn {i} v) = ∑ v ∈ H, g v := sum_turn (cl {i}) g
  have jk1 : ∑ v ∈ H, g (turn {j} (turn {k} v)) = ∑ v ∈ H, g v :=
    (sum_turn (cl {k}) fun v => g (turn {j} v)).trans j1
  have ik1 : ∑ v ∈ H, g (turn {i} (turn {k} v)) = ∑ v ∈ H, g v :=
    (sum_turn (cl {k}) fun v => g (turn {i} v)).trans i1
  have ij1 : ∑ v ∈ H, g (turn {i} (turn {j} v)) = ∑ v ∈ H, g v :=
    (sum_turn (cl {j}) fun v => g (turn {i} v)).trans i1
  have ijk1 : ∑ v ∈ H, g (turn {i} (turn {j} (turn {k} v))) = ∑ v ∈ H, g v :=
    (sum_turn (cl {k}) fun v => g (turn {i} (turn {j} v))).trans ij1
  have const : ∑ _v ∈ H, 3 = #H * 3 := by rw [sum_const, smul_eq_mul]
  rw [card_filter]
  change 8 * ∑ v ∈ H, g v ≤ _
  linarith

end SignProjection.Spanning
