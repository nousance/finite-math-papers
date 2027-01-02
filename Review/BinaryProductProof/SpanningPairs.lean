module

public import Review.BinaryProductProof.SpanningCube

@[expose] public section

/-! # Pair hyperplanes

The sets of sign vectors with `x i = s * x j`. They have half the cube, two of them share at
most a quarter, and a form that fails somewhere on one accepts at most three quarters of it. -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical

variable {r : ℕ} {i j : Fin r} {s : ℝ}

/-- The sign vectors with `x i = s * x j`. -/
def side (i j : Fin r) (s : ℝ) : Finset (Space r) := (cube (Fin r)).filter fun x => x i = s * x j

theorem mem_side {x : Space r} : x ∈ side i j s ↔ (∀ k, IsSign (x k)) ∧ x i = s * x j := by
  rw [side, mem_filter, mem_cube]

theorem other_sign {x y : ℝ} (hx : IsSign x) (hy : IsSign y) : -x = y ↔ ¬ x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem side_card (ij : i ≠ j) (hs : IsSign s) : 2 * #(side i j s) = #(cube (Fin r)) := by
  refine toggle (B := {i}) (fun v hv => turn_mem _ hv) fun v hv => ?_
  have h := mem_cube.mp hv
  simp only [turn, mem_singleton, ite_eq_right ij.symm, ite_true]
  exact other_sign (h i) (hs.prod (h j))

theorem side_turn {B : Finset (Fin r)} (h : i ∈ B ↔ j ∈ B) {v : Space r} (hv : v ∈ side i j s) :
    turn B v ∈ side i j s := by
  rw [side, mem_filter] at hv ⊢
  refine ⟨turn_mem B hv.1, ?_⟩
  by_cases hj : j ∈ B
  · simp [turn, hj, h.mpr hj, hv.2]
  · simp [turn, hj, show i ∉ B from fun e => hj (h.mp e), hv.2]

theorem side_inter {i' j' : Fin r} {s' : ℝ} (lt : i < j) (lt' : i' < j') (hs : IsSign s)
    (hs' : IsSign s') (ne : (i, j, s) ≠ (i', j', s')) :
    4 * #((side i j s).filter fun x => x ∈ side i' j' s') ≤ #(cube (Fin r)) := by
  have half := side_card lt.ne hs
  by_cases same : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := same
    have empty : (side i' j' s).filter (fun x => x ∈ side i' j' s') = ∅ := by
      refine filter_eq_empty_iff.mpr fun x hx hx' => ne ?_
      rw [mem_side] at hx hx'
      have := mul_right_cancel₀ (sign_ne_zero (hx.1 j')) (hx.2.symm.trans hx'.2)
      rw [this]
    simp [empty]
  · have step : ∀ k l : Fin r, k ≠ l → k ≠ i → k ≠ j → ∀ p : Space r → Prop,
        (∀ v ∈ side i j s, p (turn {k} v) ↔ ¬ p v) →
        2 * #((side i j s).filter p) = #(side i j s) := by
      intro k l _ ki kj p h
      exact toggle (B := {k}) (fun v hv => side_turn (by simp [ki.symm, kj.symm]) hv) h
    have conv : (side i j s).filter (fun x => x ∈ side i' j' s') =
        (side i j s).filter fun x => x i' = s' * x j' :=
      filter_congr fun x hx =>
        ⟨fun h => (mem_side.mp h).2, fun h => mem_side.mpr ⟨(mem_side.mp hx).1, h⟩⟩
    rw [conv]
    have pick : (i' ≠ i ∧ i' ≠ j) ∨ (j' ≠ i ∧ j' ≠ j) := by
      by_contra! h
      by_cases a : i' = i
      · exact same ⟨a, h.2 (by rw [← a]; exact lt'.ne')⟩
      · have b := h.1 a
        have c : j' = i := by by_contra c; exact absurd (h.2 c) (by rw [← b]; exact lt'.ne')
        rw [b, c] at lt'
        exact absurd lt lt'.asymm
    have eq : 2 * #((side i j s).filter fun x => x i' = s' * x j') = #(side i j s) := by
      rcases pick with ⟨a, b⟩ | ⟨a, b⟩
      · refine step i' j' lt'.ne a b _ fun v hv => ?_
        have h := (mem_side.mp hv).1
        simp only [turn, mem_singleton, ite_eq_right lt'.ne', ite_true]
        exact other_sign (h i') (hs'.prod (h j'))
      · refine step j' i' lt'.ne' a b _ fun v hv => ?_
        have h := (mem_side.mp hv).1
        simp only [turn, mem_singleton, ite_eq_right lt'.ne, ite_true]
        rw [show s' * -v j' = -(s' * v j') by ring, eq_comm, eq_comm (a := v i')]
        exact other_sign (hs'.prod (h j')) (h i')
    omega

/-- Four values reached by two nonzero changes are not all signs. -/
theorem four_signs {v a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsSign v) (h1 : IsSign (v - 2*a))
    (h2 : IsSign (v - 2*b)) (h3 : IsSign (v - 2*b - 2*a)) : False := by
  have e1 := sign_neg_of_ne h h1 (fun e => ha (by linarith))
  have e2 := sign_neg_of_ne h h2 (fun e => hb (by linarith))
  have e3 := sign_neg_of_ne h2 h3 (fun e => ha (by linarith))
  rcases h with rfl | rfl <;> [apply hb; apply hb] <;> linarith

theorem two_blocks {B C : Finset (Fin r)} (hB : i ∈ B ↔ j ∈ B) (hC : i ∈ C ↔ j ∈ C)
    (d : Disjoint B C) {f : Space r} (nB : ∀ v ∈ side i j s, part B f v ≠ 0)
    (nC : ∀ v ∈ side i j s, part C f v ≠ 0) :
    4 * #((side i j s).filter fun x => IsSign (f ⬝ᵥ x)) ≤ 3 * #(side i j s) := by
  refine three_of_four (B := B) (C := C) (fun v hv => side_turn hB hv) (fun v hv => side_turn hC hv)
    fun v hv a b c e => ?_
  simp only [dot_turn, part_turn d] at b c e
  exact four_signs (nB v hv) (nC v hv) a b c e

/-- A form that fails at some point accepts at most three quarters. -/
theorem side_signs (ij : i ≠ j) {f : Space r}
    (fails : ∃ x ∈ side i j s, ¬ IsSign (f ⬝ᵥ x)) :
    4 * #((side i j s).filter fun x => IsSign (f ⬝ᵥ x)) ≤ 3 * #(side i j s) := by
  let g := s * f i + f j
  let K : Finset (Fin r) := univ.filter fun k => (k ≠ i ∧ k ≠ j) ∧ f k ≠ 0
  have value : ∀ v ∈ side i j s, f ⬝ᵥ v = g * v j + ∑ k ∈ K, f k * v k := by
    intro v hv
    have e := (mem_side.mp hv).2
    have a : f ⬝ᵥ v = ∑ k ∈ ({i, j} : Finset (Fin r)), f k * v k +
        ∑ k ∈ univ \ ({i, j} : Finset (Fin r)), f k * v k := by
      rw [add_comm, sum_sdiff (subset_univ _)]; rfl
    have b : ∑ k ∈ univ \ ({i, j} : Finset (Fin r)), f k * v k = ∑ k ∈ K, f k * v k := by
      refine (sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
      · simpa using (mem_filter.mp hk).2.1
      · have : f k = 0 := by
          by_contra nz
          exact hk' (mem_filter.mpr ⟨mem_univ k, by simpa using hk, nz⟩)
        rw [this, zero_mul]
    rw [a, b, sum_pair ij, e]
    simp only [g]
    ring
  have block : ∀ v ∈ side i j s, part {i, j} f v = g * v j := by
    intro v hv
    rw [part, sum_pair ij, (mem_side.mp hv).2]
    simp only [g]
    ring
  have single : ∀ k ∈ K, ∀ v ∈ side i j s, part {k} f v ≠ 0 := by
    intro k hk v hv
    rw [part, sum_singleton]
    exact mul_ne_zero (mem_filter.mp hk).2.2 (sign_ne_zero ((mem_side.mp hv).1 k))
  have out : ∀ k ∈ K, k ≠ i ∧ k ≠ j := fun k hk => (mem_filter.mp hk).2.1
  have constant : (∀ v ∈ side i j s, ∀ w ∈ side i j s, IsSign (f ⬝ᵥ v) → IsSign (f ⬝ᵥ w)) →
      4 * #((side i j s).filter fun x => IsSign (f ⬝ᵥ x)) ≤ 3 * #(side i j s) := by
    intro h
    obtain ⟨x, hx, no⟩ := fails
    rw [filter_eq_empty_iff.mpr fun v hv yes => no (h v hv x hx yes)]
    simp
  have scale : ∀ {c a b : ℝ}, IsSign a → IsSign b → IsSign (c * a) → IsSign (c * b) := by
    intro c a b ha hb h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simpa [isSign_neg] using h
  by_cases g0 : g = 0
  · rcases Nat.lt_or_ge 1 #K with two | small
    · obtain ⟨k, hk, l, hl, ne⟩ := one_lt_card.mp two
      refine two_blocks (B := {k}) (C := {l}) ?_ ?_ (by simpa using ne) (single k hk) (single l hl)
      · simp [(out k hk).1.symm, (out k hk).2.symm]
      · simp [(out l hl).1.symm, (out l hl).2.symm]
    · refine constant fun v hv w hw h => ?_
      rw [value v hv, g0, zero_mul, zero_add] at h
      rw [value w hw, g0, zero_mul, zero_add]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with e | e
      · rw [card_eq_zero.mp e, sum_empty] at h ⊢
        exact h
      · obtain ⟨k, e⟩ := card_eq_one.mp e
        rw [e, sum_singleton] at h ⊢
        exact scale ((mem_side.mp hv).1 k) ((mem_side.mp hw).1 k) h
  · rcases K.eq_empty_or_nonempty with e | ⟨k, hk⟩
    · refine constant fun v hv w hw h => ?_
      rw [value v hv, e, sum_empty, add_zero] at h
      rw [value w hw, e, sum_empty, add_zero]
      exact scale ((mem_side.mp hv).1 j) ((mem_side.mp hw).1 j) h
    · refine two_blocks (B := {i, j}) (C := {k}) (by simp) ?_ ?_ ?_ (single k hk)
      · simp [(out k hk).1.symm, (out k hk).2.symm]
      · simp [(out k hk).1, (out k hk).2]
      · intro v hv
        rw [block v hv]
        exact mul_ne_zero g0 (sign_ne_zero ((mem_side.mp hv).1 j))

/-- The zeros of a nonzero form are at most three eighths of the cube, or lie in one side. -/
theorem zeros_cases {f : Space r} (nz : f ≠ 0) :
    8 * #((cube (Fin r)).filter fun x => f ⬝ᵥ x = 0) ≤ 3 * #(cube (Fin r)) ∨
    ∃ (i j : Fin r) (b : Bool), i < j ∧ ∀ x ∈ cube (Fin r), f ⬝ᵥ x = 0 →
      x i = (if b then 1 else -1) * x j := by
  let K : Finset (Fin r) := univ.filter fun k => f k ≠ 0
  have value : ∀ x : Space r, f ⬝ᵥ x = ∑ k ∈ K, f k * x k := by
    intro x
    refine (sum_subset (subset_univ K) fun k _ hk => ?_).symm
    have : f k = 0 := by
      by_contra h
      exact hk (mem_filter.mpr ⟨mem_univ k, h⟩)
    rw [this, zero_mul]
  have nonzero : ∀ k ∈ K, f k ≠ 0 := fun k hk => (mem_filter.mp hk).2
  have none : (∀ x ∈ cube (Fin r), f ⬝ᵥ x ≠ 0) →
      8 * #((cube (Fin r)).filter fun x => f ⬝ᵥ x = 0) ≤ 3 * #(cube (Fin r)) := by
    intro h
    rw [filter_eq_empty_iff.mpr h]
    simp
  rcases Nat.lt_or_ge 2 #K with three | small
  · obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk⟩ := two_lt_card.mp three
    exact Or.inl (three_eighths f ij ik jk (nonzero i hi) (nonzero j hj) (nonzero k hk))
  · have pos : 1 ≤ #K := by
      by_contra h
      apply nz
      funext k
      by_contra e
      have : k ∈ K := mem_filter.mpr ⟨mem_univ k, e⟩
      rw [card_eq_zero.mp (show #K = 0 by omega)] at this
      exact absurd this (notMem_empty k)
    rcases (show #K = 1 ∨ #K = 2 by omega) with e | e
    · obtain ⟨k, e⟩ := card_eq_one.mp e
      refine Or.inl (none fun x hx => ?_)
      rw [value, e, sum_singleton]
      exact mul_ne_zero (nonzero k (by rw [e]; exact mem_singleton_self k))
        (sign_ne_zero (mem_cube.mp hx k))
    · obtain ⟨i, j, lt, e⟩ : ∃ i j : Fin r, i < j ∧ K = {i, j} := by
        obtain ⟨i, j, ne, e⟩ := card_eq_two.mp e
        rcases lt_or_gt_of_ne ne with h | h
        · exact ⟨i, j, h, e⟩
        · exact ⟨j, i, h, by rw [e, pair_comm]⟩
      by_cases h : ∀ x ∈ cube (Fin r), f ⬝ᵥ x ≠ 0
      · exact Or.inl (none h)
      · push Not at h
        obtain ⟨y, hy, zero⟩ := h
        have yi := mem_cube.mp hy i
        have yj := mem_cube.mp hy j
        rw [value, e, sum_pair lt.ne] at zero
        have fi := nonzero i (by rw [e]; simp)
        refine Or.inr ⟨i, j, decide (y i = y j), lt, fun x hx z => ?_⟩
        rw [value, e, sum_pair lt.ne] at z
        have key : x i * y j = y i * x j := by
          apply mul_left_cancel₀ fi
          linear_combination y j * z - x j * zero
        rcases yi with a | a <;> rcases yj with b | b <;> rw [a, b] at key ⊢ <;> norm_num <;>
          linarith

end SignProjection.Spanning
