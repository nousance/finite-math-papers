module

public import Review.BinaryProductProof.SpanningEvents
public import Review.BinaryProductProof.SpanningLists

@[expose] public section

/-! # The margin of the event as a sum of powers -/

namespace SignProjection.Spanning.Tables

open scoped Nat

/-- The value at `(i,j)` or `(j,i)` of a symmetric table listed for `i ≤ j`. -/
def entry : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t::T, i, j => if t.1 = min i j ∧ t.2.1 = max i j then t.2.2 else entry T i j

/-- The table is listed for `i ≤ j < K-1`, each pair once, and `L C / ((i+1)! (j+1)!)` is an
integer in the cells with `i ≥ r`. -/
def valid (r L K : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t::T => Nat.ble t.1 t.2.1 && Nat.ble (t.2.1+2) K &&
      (Nat.blt t.1 r || Nat.beq (L * t.2.2 % ((t.1+1)! * (t.2.1+1)!)) 0) &&
      Nat.beq (entry T t.1 t.2.1) 0 && valid r L K T

/-- The signed weight of a cell. -/
def weight (r L : ℕ) (t : ℕ × ℕ × ℕ) : ℤ :=
  if t.1 = r then ((L * t.2.2 / ((t.1+1)! * (t.2.1+1)!) : ℕ) : ℤ)
  else -((L * t.2.2 / ((t.1+1)! * (t.2.1+1)!) : ℕ) : ℤ)

def expand (r L : ℕ) : List (ℕ × ℕ × ℕ) → List (List ℤ)
  | [] => []
  | t::T => if t.1 < r then expand r L T else
      addRows (outer (beta (t.1+1)) (scale (weight r L t) (beta (t.2.1+1))))
        (if t.1 = t.2.1 then expand r L T else
          addRows (outer (beta (t.2.1+1)) (scale (weight r L t) (beta (t.1+1)))) (expand r L T))

theorem valid_cons {r L K : ℕ} {t : ℕ × ℕ × ℕ} {T : List (ℕ × ℕ × ℕ)} (h : valid r L K (t::T) = true) :
    t.1 ≤ t.2.1 ∧ t.2.1+2 ≤ K ∧ (r ≤ t.1 → (t.1+1)! * (t.2.1+1)! ∣ L * t.2.2) ∧
      entry T t.1 t.2.1 = 0 ∧ valid r L K T = true := by
  rw [valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Nat.ble_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, fun le => Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true
    (h3.resolve_left (not_lt.mpr le))), Nat.eq_of_beq_eq_true h4, h5⟩

theorem entry_large {r L K : ℕ} {T : List (ℕ × ℕ × ℕ)} (h : valid r L K T = true) (i j : ℕ)
    (h' : K ≤ i+1 ∨ K ≤ j+1) : entry T i j = 0 := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    obtain ⟨-, h2, -, -, h5⟩ := valid_cons h
    rw [entry, ite_eq_right, ih h5]
    rintro ⟨-, e⟩
    omega

theorem entry_cons {r L K : ℕ} {t : ℕ × ℕ × ℕ} {T : List (ℕ × ℕ × ℕ)} (h : valid r L K (t::T) = true)
    (i j : ℕ) : entry (t::T) i j = (if t.1 = min i j ∧ t.2.1 = max i j then t.2.2 else 0) + entry T i j := by
  obtain ⟨h1, -, -, h4, -⟩ := valid_cons h
  rw [entry]
  split
  · rename_i e
    have same : ∀ S : List (ℕ × ℕ × ℕ), entry S i j = entry S t.1 t.2.1 := by
      intro S
      induction S with
      | nil => rfl
      | cons s S ih => rw [entry, entry, ih, min_eq_left h1, max_eq_right h1, e.1, e.2]
    rw [same, h4, add_zero]
  · rw [zero_add]

/-- The contribution of the pair `(a,b)`. -/
def part (r L : ℕ) (T : List (ℕ × ℕ × ℕ)) (x y : ℕ → ℤ) (a b : ℕ) : ℤ :=
  (if r < a ∧ r < b then (if min a b = r+1 then 1 else -1) * ((L * entry T (a-1) (b-1) : ℕ) : ℤ) else 0) *
    x a * y b

theorem sum_two (K p q : ℕ) (hp : p < K) (hq : q < K) (F : ℕ → ℕ → ℤ) :
    ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then F a b else 0) =
      F p q + if p = q then 0 else F q p := by
  have one : ∀ u v, u < K → v < K →
      ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (if a = u ∧ b = v then F a b else 0) = F u v := by
    intro u v hu hv
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_range.mpr hu), Finset.sum_eq_single_of_mem v
      (Finset.mem_range.mpr hv), ite_eq_left ⟨rfl, rfl⟩]
    · exact fun b _ ne => ite_eq_right fun h => ne h.2
    · exact fun a _ ne => Finset.sum_eq_zero fun b _ => ite_eq_right fun h => ne h.1
  by_cases e : p = q
  · subst e
    simp only [or_self]
    rw [one p p hp hp, ite_true, add_zero]
  · rw [ite_eq_right e, ← one p q hp hq, ← one q p hq hp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : a = p ∧ b = q
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right fun h2 => e (h1.1.symm.trans h2.1), add_zero]
    · by_cases h2 : a = q ∧ b = p
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]

theorem onto_ev (m a : ℕ) : ev m 0 (beta a) = onto m a := by rw [ev_beta, onto_diff]

theorem ev2_expand (r L K m n : ℕ) (T : List (ℕ × ℕ × ℕ)) (h : valid r L K T = true) :
    ev2 m n 0 (expand r L T) = ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
      part r L T (fun a => Nat.stirlingSecond m a) (fun b => Nat.stirlingSecond n b) a b := by
  induction T with
  | nil => simp [expand, ev2, part, entry]
  | cons t T ih =>
    obtain ⟨h1, h2, h3, -, h5⟩ := valid_cons h
    have ih := ih h5
    let F : ℕ → ℕ → ℤ := fun a b => (if r ≤ t.1 then (if t.1 = r then 1 else -1) * ((L * t.2.2 : ℕ) : ℤ) else 0) *
      Nat.stirlingSecond m a * Nat.stirlingSecond n b
    have cut : ∀ a b, part r L (t::T) (fun a => Nat.stirlingSecond m a) (fun b => Nat.stirlingSecond n b) a b =
        (if (a = t.1+1 ∧ b = t.2.1+1) ∨ (a = t.2.1+1 ∧ b = t.1+1) then F a b else 0) +
          part r L T (fun a => Nat.stirlingSecond m a) (fun b => Nat.stirlingSecond n b) a b := by
      intro a b
      rw [part, part, entry_cons h]
      by_cases lt : r < a ∧ r < b
      · rw [ite_eq_left lt, ite_eq_left lt]
        by_cases e : t.1 = min (a-1) (b-1) ∧ t.2.1 = max (a-1) (b-1)
        · have e' : (a = t.1+1 ∧ b = t.2.1+1) ∨ (a = t.2.1+1 ∧ b = t.1+1) := by omega
          have m1 : min a b = t.1+1 := by omega
          rw [ite_eq_left e, ite_eq_left e']
          simp only [F, m1, add_left_inj]
          rw [ite_eq_left (show r ≤ t.1 by omega)]
          push_cast; ring
        · have e' : ¬ ((a = t.1+1 ∧ b = t.2.1+1) ∨ (a = t.2.1+1 ∧ b = t.1+1)) := by omega
          rw [ite_eq_right e, ite_eq_right e', zero_add, zero_add]
      · rw [ite_eq_right lt, ite_eq_right lt]
        by_cases e' : (a = t.1+1 ∧ b = t.2.1+1) ∨ (a = t.2.1+1 ∧ b = t.1+1)
        · rw [ite_eq_left e']
          simp only [F]
          rw [ite_eq_right (show ¬ r ≤ t.1 by omega)]
          ring
        · rw [ite_eq_right e']; ring
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => cut a b]
    simp only [Finset.sum_add_distrib]
    rw [sum_two K _ _ (by omega) (by omega), ← ih, expand]
    by_cases lt : t.1 < r
    · rw [ite_eq_left lt]
      simp only [F]
      rw [ite_eq_right (not_le.mpr lt)]
      simp
    · have w : weight r L t * (((t.1+1)! * (t.2.1+1)! : ℕ) : ℤ) =
          (if t.1 = r then 1 else -1) * ((L * t.2.2 : ℕ) : ℤ) := by
        have d := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel (h3 (not_lt.mp lt)))
        rw [Nat.cast_mul] at d
        rw [weight]
        split
        · rw [d, one_mul]
        · rw [neg_mul, d, neg_one_mul]
      have term : ∀ a b : ℕ, (a = t.1+1 ∧ b = t.2.1+1) ∨ (a = t.2.1+1 ∧ b = t.1+1) →
          ev2 m n 0 (outer (beta a) (scale (weight r L t) (beta b))) = F a b := by
        intro a b h
        rw [ev2_outer, ev_scale, onto_ev, onto_ev, onto_eq, onto_eq]
        simp only [F]
        rw [ite_eq_left (not_lt.mp lt), ← w]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> ring
      rw [ite_eq_right lt, ev2_addRows, term _ _ (Or.inl ⟨rfl, rfl⟩)]
      by_cases e : t.1 = t.2.1
      · rw [ite_eq_left e, ite_eq_left (by rw [e]), add_zero]
      · rw [ite_eq_right e, ite_eq_right (by omega), ev2_addRows, term _ _ (Or.inr ⟨rfl, rfl⟩), add_assoc]

/-- `L (U - V)` as an exponential sum. -/
theorem margin {r L K : ℕ} {T : List (ℕ × ℕ × ℕ)} {A : List (List ℤ)} (hr : 1 ≤ r)
    (hC : ∀ i j, basics (r-1) i j = entry T i j) (hv : valid r L K T = true) (hA : expand r L T = A)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (L : ℤ) * (((observedKinds r m n fun k => k = r+1).ncard : ℤ) -
      (observedKinds r m n fun k => k ≠ r+1).ncard) = (2^(m+n-1) : ℕ) * ev2 m n 0 A := by
  have big : ∀ i j, K ≤ i+1 ∨ K ≤ j+1 → basics (r-1) i j = 0 := fun i j h => by
    rw [hC, entry_large hv i j h]
  rw [observed_eq hr hm hn _ big, observed_eq hr hm hn _ big, ← hA, ev2_expand r L K m n T hv,
    Nat.cast_mul, Nat.cast_mul, ← mul_sub, mul_left_comm]
  congr 1
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [part]
  by_cases h : r < a ∧ r < b
  · by_cases h' : min a b = r+1
    · rw [ite_eq_left ⟨h.1, h.2, h'⟩, ite_eq_right fun g => g.2.2 h', ite_eq_left h, ite_eq_left h', hC]
      push_cast; ring
    · rw [ite_eq_right fun g => h' g.2.2, ite_eq_left ⟨h.1, h.2, h'⟩, ite_eq_left h, ite_eq_right h', hC]
      push_cast; ring
  · rw [ite_eq_right fun g => h ⟨g.1, g.2.1⟩, ite_eq_right fun g => h ⟨g.1, g.2.1⟩, ite_eq_right h]
    push_cast; ring

end SignProjection.Spanning.Tables
