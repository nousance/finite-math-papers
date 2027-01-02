module

public import Review.BinaryProductProof.SpanningMargin

@[expose] public section

/-! # From tables to exponential terms, as lists

The kernel evaluates these functions on the counting tables. -/

namespace SignProjection.Spanning.Tables.Terms

open scoped Nat

/-- `∑ c x^n` over the pairs `(x, c)`. -/
def pw (n : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | t::T => t.2 * (t.1^n : ℕ) + pw n T

theorem pw_append (n : ℕ) (S T : List (ℕ × ℤ)) : pw n (S ++ T) = pw n S + pw n T := by
  induction S with
  | nil => simp [pw]
  | cons s S ih => rw [List.cons_append, pw, pw, ih, add_assoc]

theorem pw_reverse (n : ℕ) (T : List (ℕ × ℤ)) : pw n T.reverse = pw n T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [List.reverse_cons, pw_append, ih, pw, pw, pw]; ring

def times (k : ℤ) (T : List (ℕ × ℤ)) : List (ℕ × ℤ) := T.map fun t => (t.1, k * t.2)

theorem pw_times (n : ℕ) (k : ℤ) (T : List (ℕ × ℤ)) : pw n (times k T) = k * pw n T := by
  induction T with
  | nil => simp [times, pw]
  | cons t T ih =>
    change k * t.2 * (t.1^n : ℕ) + pw n (times k T) = _
    rw [ih, pw]; ring

/-- Merge two lists with ascending bases and add the coefficients of equal bases. -/
def merge : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, S, T => S ++ T
  | _+1, [], T => T
  | _+1, s::S, [] => s::S
  | k+1, s::S, t::T =>
    if Nat.blt s.1 t.1 then s :: merge k S (t::T)
    else if Nat.blt t.1 s.1 then t :: merge k (s::S) T
    else if s.2 + t.2 = 0 then merge k S T else (s.1, s.2 + t.2) :: merge k S T

theorem pw_merge (n k : ℕ) (S T : List (ℕ × ℤ)) : pw n (merge k S T) = pw n S + pw n T := by
  induction k generalizing S T with
  | zero => rw [merge, pw_append]
  | succ k ih =>
    rcases S with _ | ⟨s, S⟩
    · simp [merge, pw]
    rcases T with _ | ⟨t, T⟩
    · simp [merge, pw]
    rw [merge]
    split
    · rw [pw, ih, pw, pw]; ring
    · split
      · rw [pw, ih, pw, pw]; ring
      · rename_i h1 h2
        rw [Nat.blt_eq] at h1 h2
        have e : s.1 = t.1 := by omega
        split
        · rename_i z
          rw [ih, pw, pw, e]
          linear_combination -((t.1^n : ℕ) : ℤ) * z
        · rw [pw, ih, pw, pw, e]; ring

/-- The terms of one row, with one factor of the base moved to the coefficient. -/
def rowPowers (i : ℕ) : ℕ → List ℤ → List (ℕ × ℤ)
  | _, [] => []
  | j, c::l => if c * (i*j : ℕ) = 0 then rowPowers i (j+1) l else (i*j, c * (i*j : ℕ)) :: rowPowers i (j+1) l

theorem pw_rowPowers (n i j : ℕ) (l : List ℤ) :
    pw n (rowPowers i j l) = (i^(n+1) : ℕ) * ev (n+1) j l := by
  induction l generalizing j with
  | nil => simp [rowPowers, pw, ev]
  | cons c l ih =>
    have e : c * ((i*j : ℕ) : ℤ) * ((i*j)^n : ℕ) = (i^(n+1) : ℕ) * (c * (j^(n+1) : ℕ)) := by
      push_cast; ring
    rw [rowPowers, ev, mul_add, ← e]
    split
    · rename_i z
      rw [ih, z, zero_mul, zero_add]
    · rw [pw, ih]

def collect : ℕ → List (List ℤ) → List (ℕ × ℤ)
  | _, [] => []
  | i, r::A => merge 1000 (rowPowers i 0 r) (collect (i+1) A)

theorem pw_collect (n i : ℕ) (A : List (List ℤ)) : pw n (collect i A) = ev2 (n+1) (n+1) i A := by
  induction A generalizing i with
  | nil => simp [collect, pw, ev2]
  | cons r A ih => rw [collect, pw_merge, pw_rowPowers, ih, ev2]

/-! ## Whitney numbers -/

/-- The weight of one ordered cell. -/
def cell (d L i j c : ℕ) : ℤ := (-1)^(j+d) * ((L * c / (j ! * (i+1)!) : ℕ) : ℤ)

def weigh (d L : ℕ) : List (ℕ × ℕ × ℕ) → List ℤ
  | [] => []
  | t::T => add (scale (cell d L t.1 t.2.1 t.2.2) (beta (t.1+1)))
      (if t.1 = t.2.1 then weigh d L T else
        add (scale (cell d L t.2.1 t.1 t.2.2) (beta (t.2.1+1))) (weigh d L T))

/-- The entries `(a, q, J(a,q,q))`. -/
def saturate (L : ℕ) : List (ℕ × ℕ × ℕ) → List ℤ
  | [] => []
  | t::T => add (scale ((L * t.2.2 / ((t.2.1-1)! * t.1 !) : ℕ) : ℤ) (beta t.1)) (saturate L T)

def lookup : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t::T, a, q => if t.1 = a ∧ t.2.1 = q then t.2.2 else lookup T a q

/-- Each pair is listed once, `1 ≤ q ≤ 2^(a-1)`, and the weights are integers. -/
def proper (L : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t::T => Nat.ble 1 t.1 && Nat.ble 1 t.2.1 && Nat.ble t.2.1 (2^(t.1-1)) &&
      Nat.beq (L * t.2.2 % ((t.2.1-1)! * t.1 !)) 0 && Nat.beq (lookup T t.1 t.2.1) 0 && proper L T

theorem proper_cons {L : ℕ} {t : ℕ × ℕ × ℕ} {T : List (ℕ × ℕ × ℕ)} (h : proper L (t::T) = true) :
    1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 2^(t.1-1) ∧ (t.2.1-1)! * t.1 ! ∣ L * t.2.2 ∧
      lookup T t.1 t.2.1 = 0 ∧ proper L T = true := by
  rw [proper, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h4), Nat.eq_of_beq_eq_true h5, h6⟩

theorem lookup_cons {L : ℕ} {t : ℕ × ℕ × ℕ} {T : List (ℕ × ℕ × ℕ)} (h : proper L (t::T) = true) (a q : ℕ) :
    lookup (t::T) a q = (if t.1 = a ∧ t.2.1 = q then t.2.2 else 0) + lookup T a q := by
  obtain ⟨-, -, -, -, z, -⟩ := proper_cons h
  rw [lookup]
  split
  · rename_i e
    rw [← e.1, ← e.2, z, add_zero]
  · rw [zero_add]

/-- The counts of flats as a sum of powers. -/
theorem ev_saturate (n L : ℕ) (T : List (ℕ × ℕ × ℕ)) (h : proper L T = true) :
    (ev (n+1) 0 (saturate L T) : ℚ) = L * ∑ a ∈ Finset.Icc 1 (n+1), ∑ q ∈ Finset.Icc 1 (2^n),
      (Nat.stirlingSecond (n+1) a : ℚ) * ((lookup T a q : ℚ) / (q-1)!) := by
  induction T with
  | nil => simp [saturate, ev, lookup]
  | cons t T ih =>
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := proper_cons h
    have split : ∀ a q, (Nat.stirlingSecond (n+1) a : ℚ) * ((lookup (t::T) a q : ℚ) / (q-1)!) =
        (if a = t.1 ∧ q = t.2.1 then (Nat.stirlingSecond (n+1) t.1 : ℚ) * (t.2.2 / (t.2.1-1)!) else 0) +
          (Nat.stirlingSecond (n+1) a : ℚ) * ((lookup T a q : ℚ) / (q-1)!) := by
      intro a q
      rw [lookup_cons h]
      by_cases e : t.1 = a ∧ t.2.1 = q
      · rw [ite_eq_left e, ite_eq_left ⟨e.1.symm, e.2.symm⟩, ← e.1, ← e.2]
        push_cast; ring
      · rw [ite_eq_right e, ite_eq_right fun g => e ⟨g.1.symm, g.2.symm⟩]
        push_cast; ring
    have one : ∑ a ∈ Finset.Icc 1 (n+1), ∑ q ∈ Finset.Icc 1 (2^n),
        (if a = t.1 ∧ q = t.2.1 then (Nat.stirlingSecond (n+1) t.1 : ℚ) * (t.2.2 / (t.2.1-1)!) else 0) =
        (Nat.stirlingSecond (n+1) t.1 : ℚ) * (t.2.2 / (t.2.1-1)!) := by
      by_cases le : t.1 ≤ n+1
      · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show t.1-1 ≤ n by omega)
        rw [Finset.sum_eq_single_of_mem t.1 (Finset.mem_Icc.mpr ⟨h1, le⟩),
          Finset.sum_eq_single_of_mem t.2.1 (Finset.mem_Icc.mpr ⟨h2, by omega⟩), ite_eq_left ⟨rfl, rfl⟩]
        · exact fun q _ ne => ite_eq_right fun g => ne g.2
        · exact fun a _ ne => Finset.sum_eq_zero fun q _ => ite_eq_right fun g => ne g.1
      · rw [Nat.stirlingSecond_eq_zero_of_lt (not_le.mp le)]
        simp
    simp only [split, Finset.sum_add_distrib]
    rw [one, mul_add, ← ih h6, saturate, ev_add, ev_scale, onto_ev, onto_eq, Int.cast_add]
    congr 1
    obtain ⟨k, hk⟩ := h4
    have f1 : ((t.2.1-1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have pos : 0 < (t.2.1-1)! * t.1 ! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hk' : (L : ℚ) * t.2.2 = (t.2.1-1)! * t.1 ! * k := by exact_mod_cast hk
    rw [hk, Nat.mul_div_cancel_left _ pos]
    push_cast
    field_simp
    linear_combination -(Nat.stirlingSecond (n+1) t.1 : ℚ) * hk'

end SignProjection.Spanning.Tables.Terms
