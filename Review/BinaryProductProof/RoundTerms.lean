module

public import Review.BinaryProductProof.SpanningThreshold

@[expose] public section

/-! # Leading terms and a bound for the rest -/

namespace SignProjection.Spanning.Tables

/-- `∑ |c| p^m j^g`. -/
def absValue (m g : ℕ) : List (ℤ × ℕ × ℕ) → ℤ
  | [] => 0
  | t::T => (t.1.natAbs : ℤ) * (t.2.1^m * t.2.2^g : ℕ) + absValue m g T

theorem abs_value_le (m g : ℕ) (T : List (ℤ × ℕ × ℕ)) : |value m g T| ≤ absValue m g T := by
  induction T with
  | nil => simp [value, absValue]
  | cons t T ih =>
    rw [value, absValue]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (Int.natCast_nonneg _)]

/-- The terms with first base at least `b`. -/
def upperTerms (b : ℕ) (T : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) := T.filter fun t => Nat.ble b t.2.1

/-- The other terms. -/
def lowerTerms (b : ℕ) (T : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) := T.filter fun t => !Nat.ble b t.2.1

theorem value_split (b m g : ℕ) (T : List (ℤ × ℕ × ℕ)) :
    value m g T = value m g (upperTerms b T) + value m g (lowerTerms b T) := by
  induction T with
  | nil => simp [upperTerms, lowerTerms, value]
  | cons t T ih =>
    by_cases h : Nat.ble b t.2.1 = true
    · have e1 : upperTerms b (t::T) = t :: upperTerms b T := by simp [upperTerms, h]
      have e2 : lowerTerms b (t::T) = lowerTerms b T := by simp [lowerTerms, h]
      rw [e1, e2, value, value, ih]; ring
    · have e1 : upperTerms b (t::T) = upperTerms b T := by simp [upperTerms, h]
      have e2 : lowerTerms b (t::T) = t :: lowerTerms b T := by simp [lowerTerms, h]
      rw [e1, e2, value, value, ih]; ring

/-- Both bases are bounded. -/
def dominated (P J : ℕ) : List (ℤ × ℕ × ℕ) → Bool
  | [] => true
  | t::T => Nat.ble t.2.1 P && Nat.ble t.2.2 J && dominated P J T

def absSum : List (ℤ × ℕ × ℕ) → ℕ
  | [] => 0
  | t::T => t.1.natAbs + absSum T

theorem absValue_le {P J : ℕ} {T : List (ℤ × ℕ × ℕ)} (h : dominated P J T = true) (m g : ℕ) :
    absValue m g T ≤ ((absSum T * (P^m * J^g) : ℕ) : ℤ) := by
  induction T with
  | nil => simp [absValue, absSum]
  | cons t T ih =>
    rw [dominated, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    have ih := ih h.2
    rw [absValue, absSum, Nat.add_mul, Nat.cast_add]
    refine add_le_add ?_ ih
    rw [← Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left h.1.1 m) (Nat.pow_le_pow_left h.1.2 g))

/-- Put `s h + k` for the first exponent and `h + 1` for the second, with absolute values and
the factor `-N`. -/
def tilt (N s : ℕ) (T : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  T.map fun t => (-((N * t.1.natAbs * t.2.2 : ℕ) : ℤ), t.2.1^s * t.2.2, t.2.1)

theorem value_tilt (N s h k : ℕ) (T : List (ℤ × ℕ × ℕ)) :
    value h k (tilt N s T) = -(N : ℤ) * absValue (s*h+k) (h+1) T := by
  induction T with
  | nil => simp [tilt, value, absValue]
  | cons t T ih =>
    change -((N * t.1.natAbs * t.2.2 : ℕ) : ℤ) * (((t.2.1^s * t.2.2)^h * t.2.1^k : ℕ) : ℤ) +
      value h k (tilt N s T) = _
    rw [ih, absValue]
    push_cast
    rw [mul_pow, ← pow_mul, pow_add, pow_succ]
    ring

/-- One term with bases `(P, J)` outweighs `N` times the absolute sum of the list wherever the
first exponent is at least `s` times the second, less one, plus `k₀`. -/
theorem tilt_sound {N c P J s h₀ k₀ : ℕ} {T : List (ℤ × ℕ × ℕ)}
    (hc : check (P^s*J) P h₀ k₀ ((((c * J : ℕ) : ℤ), P^s*J, P) :: tilt N s T) = true) {m g : ℕ}
    (hg : h₀+1 ≤ g) (hm : s*(g-1) + k₀ ≤ m) :
    (N : ℤ) * absValue m g T < ((c * (P^m * J^g) : ℕ) : ℤ) := by
  obtain ⟨h, rfl⟩ : ∃ h, g = h+1 := ⟨g-1, by omega⟩
  rw [Nat.add_sub_cancel] at hm
  obtain ⟨k, hk, rfl⟩ : ∃ k, k₀ ≤ k ∧ m = s*h+k :=
    ⟨m - s*h, Nat.le_sub_of_add_le' hm, (Nat.add_sub_cancel' (le_trans (Nat.le_add_right _ _) hm)).symm⟩
  have pos := check_sound hc (show h₀ ≤ h by omega) hk
  rw [value, value_tilt] at pos
  have e : (((c * J : ℕ) : ℤ)) * (((P^s*J)^h * P^k : ℕ) : ℤ) = ((c * (P^(s*h+k) * J^(h+1)) : ℕ) : ℤ) := by
    push_cast
    rw [mul_pow, ← pow_mul, pow_add, pow_succ]
    ring
  rw [e] at pos
  linarith

/-! ## A walk along the crossing with two tests for the signs -/

/-- For `k` successive `m` from the given one: `g` or `g+1` is the first gap that passes `test`,
`up` holds there and `down` holds one gap earlier. -/
def stride (test up down : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, m, g =>
    if test m g then (Nat.beq g 0 || !test m (g-1)) && up m g && (Nat.beq g 0 || down m (g-1)) &&
      stride test up down k (m+1) g
    else test m (g+1) && up m (g+1) && down m g && stride test up down k (m+1) (g+1)

theorem stride_sound {test up down : ℕ → ℕ → Bool} {k a g : ℕ}
    (h : stride test up down k a g = true) {m : ℕ} (h1 : a ≤ m) (h2 : m < a+k) :
    ∃ G, test m G = true ∧ (G = 0 ∨ ¬ test m (G-1) = true) ∧ up m G = true ∧
      (G = 0 ∨ down m (G-1) = true) := by
  induction k generalizing a g with
  | zero => omega
  | succ k ih =>
    rw [stride] at h
    split at h
    · rename_i t
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨z, u⟩, d⟩, w⟩ := h
      rcases h1.eq_or_lt with rfl | lt
      · exact ⟨g, t, z.imp Nat.eq_of_beq_eq_true (by simp), u, d.imp Nat.eq_of_beq_eq_true id⟩
      · exact ih w lt (by omega)
    · rename_i t
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨z, u⟩, d⟩, w⟩ := h
      rcases h1.eq_or_lt with rfl | lt
      · exact ⟨g+1, z, Or.inr (by simpa using t), u, Or.inr (by simpa using d)⟩
      · exact ih w lt (by omega)

end SignProjection.Spanning.Tables
