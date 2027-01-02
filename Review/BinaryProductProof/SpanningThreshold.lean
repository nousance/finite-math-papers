module

public import Review.BinaryProductProof.SpanningLists
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! # One change of sign in the gap

`D m g` is the margin for an `m × (m+g)` matrix. For `g ≥ 1` it more than multiplies by a
fixed factor when `g` grows by one, so it changes sign at most once. -/

namespace SignProjection.Spanning.Tables

/-- The margin. -/
def D (A : List (List ℤ)) (m g : ℕ) : ℤ := ev2 m (m+g) 0 A

theorem value_D (A : List (List ℤ)) (m g : ℕ) : value m g (terms 0 A) = D A m g := value_terms m g 0 A

theorem ev_D (A : List (List ℤ)) (m g : ℕ) : ev (m+g) 0 (atm m 0 A) = D A m g := ev_atm m (m+g) 0 A

/-- Growth for one small `m`: directly for `g < 4`, then by the last base `J`. -/
def smallGrowth (A : List (List ℤ)) (β J m : ℕ) : Bool :=
  check J J 0 (m+4) (grow β (rowTerms 1 0 (atm m 0 A))) &&
    (List.range 3).all fun i => decide (β * ev (m+(i+1)) 0 (atm m 0 A) < ev (m+(i+2)) 0 (atm m 0 A))

def ranged (a k : ℕ) (f : ℕ → Bool) : Bool := (List.range k).all fun i => f (a+i)

theorem ranged_sound {a k : ℕ} {f : ℕ → Bool} (h : ranged a k f = true) {m : ℕ} (h1 : a ≤ m)
    (h2 : m < a+k) : f m = true := by
  rw [ranged, List.all_eq_true] at h
  have := h (m-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' h1] at this

theorem growth {A : List (List ℤ)} {β P J lo k : ℕ}
    (large : check P J (lo+k) 1 (grow β (terms 0 A)) = true)
    (few : ranged lo k (smallGrowth A β J) = true) {m g : ℕ} (hm : lo ≤ m) (hg : 1 ≤ g) :
    β * D A m g < D A m (g+1) := by
  by_cases h : lo+k ≤ m
  · have := check_sound large h hg
    rw [value_grow, value_D, value_D] at this
    exact sub_pos.mp this
  · have s := ranged_sound few hm (by omega)
    rw [smallGrowth, Bool.and_eq_true, List.all_eq_true] at s
    by_cases h4 : 4 ≤ g
    · have := check_sound s.1 (le_refl 0) (show m+4 ≤ m+g by omega)
      rw [value_grow, value_rowTerms, value_rowTerms, zero_add, zero_add, pow_zero, Nat.cast_one,
        one_mul, one_mul, add_assoc, ev_D, ev_D] at this
      exact sub_pos.mp this
    · have := s.2 (g-1) (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq, show g-1+1 = g by omega, show g-1+2 = g+1 by omega, ev_D, ev_D] at this
      exact this

def startCheck (A : List (List ℤ)) (m : ℕ) : Bool :=
  decide (ev (m+0) 0 (atm m 0 A) < 0) || decide (0 < ev (m+1) 0 (atm m 0 A))

theorem start {A : List (List ℤ)} {Q lo k : ℕ}
    (large : check Q 1 (lo+k) 0 (along (-1) 0 0 (terms 0 A)) = true)
    (few : ranged lo k (startCheck A) = true) {m : ℕ} (hm : lo ≤ m) (h : 0 ≤ D A m 0) : 0 < D A m 1 := by
  by_cases h' : lo+k ≤ m
  · have := check_sound large h' (le_refl 0)
    rw [value_along, zero_mul, zero_add, value_D] at this
    linarith
  · have s := ranged_sound few hm (by omega)
    rw [startCheck, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, ev_D, ev_D] at s
    exact s.resolve_left (not_lt.mpr h)

theorem later {A : List (List ℤ)} {Q lo k : ℕ}
    (large : check Q 1 (lo+k) 0 (along 1 1 0 (terms 0 A)) = true)
    (few : ranged lo k (fun m => decide (0 < ev (m+m) 0 (atm m 0 A))) = true) {m : ℕ} (hm : lo ≤ m) :
    0 < D A m m := by
  by_cases h' : lo+k ≤ m
  · have := check_sound large h' (le_refl 0)
    rw [value_along, one_mul, one_mul, add_zero, value_D] at this
    exact this
  · have s := ranged_sound few hm (by omega)
    rwa [decide_eq_true_eq, ev_D] at s

/-- The conclusions of the three kinds of checks. -/
structure Rising (D : ℕ → ℕ → ℤ) (lo β : ℕ) : Prop where
  grow : ∀ {m g}, lo ≤ m → 1 ≤ g → β * D m g < D m (g+1)
  zero : ∀ {m}, lo ≤ m → 0 ≤ D m 0 → 0 < D m 1
  some : ∀ {m}, lo ≤ m → 0 < D m m

variable {E : ℕ → ℕ → ℤ} {lo β m G : ℕ}

theorem Rising.next (h : Rising E lo β) (hm : lo ≤ m) {g : ℕ} (nn : 0 ≤ E m g) : 0 < E m (g+1) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h.zero hm nn
  · exact lt_of_le_of_lt (mul_nonneg (Int.natCast_nonneg β) nn) (h.grow hm hg)

theorem Rising.after (h : Rising E lo β) (hm : lo ≤ m) {g : ℕ} (nn : 0 ≤ E m g) {g' : ℕ}
    (lt : g < g') : 0 < E m g' := by
  induction g', lt using Nat.le_induction with
  | base => exact h.next hm nn
  | succ g' _ ih => exact h.next hm ih.le

/-- The sign is negative, then possibly zero once, then positive. -/
theorem Rising.threshold (h : Rising E lo β) (hm : lo ≤ m) :
    ∃ G, (∀ g, 0 < E m g ↔ G ≤ g) ∧ ∀ g, g+1 < G → E m g < 0 := by
  classical
  have ex : ∃ g, 0 < E m g := ⟨m, h.some hm⟩
  refine ⟨Nat.find ex, fun g => ⟨fun p => Nat.find_min' ex p, fun le => ?_⟩, fun g lt => ?_⟩
  · rcases le.eq_or_lt with e | lt
    · rw [← e]; exact Nat.find_spec ex
    · exact h.after hm (Nat.find_spec ex).le lt
  · by_contra nn
    exact Nat.find_min ex lt (h.next hm (not_lt.mp nn))

/-- Two adjacent signs decide every gap. -/
theorem Rising.exact (h : Rising E lo β) (hm : lo ≤ m) (pos : 0 < E m G) (neg : G = 0 ∨ E m (G-1) < 0)
    (g : ℕ) : (0 < E m g ↔ G ≤ g) ∧ E m g ≠ 0 := by
  have below : ∀ g, g < G → E m g < 0 := by
    intro g lt
    have neg := neg.resolve_left (by omega)
    by_contra nn
    rcases (show g ≤ G-1 by omega).eq_or_lt with e | lt'
    · rw [e] at nn; exact nn neg
    · exact absurd (h.after hm (not_lt.mp nn) lt') (not_lt.mpr neg.le)
  have above : ∀ g, G ≤ g → 0 < E m g := by
    intro g le
    rcases le.eq_or_lt with e | lt
    · rw [← e]; exact pos
    · exact h.after hm pos.le lt
  rcases lt_or_ge g G with lt | ge
  · have := below g lt
    exact ⟨⟨fun p => absurd p (not_lt.mpr this.le), fun le => absurd le (not_le.mpr lt)⟩, this.ne⟩
  · have := above g ge
    exact ⟨⟨fun _ => ge, fun _ => this⟩, this.ne'⟩

/-! ## The rounded logarithm -/

/-- The first gap beyond `x`, not below zero. -/
noncomputable def rounded (x : ℝ) : ℕ := (⌊x⌋+1).toNat

/-- `(m log(a/b) - log(p/q)) / log(c/d)`. -/
noncomputable def crossing (a b p q c d m : ℕ) : ℝ :=
  (m * Real.log (a/b) - Real.log (p/q)) / Real.log (c/d)

def before (a b p q c d m g : ℕ) : Bool := Nat.blt (a^m * (q * d^g)) (b^m * (p * c^g))

theorem crossing_lt {a b p q c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hc : d < c) (m g : ℕ) : crossing a b p q c d m < g ↔ before a b p q c d m g = true := by
  have a' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have b' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have p' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have q' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have d' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have c' : (0 : ℝ) < c := Nat.cast_pos.mpr (hd.trans hc)
  have C : 0 < Real.log (c/d) := Real.log_pos ((one_lt_div d').mpr (Nat.cast_lt.mpr hc))
  have e : (g * Real.log (c/d) + Real.log (p/q)) = Real.log ((c/d)^g * (p/q)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [crossing, div_lt_iff₀ C, sub_lt_iff_lt_add, e, ← Real.log_pow,
    Real.log_lt_log_iff (by positivity) (by positivity), before, Nat.blt_eq, div_pow, div_pow, div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [show (a : ℝ)^m * (d^g * q) = a^m * (q * d^g) by ring, show (c : ℝ)^g * p * b^m = b^m * (p * c^g) by ring]

theorem rounded_eq {x : ℝ} {G : ℕ} (h : x < G) (h' : G = 0 ∨ ¬ x < (G-1 : ℕ)) : rounded x = G := by
  rw [rounded]
  rcases h' with rfl | h'
  · have : ⌊x⌋ < 0 := Int.floor_lt.mpr (by simpa using h)
    omega
  · rcases Nat.eq_zero_or_pos G with rfl | pos
    · have : ⌊x⌋ < 0 := Int.floor_lt.mpr (by simpa using h)
      omega
    · have : ⌊x⌋ = (G : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        have e : ((G-1 : ℕ) : ℝ) = (G : ℝ) - 1 := by rw [Nat.cast_sub pos, Nat.cast_one]
        rw [e] at h'
        push_cast
        exact ⟨not_lt.mp h', by linarith⟩
      omega

/-- The value for the interval of a list that contains `m`. -/
def lookup : List (ℕ × ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | e::l, m => if e.1 ≤ m ∧ m ≤ e.2.1 then some e.2.2 else lookup l m

def signs (row : List ℤ) (n G : ℕ) : Bool :=
  decide (0 < ev (n+G) 0 row) && (Nat.beq G 0 || decide (ev (n+(G-1)) 0 row < 0))

/-- Compare the rounded value, the exceptions and the signs for `k` successive `m`. -/
def walk (A : List (List ℤ)) (l : List (ℕ × ℕ × ℕ)) (test : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, m, g =>
    if test m g then (Nat.beq g 0 || !test m (g-1)) && signs (atm m 0 A) m ((lookup l m).getD g) &&
      walk A l test k (m+1) g
    else test m (g+1) && signs (atm m 0 A) m ((lookup l m).getD (g+1)) && walk A l test k (m+1) (g+1)

theorem walk_sound {A : List (List ℤ)} {l : List (ℕ × ℕ × ℕ)} {test : ℕ → ℕ → Bool} {k a g : ℕ}
    (h : walk A l test k a g = true) {m : ℕ} (h1 : a ≤ m) (h2 : m < a+k) :
    ∃ G, test m G = true ∧ (G = 0 ∨ ¬ test m (G-1) = true) ∧
      0 < D A m ((lookup l m).getD G) ∧
        ((lookup l m).getD G = 0 ∨ D A m ((lookup l m).getD G - 1) < 0) := by
  have sign : ∀ {m G}, signs (atm m 0 A) m G = true → 0 < D A m G ∧ (G = 0 ∨ D A m (G-1) < 0) := by
    intro m G h
    rw [signs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, ev_D, ev_D] at h
    exact ⟨h.1, h.2.imp Nat.eq_of_beq_eq_true id⟩
  induction k generalizing a g with
  | zero => omega
  | succ k ih =>
    rw [walk] at h
    split at h
    · rename_i t
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨z, s⟩, w⟩ := h
      rcases h1.eq_or_lt with rfl | lt
      · exact ⟨g, t, z.imp Nat.eq_of_beq_eq_true (by simp), sign s⟩
      · exact ih w lt (by omega)
    · rename_i t
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨z, s⟩, w⟩ := h
      rcases h1.eq_or_lt with rfl | lt
      · exact ⟨g+1, z, Or.inr (by simpa using t), sign s⟩
      · exact ih w lt (by omega)

end SignProjection.Spanning.Tables
