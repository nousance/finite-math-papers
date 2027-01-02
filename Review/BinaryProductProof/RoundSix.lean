module

public import Review.BinaryProductProof.RoundApart
public import Review.BinaryProductProof.RoundSplit
public import Review.BinaryProductProof.SpanningMajority

@[expose] public section

/-! # Rank six: the two leading terms decide the sign next to the crossing -/

namespace SignProjection.Round

open Spanning Spanning.Tables

/-- The first argument at which a test holds. -/
theorem find_gap {test : ℕ → Bool} (h : ∃ g, test g = true) :
    ∃ G, test G = true ∧ (G = 0 ∨ ¬ test (G-1) = true) ∧ ∀ g, test g = true → G ≤ g := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_, fun g hg => Nat.find_min' h hg⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with e | pos
  · exact Or.inl e
  · exact Or.inr (Nat.find_min h (by omega))

theorem lookup_none {l : List (ℕ × ℕ × ℕ)} {m : ℕ} (h : (l.all fun e => Nat.blt e.2.1 m) = true) :
    lookup l m = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at h
    rw [lookup, ite_eq_right (show ¬ (e.1 ≤ m ∧ m ≤ e.2.1) by omega), ih h.2]

/-- The sign of the margin from a separation of the leading terms. The error has the two
transposed terms and a part with products at most 162. -/
theorem marginSix {m g : ℕ} {δ : ℝ} (hδ : δ ≤ 1)
    (hs : 2 * (10^10 * (27/28 : ℝ)^m) + (10/17)^g < δ) :
    ((1+δ) * Q6 m g ≤ P6 m g → 0 < D matrix5 m g) ∧
      ((1+δ) * P6 m g ≤ Q6 m g → D matrix5 m g < 0) := by
  obtain ⟨R, hR, hD⟩ := split5 m g
  have hR' : |(R : ℝ)| ≤ 2 * 10^11 * (162^m * 24^g) := by exact_mod_cast hR
  have hD' : ((D matrix5 m g : ℤ) : ℝ) = 20 * (168^m * 24^g) - 6 * (170^m * 17^g) -
      6 * (170^m * 10^g) + 20 * (168^m * 7^g) + R := by exact_mod_cast hD
  have hη : (0 : ℝ) ≤ 10^10 * (27/28)^m := by positivity
  have hκ : (0 : ℝ) ≤ (10/17)^g := by positivity
  have hP := P6_pos m g
  have hQ := Q6_pos m g
  have e1 : (2 * 10^11 * (162^m * 24^g) : ℝ) = 10^10 * (27/28)^m * P6 m g := by
    have : (162 : ℝ)^m = (27/28)^m * 168^m := by rw [← mul_pow]; norm_num
    rw [P6, this]; ring
  have e2 : (6 * (170^m * 10^g) : ℝ) = (10/17)^g * Q6 m g := by
    have : (10 : ℝ)^g = (10/17)^g * 17^g := by rw [← mul_pow]; norm_num
    rw [Q6, this]; ring
  have e3 : (20 * (168^m * 7^g) : ℝ) ≤ (10/17)^g * P6 m g := by
    have a : (7 : ℝ)^g = (7/24)^g * 24^g := by rw [← mul_pow]; norm_num
    have b : (7/24 : ℝ)^g ≤ (10/17)^g := pow_le_pow_left₀ (by norm_num) (by norm_num) g
    have c := mul_le_mul_of_nonneg_right b hP.le
    rw [P6] at c ⊢
    rw [a]
    linarith
  have e4 : (0 : ℝ) ≤ 20 * (168^m * 7^g) := by positivity
  have eP : (20 * (168^m * 24^g) : ℝ) = P6 m g := by rw [P6]; ring
  have eQ : (6 * (170^m * 17^g) : ℝ) = Q6 m g := by rw [Q6]; ring
  rw [e1] at hR'
  obtain ⟨r1, r2⟩ := abs_le.mp hR'
  generalize (10^10 * (27/28 : ℝ)^m) = η at *
  generalize ((10/17 : ℝ)^g) = κ at *
  constructor
  · intro h
    have h1 : (1 - η) * ((1+δ) * Q6 m g) ≤ (1 - η) * P6 m g :=
      mul_le_mul_of_nonneg_left h (by linarith)
    have h2 : δ * (η * Q6 m g) ≤ 1 * (η * Q6 m g) :=
      mul_le_mul_of_nonneg_right hδ (mul_nonneg hη hQ.le)
    have h3 := mul_pos (show 0 < δ - 2*η - κ by linarith) hQ
    have : (0 : ℝ) < D matrix5 m g := by
      rw [hD', eP, eQ, e2]
      linarith
    exact_mod_cast this
  · intro h
    have h3 := mul_pos (show 0 < δ - η - κ by linarith) hP
    have h4 := mul_nonneg hκ hQ.le
    have : ((D matrix5 m g : ℤ) : ℝ) < 0 := by
      rw [hD', eP, eQ, e2]
      linarith
    exact_mod_cast this

theorem before6_iff (m g : ℕ) : before 85 84 10 3 24 17 m g = true ↔ Q6 m g < P6 m g := by
  have a : 168^m = 2^m * 84^m := by rw [← Nat.mul_pow]
  have b : 170^m = 2^m * 85^m := by rw [← Nat.mul_pow]
  have e1 : 6 * 170^m * 17^g = (2 * 2^m) * (85^m * (3 * 17^g)) := by rw [b]; ring
  have e2 : 20 * 168^m * 24^g = (2 * 2^m) * (84^m * (10 * 24^g)) := by rw [a]; ring
  have c : Q6 m g < P6 m g ↔ 6 * 170^m * 17^g < 20 * 168^m * 24^g := by
    rw [P6, Q6, ← Nat.cast_lt (α := ℝ)]; push_cast; rfl
  rw [c, e1, e2, Nat.mul_lt_mul_left (by positivity), before, Nat.blt_eq]

theorem before6_self (m : ℕ) : before 85 84 10 3 24 17 m m = true := by
  rw [before, Nat.blt_eq]
  calc 85^m * (3 * 17^m) = 3 * 1445^m := by rw [show 1445 = 85 * 17 from rfl, Nat.mul_pow]; ring
    _ ≤ 3 * 2016^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) m)
    _ < 10 * 2016^m := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 84^m * (10 * 24^m) := by rw [show 2016 = 84 * 24 from rfl, Nat.mul_pow]; ring

/-- Far below the crossing. -/
theorem nb6 {m g : ℕ} (h : 32 * g + 110 ≤ m) : before 85 84 10 3 24 17 m g = false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have tail : ∀ k, 10 * 84^(110+k) ≤ 3 * 85^(110+k) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [← add_assoc, pow_succ, pow_succ]
      calc 10 * (84^(110+k) * 84) = 84 * (10 * 84^(110+k)) := by ring
        _ ≤ 84 * (3 * 85^(110+k)) := Nat.mul_le_mul_left _ ih
        _ ≤ 85 * (3 * 85^(110+k)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 3 * (85^(110+k) * 85) := by ring
  have e1 : 84^(32*g+110+k) * (10 * 24^g) = (84^32*24)^g * (10 * 84^(110+k)) := by
    rw [mul_pow, ← pow_mul, add_assoc, pow_add]; ring
  have e2 : 85^(32*g+110+k) * (3 * 17^g) = (85^32*17)^g * (3 * 85^(110+k)) := by
    rw [mul_pow, ← pow_mul, add_assoc, pow_add]; ring
  rw [Bool.eq_false_iff, ne_eq, before, Nat.blt_eq, not_lt, e1, e2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) g) (tail k)

/-- The statement that the two signs next to the crossing are as the leading terms say. -/
def Decided (A : List (List ℤ)) (test : ℕ → ℕ → Bool) (m : ℕ) : Prop :=
  ∃ G, test m G = true ∧ (G = 0 ∨ ¬ test m (G-1) = true) ∧ 0 < D A m G ∧ (G = 0 ∨ D A m (G-1) < 0)

theorem signs6 {m : ℕ} (hm : 4000 ≤ m) {δ : ℝ} (hδ : δ ≤ 1)
    (hsep : ∀ g, g ≤ m → Sep (P6 m g) (Q6 m g) δ)
    (hs : ∀ g, 121 ≤ g → m < 32 * (g+1) + 110 → 2 * (10^10 * (27/28 : ℝ)^m) + (10/17)^g < δ) :
    Decided matrix5 (before 85 84 10 3 24 17) m := by
  obtain ⟨G, hG, hG', hmin⟩ := find_gap ⟨m, before6_self m⟩
  have Gm : G ≤ m := hmin m (before6_self m)
  have big : m < 32 * G + 110 := by
    by_contra no
    rw [nb6 (not_lt.mp no)] at hG
    exact Bool.false_ne_true hG
  have pre : ¬ before 85 84 10 3 24 17 m (G-1) = true := hG'.resolve_left (by omega)
  refine ⟨G, hG, hG', ?_, Or.inr ?_⟩
  · exact (marginSix hδ (hs G (by omega) (by omega))).1 ((hsep G Gm).2.1 ((before6_iff m G).mp hG))
  · have lt : P6 m (G-1) < Q6 m (G-1) :=
      lt_of_le_of_ne (not_lt.mp fun h => pre ((before6_iff m (G-1)).mpr h)) (hsep (G-1) (by omega)).1
    exact (marginSix hδ (hs (G-1) (by omega) (by omega))).2 ((hsep (G-1) (by omega)).2.2 lt)

/-- From the two signs to every gap. -/
theorem exact_of_signs6 (h5 : ∀ i j, basics 5 i j = entry table5 i j) {m : ℕ} (h1 : 7 ≤ m)
    (w : Decided matrix5 (before 85 84 10 3 24 17) m) (g : ℕ) :
    (1/2 < share 6 m g ↔ rounded (crossing 85 84 10 3 24 17 m) ≤ g) ∧ share 6 m g ≠ 1/2 := by
  obtain ⟨G, t, t', s, s'⟩ := w
  have lt := fun g => crossing_lt (a := 85) (b := 84) (p := 10) (q := 3) (c := 24) (d := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m g
  rw [rounded_eq ((lt G).mpr t) (t'.imp id fun n h => n ((lt _).mp h))]
  obtain ⟨p, n⟩ := rising5.exact h1 s s' g
  exact ⟨(sign5 h5 h1 g).1.trans p, (sign5 h5 h1 g).2.1 n⟩

/-- A power of a fraction below one is small. The kernel compares the integers. -/
theorem pow_small {a b c n : ℕ} (hb : 0 < b) (hc : 0 < c) (h : a^n * c ≤ b^n) :
    ((a : ℝ)/b)^n ≤ 1/c := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- The error terms for sides from 4000 on. -/
theorem small6 {m g : ℕ} (hm : 4000 ≤ m) (hg : 121 ≤ g) :
    2 * (10^10 * (27/28 : ℝ)^m) + (10/17)^g < 1/10^24 := by
  have a : (27/28 : ℝ)^m ≤ (27/28)^4000 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have b : (10/17 : ℝ)^g ≤ (10/17)^121 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
  have a' := pow_small (a := 27) (b := 28) (c := 10^60) (n := 4000) (by norm_num) (by norm_num)
    (by decide +kernel)
  have b' := pow_small (a := 10) (b := 17) (c := 10^27) (n := 121) (by norm_num) (by norm_num)
    (by decide +kernel)
  push_cast at a' b'
  have c : 2 * (10^10 * (1/10^60 : ℝ)) + 1/10^27 < 1/10^24 := by norm_num
  generalize (27/28 : ℝ)^4000 = x at a a'
  generalize (10/17 : ℝ)^121 = y at b b'
  linarith

end SignProjection.Round
