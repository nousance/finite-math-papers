module

public import Review.ProductProfileProof.Strip

@[expose] public section

/-! # All strips -/

noncomputable section
namespace SignProjection.Profile

open Set SignProjection.Front SignProjection.Support SignProjection.Quota

variable {d t : ℕ}

/-! ## The sum of the leading terms -/

/-- The leading term for the strip with number `t`. -/
def term (d t : ℕ) : ℝ := strip t (d-t) (Nat.clog 2 t)

/-- The main term, as a function of `l`. -/
def shape (l : ℝ) : ℝ :=
  3/8 + (1 - 2*l)^2 / (24*l) * if l ≤ 1/2 then 7*l - 2 else 4 - 5*l

theorem clog_facts (h : 1 ≤ t) : t ≤ 2^(Nat.clog 2 t) ∧ 2^(Nat.clog 2 t) < 2*t := by
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  rcases Nat.lt_or_ge 1 t with two | one
  · have := Nat.pow_pred_clog_lt_self 2 two
    have p : 0 < Nat.clog 2 t := Nat.clog_pos (by norm_num) two
    have e : 2^(Nat.clog 2 t) = 2 * 2^(Nat.clog 2 t).pred := by
      rw [← pow_succ']; congr 1; simp only [Nat.pred_eq_sub_one]; omega
    omega
  · obtain rfl : t = 1 := by omega
    simp

theorem clog_of {e : ℕ} (h1 : 2^e < t) (h2 : t ≤ 2^(e+1)) : Nat.clog 2 t = e+1 := by
  apply le_antisymm (Nat.clog_le_of_le_pow h2)
  by_contra lt
  have := Nat.le_pow_clog (b := 2) (by norm_num) t
  have := this.trans (Nat.pow_le_pow_right (by norm_num) (by omega : Nat.clog 2 t ≤ e))
  omega

theorem term_small {e : ℕ} (h1 : t ≤ 2^e) (h2 : t + 2^e ≤ d) : term d t = (d - t) / 2 := by
  have p : 2^(Nat.clog 2 t) ≤ d - t :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.clog_le_of_le_pow h1)).trans (by omega)
  have p : (2 : ℝ)^(Nat.clog 2 t) ≤ ((d - t : ℕ) : ℝ) := by exact_mod_cast p
  have pos : (0 : ℝ) < 2^(Nat.clog 2 t) := by positivity
  rw [term, strip, max_eq_left p, max_eq_left (by linarith), Nat.cast_sub (by omega)]
  ring

theorem term_large {e : ℕ} (h1 : 2^e ≤ t) (h2 : d ≤ t + 2^e) : term d t = t / 2 := by
  have pos : (0 : ℝ) < 2^(Nat.clog 2 t) := by positivity
  rcases Nat.eq_or_lt_of_le h1 with rfl | lt
  · have c : Nat.clog 2 (2^e) = e := Nat.clog_pow 2 e (by norm_num)
    have q : ((d - 2^e : ℕ) : ℝ) ≤ 2^e := by exact_mod_cast (by omega : d - 2^e ≤ 2^e)
    rw [term, strip, c, max_eq_right q]
    push_cast
    rw [div_self (by positivity)]; ring
  · have big : 2^(e+1) ≤ 2^(Nat.clog 2 t) := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      by_contra le
      have := Nat.le_pow_clog (b := 2) (by norm_num) t
      have := this.trans (Nat.pow_le_pow_right (by norm_num) (by omega : Nat.clog 2 t ≤ e))
      omega
    have big : 2 * ((d - t : ℕ) : ℝ) ≤ 2^(Nat.clog 2 t) := by
      rw [pow_succ] at big
      exact_mod_cast (by omega : 2 * (d-t) ≤ 2^(Nat.clog 2 t))
    have n : (0 : ℝ) ≤ ((d-t : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [term, strip, max_eq_right (by linarith), max_eq_right (by linarith)]
    field_simp; ring

theorem term_middle {e : ℕ} (h1 : t < 2^e) (h2 : d ≤ t + 2^e) (h3 : 3 * 2^e ≤ 2 * d) (h : t ≤ d) :
    term d t = d - 2^e/2 - t * (d - t) / 2^e := by
  rcases Nat.eq_or_lt_of_le h2 with eq | h2
  · rw [term_small h1.le eq.ge]
    have : (d : ℝ) = t + 2^e := by exact_mod_cast eq
    rw [this]; field_simp; ring
  have epos : e ≠ 0 := by rintro rfl; simp at *; omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero epos
  have p2 : 2^(n+1) = 2 * 2^n := pow_succ' 2 n
  simp only [Nat.succ_eq_add_one] at *
  have c : Nat.clog 2 t = n+1 := clog_of (by omega) h1.le
  have q1 : ((d - t : ℕ) : ℝ) ≤ 2^(n+1) := by exact_mod_cast (by omega : d - t ≤ 2^(n+1))
  have q2 : (2 : ℝ)^(n+1) / 2 ≤ ((d - t : ℕ) : ℝ) := by
    rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
    exact_mod_cast (by omega : 2^n ≤ d - t)
  rw [term, strip, c, max_eq_right q1, max_eq_left q2, Nat.cast_sub h]
  field_simp; ring

theorem term_middle' {e : ℕ} (h1 : 2^e ≤ t) (h2 : t + 2^e < d) (h3 : d < 3 * 2^e) :
    term d t = d - 2^e - t * (d - t) / (2 * 2^e) := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1
  · rw [term_small le_rfl h2.le]
    push_cast; field_simp; ring
  have p2 : 2^(e+1) = 2 * 2^e := pow_succ' 2 e
  have c : Nat.clog 2 t = e+1 := clog_of h1 (by omega)
  have q1 : ((d - t : ℕ) : ℝ) ≤ 2^(e+1) := by exact_mod_cast (by omega : d - t ≤ 2^(e+1))
  have q2 : (2 : ℝ)^(e+1) / 2 ≤ ((d - t : ℕ) : ℝ) := by
    rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
    exact_mod_cast (by omega : 2^e ≤ d - t)
  rw [term, strip, c, max_eq_right q1, max_eq_left q2, Nat.cast_sub (by omega), pow_succ]
  field_simp; ring

/-- The sum of the values of a quadratic polynomial. -/
def quad (a b c n : ℝ) : ℝ := a * n + b * (n * (n-1) / 2) + c * (n * (n-1) * (2*n-1) / 6)

theorem quad_sum (a b c : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, (a + b * t + c * (t : ℝ)^2) = quad a b c n := by
  induction n with
  | zero => simp [quad]
  | succ n ih => rw [Finset.sum_range_succ, ih, quad, quad]; push_cast; ring

theorem three_parts {A B : ℕ} (h1 : A ≤ B) (h2 : B ≤ d) {a b c : ℝ}
    (l : ∀ t < A, term d t = (d - t) / 2) (r : ∀ t, B ≤ t → t < d → term d t = t / 2)
    (m : ∀ t, A ≤ t → t < B → term d t = a + b * t + c * (t : ℝ)^2) :
    ∑ t ∈ Finset.range d, term d t = quad (d/2) (-1/2) 0 A + (quad a b c B - quad a b c A) +
      (quad 0 (1/2) 0 d - quad 0 (1/2) 0 B) := by
  rw [← Finset.sum_range_add_sum_Ico _ h2, ← Finset.sum_range_add_sum_Ico _ h1]
  congr 1
  · congr 1
    · rw [← quad_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [l t (Finset.mem_range.1 ht)]; ring
    · rw [← quad_sum, ← quad_sum, ← Finset.sum_Ico_eq_sub _ h1]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
      exact m t h1 h2
  · rw [← quad_sum, ← quad_sum, ← Finset.sum_Ico_eq_sub _ h2]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
    rw [r t h1 h2]; ring

/-- The sum of the leading terms. -/
theorem term_sum {e : ℕ} (h1 : d < 3 * 2^e) (h2 : 3 * 2^e ≤ 2 * d) :
    |∑ t ∈ Finset.range d, term d t - d^2 * shape (2^e / d)| ≤ 1 := by
  have pos : 0 < 2^e := by positivity
  have d0 : 0 < d := by omega
  have dp : (0 : ℝ) < d := by exact_mod_cast d0
  have Qp : (0 : ℝ) < 2^e := by positivity
  have r1 : (d : ℝ) < 3 * 2^e := by exact_mod_cast h1
  have r2 : (0 : ℝ) < d / 2^e := by positivity
  have r3 : (d : ℝ) / 2^e ≤ 3 := by rw [div_le_iff₀ Qp]; linarith
  rcases Nat.lt_or_ge (2 * 2^e) d with c | c
  · have half : (2 : ℝ)^e / d ≤ 1/2 := by
      rw [div_le_iff₀ dp]
      have : (2 : ℝ) * 2^e < d := by exact_mod_cast c
      linarith
    have s := three_parts (d := d) (A := 2^e) (B := d - 2^e) (a := d - 2^e) (b := -d / (2 * 2^e))
      (c := 1 / (2 * 2^e)) (by omega) (by omega)
      (fun t ht => term_small ht.le (by omega)) (fun t h3 h4 => term_large (e := e) (by omega) (by omega))
      (fun t h3 h4 => by rw [term_middle' h3 (by omega) h1]; field_simp; ring)
    have key : ∑ t ∈ Finset.range d, term d t - d^2 * shape (2^e / d) = -1/6 + d / 2^e / 12 := by
      rw [s, shape, if_pos half, Nat.cast_sub (by omega)]
      push_cast
      unfold quad
      field_simp; ring
    rw [key, abs_le]; constructor <;> linarith
  · have s := three_parts (d := d) (A := d - 2^e) (B := 2^e) (a := d - 2^e/2) (b := -d / 2^e)
      (c := 1 / 2^e) (by omega) (by omega)
      (fun t ht => term_small (e := e) (by omega) (by omega))
      (fun t h3 h4 => term_large h3 (by omega))
      (fun t h3 h4 => by rw [term_middle h4 (by omega) h2 (by omega)]; field_simp; ring)
    have value : d^2 * shape (2^e / d) =
        3 * d^2 / 8 + (d - 2 * 2^e)^2 * (4 * d - 5 * 2^e) / (24 * 2^e) := by
      unfold shape
      split_ifs with half
      · have eq : (d : ℝ) = 2 * 2^e := by
          rw [div_le_iff₀ dp] at half
          have : (d : ℝ) ≤ 2 * 2^e := by exact_mod_cast c
          linarith
        rw [eq]; field_simp; ring
      · field_simp
    have key : ∑ t ∈ Finset.range d, term d t - d^2 * shape (2^e / d) = 1/3 - d / 2^e / 6 := by
      rw [s, value, Nat.cast_sub (by omega)]
      push_cast
      unfold quad
      field_simp; ring
    rw [key, abs_le]; constructor <;> linarith

/-! ## The sum of the heights -/

theorem dyadic (f : ℕ → ℝ) (n : ℕ) : ∑ a ∈ Finset.Ioc 1 (2^n), f a =
    ∑ t ∈ Finset.range n, ∑ a ∈ Finset.Ioc (2^(n-t-1)) (2^(n-t)), f a := by
  have h : ∑ a ∈ Finset.Ioc 1 (2^n), f a =
      ∑ t ∈ Finset.range n, ∑ a ∈ Finset.Ioc (2^t) (2^(t+1)), f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, ← sum_split f Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))]
  rw [h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.1 ht
  rw [show n - 1 - t = n - t - 1 by omega, show n - t - 1 + 1 = n - t by omega]

/-- The sum over the strip with number `t`. -/
def part (d t : ℕ) : ℝ := ∑ a ∈ Finset.Ioc (2^(d-t-1)) (2^(d-t)), (bound d a : ℝ)

theorem part_crude (ht : t < d) : |part d t - 2^d * term d t| ≤ 2^d * (3 * d) := by
  have e : 2^(d-t) = 2 * 2^(d-t-1) := by rw [← pow_succ']; congr 1; omega
  have ed : (2 : ℝ)^d = 2^(d-t-1) * 2 * 2^t := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have p0 : 0 ≤ part d t := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have p1 : part d t ≤ 2^d * (d+1) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * ((d : ℝ)+1) * 2^t) fun a ha => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 ha
      exact_mod_cast crude (j := d-t) (by omega) (by omega) h1 h2
    · rw [Nat.card_Ioc, nsmul_eq_mul, show 2^(d-t) - 2^(d-t-1) = 2^(d-t-1) by omega, ed]
      push_cast
      apply le_of_eq; ring
  have t0 : 0 ≤ term d t ∧ term d t ≤ d := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · rw [term_small (e := 0) (by norm_num) (by simp; omega)]
      push_cast; constructor <;> linarith
    obtain ⟨c1, c2⟩ := clog_facts pos
    have c1 : (t : ℝ) ≤ 2^(Nat.clog 2 t) := by exact_mod_cast c1
    have c2 : (2 : ℝ)^(Nat.clog 2 t) ≤ 2 * t := by exact_mod_cast c2.le
    have pp : (0 : ℝ) < 2^(Nat.clog 2 t) := by positivity
    have td : (t : ℝ) ≤ d := by exact_mod_cast ht.le
    have jd : ((d-t : ℕ) : ℝ) ≤ 2 * d := by exact_mod_cast (by omega : d - t ≤ 2 * d)
    have q1 : 0 ≤ (t : ℝ) / 2^(Nat.clog 2 t) - 1/2 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) pp]; linarith
    have q2 : 0 ≤ 1 - (t : ℝ) / 2^(Nat.clog 2 t) := by
      rw [sub_nonneg, div_le_one pp]; exact c1
    rw [term, strip]
    constructor
    · have m1 : 0 ≤ max ((d-t : ℕ) : ℝ) (2^(Nat.clog 2 t)) := le_max_of_le_right pp.le
      have m2 : 0 ≤ max ((d-t : ℕ) : ℝ) (2^(Nat.clog 2 t) / 2) := le_max_of_le_right (half_pos pp).le
      positivity
    · have m1 : max ((d-t : ℕ) : ℝ) (2^(Nat.clog 2 t)) ≤ 2 * d := max_le jd (by linarith)
      have m2 : max ((d-t : ℕ) : ℝ) (2^(Nat.clog 2 t) / 2) ≤ 2 * d := max_le jd (by linarith)
      have := mul_le_mul_of_nonneg_left m1 q1
      have := mul_le_mul_of_nonneg_left m2 q2
      linarith
  have D : (0 : ℝ) < 2^d := by positivity
  have u1 := mul_le_mul_of_nonneg_left t0.2 D.le
  have u2 := mul_nonneg D.le t0.1
  have u3 : (2 : ℝ)^d * 1 ≤ 2^d * d := mul_le_mul_of_nonneg_left d1 D.le
  rw [abs_le]; constructor <;> linarith

/-- The size of the rank. -/
structure Big (d : ℕ) : Prop where
  large : Large d
  small : slack d ≤ 1/2

theorem part_close (big : Big d) (h1 : 4 * Nat.log 2 d + 16 ≤ t) (h2 : t + (4 * Nat.log 2 d + 16) ≤ d) :
    |part d t - 2^d * term d t| ≤ 2^d * (417 * (Nat.log 2 d + 1)) := by
  set n := Nat.log 2 d with hn
  have dn : d < 2^(n+1) := Nat.lt_pow_succ_log_self (by norm_num) d
  obtain ⟨c1, c2⟩ := clog_facts (t := t) (by omega)
  have pn : Nat.clog 2 t ≤ n + 1 := Nat.clog_le_of_le_pow (by omega)
  have mid : Middle d t (d-t) (Nat.clog 2 t) := by
    refine ⟨big.large, big.small, by omega, c1, c2, Nat.clog_pos (by norm_num) (by omega), by omega,
      dn.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)), ?_, by omega⟩
    calc d * (d+1) ≤ 2^(n+1) * 2^(n+1) := Nat.mul_le_mul dn.le dn
      _ = 2^(n+1+(n+1)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have low := strip_low mid.sum mid.low mid.high mid.one mid.room
  have high := strip_high mid
  have e : slack d * d = 80 * ((n : ℝ) + 1) := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [slack, div_mul_cancel₀ _ this, window, ← hn]; push_cast; ring
  rw [e] at high
  have pn : ((Nat.clog 2 t : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast pn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have D : (0 : ℝ) < 2^d := by positivity
  have : (2 : ℝ)^d * (strip t (d-t) (Nat.clog 2 t) + (5 * (80 * ((n : ℝ)+1)) + 3 * (Nat.clog 2 t : ℕ) + 14)) ≤
      2^d * (term d t + 417 * (n + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ D.le
    rw [term]; linarith
  have high := high.trans this
  have z : (0 : ℝ) ≤ 2^d * (417 * ((n : ℝ)+1)) := by positivity
  change 2^d * term d t ≤ part d t at low
  change part d t ≤ _ at high
  rw [abs_le]
  constructor <;> linarith

/-- The number of positions, up to an error with one logarithm. -/
theorem positions_close (big : Big d) {e : ℕ} (h1 : d < 3 * 2^e) (h2 : 3 * 2^e ≤ 2 * d) :
    |(({p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2}.ncard : ℕ) : ℝ) - d^2 * 2^d * shape (2^e / d)| ≤
      (2 : ℝ)^d * (540 * (d : ℝ) * ((Nat.log 2 d : ℕ) + 1)) := by
  have d1 : 1 ≤ d := by have : 0 < 2^e := by positivity
                        omega
  have near := positions_near d1
  rw [dyadic] at near
  set n := Nat.log 2 d with hn
  set c := 4 * n + 16 with hc
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have r1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
  have D : (0 : ℝ) < 2^d := by positivity
  have each : ∀ t ∈ Finset.range d, |part d t - 2^d * term d t| ≤
      2^d * (417 * (n + 1)) + if t < c ∨ d < t + c then (2^d * (3 * d) : ℝ) else 0 := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    have z : (0 : ℝ) ≤ 2^d * (417 * ((n : ℝ)+1)) := by positivity
    split_ifs with k
    · have := part_crude ht; linarith
    · push Not at k
      have := part_close big k.1 k.2
      linarith
  have few : (((Finset.range d).filter fun t => t < c ∨ d < t + c).card : ℝ) ≤ 40 * (n + 1) := by
    have sub : ((Finset.range d).filter fun t => t < c ∨ d < t + c) ⊆
        Finset.range c ∪ Finset.Ico (d+1-c) d := by
      intro t ht
      obtain ⟨h, k⟩ := Finset.mem_filter.1 ht
      have h := Finset.mem_range.1 h
      rcases k with k | k
      · exact Finset.mem_union_left _ (Finset.mem_range.2 k)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, h⟩)
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range, Nat.card_Ico] at this
    exact_mod_cast (by omega : ((Finset.range d).filter fun t => t < c ∨ d < t + c).card ≤ 40 * (n+1))
  have all : |∑ t ∈ Finset.range d, part d t - 2^d * ∑ t ∈ Finset.range d, term d t| ≤
      2^d * (537 * d * (n+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum each).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right few (show (0 : ℝ) ≤ 2^d * (3 * d) by positivity)
    refine (add_le_add_right this _).trans (le_of_eq ?_)
    ring
  have main := term_sum h1 h2
  have main : |2^d * ∑ t ∈ Finset.range d, term d t - d^2 * 2^d * shape (2^e / d)| ≤ 2^d := by
    rw [show 2^d * ∑ t ∈ Finset.range d, term d t - (d : ℝ)^2 * 2^d * shape (2^e / d) =
      2^d * (∑ t ∈ Finset.range d, term d t - d^2 * shape (2^e / d)) by ring, abs_mul,
      abs_of_pos D]
    exact (mul_le_mul_of_nonneg_left main D.le).trans_eq (mul_one _)
  change |_ - ∑ t ∈ Finset.range d, part d t| ≤ _ at near
  have last : (2 : ℝ) * d * 2^d + 2^d * (537 * d * (n+1)) + 2^d ≤ 2^d * (540 * d * (n+1)) := by
    have : (2 : ℝ) * d + 537 * d * (n+1) + 1 ≤ 540 * d * (n+1) := by nlinarith
    have := mul_le_mul_of_nonneg_left this D.le
    linarith
  rw [abs_le] at *
  constructor <;> linarith [near.1, near.2, all.1, all.2, main.1, main.2]

end SignProjection.Profile
