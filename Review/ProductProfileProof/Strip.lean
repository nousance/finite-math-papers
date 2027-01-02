module

public import Review.ProductProfileProof.Heights
public import Review.ProductQuotaProof.Balanced

@[expose] public section

/-! # One dyadic strip -/

noncomputable section
namespace SignProjection.Profile

open Set SignProjection.Front SignProjection.Support SignProjection.Quota

variable {d t j p a : ℕ}

/-- The leading term of the sum over a strip, divided by `2^d`. -/
def strip (t j p : ℕ) : ℝ :=
  (t / 2^p - 1/2) * max (j : ℝ) (2^p) + (1 - t / 2^p) * max (j : ℝ) (2^p / 2)

theorem sum_split {M m N : ℕ} (f : ℕ → ℝ) (h1 : M ≤ m) (h2 : m ≤ N) :
    ∑ a ∈ Finset.Ioc M N, f a = ∑ a ∈ Finset.Ioc M m, f a + ∑ a ∈ Finset.Ioc m N, f a := by
  rw [← Finset.sum_union, Finset.Ioc_union_Ioc_eq_Ioc h1 h2]
  exact Finset.disjoint_left.2 fun x h1 h2 => by
    have := (Finset.mem_Ioc.1 h1).2; have := (Finset.mem_Ioc.1 h2).1; omega

/-- A sum of two constants over the two parts of the strip. -/
theorem base_sum (hd : j + t = d) (h1 : t ≤ 2^p) (h2 : 2^p < 2*t) (h4 : p + 1 ≤ j) :
    ∑ a ∈ Finset.Ioc (2^(j-1)) (2^j), (2 : ℝ)^t *
      (if a ≤ 2 * t * 2^(j-p-1) then max (j : ℝ) (2^p) else max (j : ℝ) (2^p/2)) =
      2^d * strip t j p := by
  obtain ⟨n, rfl⟩ : ∃ n, j = p + 1 + n := ⟨j - (p+1), by omega⟩
  have e1 : p + 1 + n - p - 1 = n := by omega
  have e2 : p + 1 + n - 1 = p + n := by omega
  rw [e1, e2]
  have m1 : 2^(p+n) ≤ 2 * t * 2^n := by rw [pow_add]; exact Nat.mul_le_mul_right _ h2.le
  have m2 : 2 * t * 2^n ≤ 2^(p+1+n) := by
    rw [pow_add, pow_succ]; exact Nat.mul_le_mul_right _ (by omega)
  rw [sum_split _ m1 m2]
  have s1 : ∑ a ∈ Finset.Ioc (2^(p+n)) (2 * t * 2^n), (2 : ℝ)^t *
      (if a ≤ 2 * t * 2^n then max ((p+1+n : ℕ) : ℝ) (2^p) else max ((p+1+n : ℕ) : ℝ) (2^p/2)) =
      ((2 * t * 2^n : ℝ) - 2^(p+n)) * (2^t * max ((p+1+n : ℕ) : ℝ) (2^p)) := by
    rw [Finset.sum_congr rfl (g := fun _ => (2 : ℝ)^t * max ((p+1+n : ℕ) : ℝ) (2^p))
      fun a ha => by rw [if_pos (Finset.mem_Ioc.1 ha).2]]
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub m1]
    push_cast; ring
  have s2 : ∑ a ∈ Finset.Ioc (2 * t * 2^n) (2^(p+1+n)), (2 : ℝ)^t *
      (if a ≤ 2 * t * 2^n then max ((p+1+n : ℕ) : ℝ) (2^p) else max ((p+1+n : ℕ) : ℝ) (2^p/2)) =
      ((2 : ℝ)^(p+1+n) - 2 * t * 2^n) * (2^t * max ((p+1+n : ℕ) : ℝ) (2^p/2)) := by
    rw [Finset.sum_congr rfl (g := fun _ => (2 : ℝ)^t * max ((p+1+n : ℕ) : ℝ) (2^p/2))
      fun a ha => by rw [if_neg (not_le.2 (Finset.mem_Ioc.1 ha).1)]]
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub m2]
    push_cast; ring
  rw [s1, s2, strip, ← hd]
  have : (2 : ℝ)^p ≠ 0 := by positivity
  field_simp
  ring

/-- The lower bound. -/
theorem strip_low (hd : j + t = d) (h1 : t ≤ 2^p) (h2 : 2^p < 2*t) (h3 : 1 ≤ p) (h4 : p + 1 ≤ j) :
    2^d * strip t j p ≤ ∑ a ∈ Finset.Ioc (2^(j-1)) (2^j), (bound d a : ℝ) := by
  rw [← base_sum hd h1 h2 h4]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha := (Finset.mem_Ioc.1 ha).2
  have two (x : ℕ) : 2 * 2^x = 2^(x+1) := (pow_succ' 2 x).symm
  have b1 : j * 2^t ≤ bound d a := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.le_succ j)) ?_
    have := low_second (d := d) (k := j) (by omega) ha
    rwa [show d - j = t by omega] at this
  have b1 : (2 : ℝ)^t * j ≤ bound d a := by rw [mul_comm]; exact_mod_cast b1
  have b3 : (2 : ℝ)^t * (2^p/2) ≤ bound d a := by
    have : 2^(t+(p-1)) ≤ bound d a := by
      refine low_first (by omega) (ha.trans ?_)
      rw [show d - (t+(p-1)) = (j - p) + 1 by omega, show 2^j = 2^(p-1) * 2^(j-p+1) by
        rw [← pow_add]; congr 1; omega]
      refine Nat.mul_le_mul_right _ ?_
      have : 2^p = 2 * 2^(p-1) := by rw [two]; congr 1; omega
      omega
    have e : (2 : ℝ)^t * (2^p/2) = 2^(t+(p-1)) := by
      rw [pow_add, show (2 : ℝ)^p = 2^(p-1) * 2 by rw [← pow_succ]; congr 1; omega]; ring
    rw [e]; exact_mod_cast this
  split_ifs with k
  · rw [mul_max_of_nonneg _ _ (by positivity)]
    refine max_le b1 ?_
    have : 2^(t+p) ≤ bound d a := by
      refine low_first (by omega) (k.trans ?_)
      rw [show d - (t+p) = (j-p-1) + 1 by omega, ← two]
      calc 2 * t * 2^(j-p-1) = t * (2 * 2^(j-p-1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [← pow_add]; exact_mod_cast this
  · rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le b1 b3

/-- A sum over the few places between two numbers. -/
theorem few (s : Finset ℕ) (M : ℕ) {X W c : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ W) (h : X - M ≤ W) :
    ∑ a ∈ s, (if M < a ∧ (a : ℝ) ≤ X then c else 0) ≤ W * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have sub : s.filter (fun a => M < a ∧ (a : ℝ) ≤ X) ⊆ Finset.Ioc M ⌊X⌋₊ := by
    intro a ha
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_Ioc.2 ⟨h1, Nat.le_floor h2⟩
  have c1 : ((s.filter (fun a => M < a ∧ (a : ℝ) ≤ X)).card : ℝ) ≤ ((⌊X⌋₊ - M : ℕ) : ℝ) := by
    have := Finset.card_le_card sub
    rw [Nat.card_Ioc] at this
    exact_mod_cast this
  refine c1.trans ?_
  rcases le_total M ⌊X⌋₊ with le | le
  · rw [Nat.cast_sub le]
    rcases Nat.eq_zero_or_pos ⌊X⌋₊ with z | pos
    · rw [z]; have : (0:ℝ) ≤ M := Nat.cast_nonneg _; push_cast; linarith
    · have := Nat.floor_le (Nat.pos_of_floor_pos pos).le
      linarith
  · rw [Nat.sub_eq_zero_of_le le]; simpa using h0

/-- What a middle strip needs. -/
structure Middle (d t j p : ℕ) : Prop where
  large : Large d
  small : slack d ≤ 1/2
  sum : j + t = d
  low : t ≤ 2^p
  high : 2^p < 2*t
  one : 1 ≤ p
  room : p + 1 ≤ j
  right : d ≤ 2^t
  left : d * (d+1) ≤ 2^j
  wide : 4 * (p+3) ≤ t

theorem crude (hd : j + t = d) (j1 : 1 ≤ j) (h1 : 2^(j-1) < a) (h2 : a ≤ 2^j) :
    bound d a ≤ 2 * (d+1) * 2^t := by
  have h := bound_mul (h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ d)))
  have e : 2^d = 2^(j-1) * (2 * 2^t) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have : 2^(j-1) * bound d a ≤ 2^(j-1) * (2 * (d+1) * 2^t) := by
    calc _ ≤ a * bound d a := Nat.mul_le_mul_right _ h1.le
      _ ≤ _ := h
      _ = _ := by rw [e]; ring
  exact Nat.le_of_mul_le_mul_left this (by positivity)

/-- The upper bound at one place. -/
theorem place_high (m : Middle d t j p) (h1 : 2^(j-1) < a) (h2 : a ≤ 2^j) : (bound d a : ℝ) ≤
    (2 : ℝ)^t * (if a ≤ 2 * t * 2^(j-p-1) then max (j : ℝ) (2^p) else max (j : ℝ) (2^p/2)) +
    2^t * (4 * (slack d * d) + 2) +
    (if 2^(j-1) < a ∧ (a : ℝ) ≤ (1 + slack d) * (2^(j-1) + d) then (2 * (d+1) * 2^t : ℝ) else 0) +
    (if 2 * t * 2^(j-p-1) < a ∧ (a : ℝ) ≤ (1 + slack d) * ((t+p+1) * (2 * 2^(j-p-1))) then
      2^t * 2^p / 2 else 0) +
    (if 2^(j-1) < a ∧ (a : ℝ) ≤ (1 + slack d) * ((t+p+2) * 2^(j-p-1)) then
      2 * (2^t * 2^p) else 0) := by
  have hd := m.sum
  have s0 := slack_nonneg d
  have s1 := m.small
  have j1 : 1 ≤ j := by have := m.room; omega
  have cr : (bound d a : ℝ) ≤ 2 * (d+1) * 2^t := by exact_mod_cast crude hd j1 h1 h2
  have two := bound_two m.large (h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ d)))
  have dT : (d : ℝ) ≤ 2^t := by exact_mod_cast m.right
  have Pd : (2 : ℝ)^p ≤ 2 * d := by
    have := m.high
    exact_mod_cast (by omega : 2^p ≤ 2*d)
  have tP : (t : ℝ) ≤ 2^p := by exact_mod_cast m.low
  have wide : 4 * ((p : ℝ)+3) ≤ t := by exact_mod_cast m.wide
  have h1' : (2 : ℝ)^(j-1) < a := by exact_mod_cast h1
  have eJ : (2 : ℝ)^(j-1) = 2^p * 2^(j-p-1) := by
    rw [← pow_add]; congr 1; have := m.room; omega
  -- names for the terms
  set ε := slack d with hε
  set T : ℝ := 2^t with hT
  set P : ℝ := 2^p with hP
  set J : ℝ := 2^(j-p-1) with hJ
  set β : ℝ := ((bound d a : ℕ) : ℝ) with hβ
  have T1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have Jp : 0 < J := by positivity
  have Pp : 0 < P := by positivity
  have dn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have εT : 0 ≤ ε * T := by positivity
  have n1 : (0 : ℝ) ≤ if 2^(j-1) < a ∧ (a : ℝ) ≤ (1 + ε) * (2^(j-1) + d) then 2 * (d+1) * T
    else 0 := by split_ifs <;> positivity
  have n2 : (0 : ℝ) ≤ if 2 * t * 2^(j-p-1) < a ∧ (a : ℝ) ≤ (1 + ε) * ((t+p+1) * (2 * J)) then
    T * P / 2 else 0 := by split_ifs <;> positivity
  have n3 : (0 : ℝ) ≤ if 2^(j-1) < a ∧ (a : ℝ) ≤ (1 + ε) * ((t+p+2) * J) then
    2 * (T * P) else 0 := by split_ifs <;> positivity
  have base1 : T * j ≤ T * (if a ≤ 2 * t * 2^(j-p-1) then max (j : ℝ) P else max (j : ℝ) (P/2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    split_ifs <;> exact le_max_left _ _
  have base2 : T * (P/2) ≤
      T * (if a ≤ 2 * t * 2^(j-p-1) then max (j : ℝ) P else max (j : ℝ) (P/2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    split_ifs
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_max_right _ _
  have s4 : 0 ≤ T * (4 * (ε * d) + 2) := by positivity
  have eTd : ε * T * P ≤ 2 * (ε * T * d) := by nlinarith
  have eT : ε * T ≤ T / 2 := by nlinarith
  have eTd0 : 0 ≤ ε * T * d := by positivity
  have anti {q q' : ℕ} (h : q ≤ q') (hq : q' ≤ d) :
      ((q' : ℝ) + 1) * 2^(d-q') ≤ (q+1) * 2^(d-q) := by
    have := first_antitone h hq
    simp only [twoRun] at this
    exact_mod_cast this
  obtain ⟨q, hq, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := two
  · -- `β` is close to a power of two
    have pw {s : ℕ} (h : q ≤ t + s) : (2 : ℝ)^q ≤ T * 2^s := by
      rw [hT, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) h
    have up {x : ℝ} (h : (2 : ℝ)^q ≤ x) : β ≤ x + ε * x + T + ε * T := by
      calc β ≤ (1 + ε) * (2^q + d) := hb
        _ ≤ (1 + ε) * (x + T) := mul_le_mul_of_nonneg_left (add_le_add h dT) (by linarith)
        _ = _ := by ring
    rcases Nat.lt_or_ge q (t+p) with c | c
    · have h : (2 : ℝ)^q ≤ T * (P/2) := by
        have := pw (s := p-1) (by have := m.one; omega)
        have e : P = 2^(p-1) * 2 := by rw [hP, ← pow_succ]; congr 1; have := m.one; omega
        rw [e]; linarith
      have := up h
      have e : ε * (T * (P/2)) = ε * T * P / 2 := by ring
      rw [e] at this
      have e : T * (4 * (ε * d) + 2) = 4 * (ε * T * d) + 2 * T := by ring
      linarith
    rcases Nat.eq_or_lt_of_le c with c | c
    · have h := up (pw (s := p) c.symm.le)
      rw [← hP, show ε * (T * P) = ε * T * P by ring] at h
      have e : T * (4 * (ε * d) + 2) = 4 * (ε * T * d) + 2 * T := by ring
      by_cases k : a ≤ 2 * t * 2^(j-p-1)
      · rw [if_pos k]
        have : T * P ≤ T * max (j : ℝ) P := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
        linarith
      · have k2 : (2 * t * 2^(j-p-1) < a ∧ (a : ℝ) ≤ (1 + ε) * ((t+p+1) * (2 * J))) := by
          refine ⟨not_le.1 k, ha.trans_eq ?_⟩
          rw [← c, show d - (t+p) = (j-p-1) + 1 by have := m.room; omega, pow_succ]
          push_cast; ring
        rw [if_pos k2]
        linarith
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt c) with c' | c'
    · have h := up (pw (s := p+1) (by omega))
      rw [pow_succ, ← hP, show ε * (T * (P * 2)) = 2 * (ε * T * P) by ring] at h
      have e : T * (4 * (ε * d) + 2) = 4 * (ε * T * d) + 2 * T := by ring
      have k2 : (2^(j-1) < a ∧ (a : ℝ) ≤ (1 + ε) * ((t+p+2) * J)) := by
        refine ⟨h1, ha.trans_eq ?_⟩
        rw [← c', show d - (t+p).succ = j-p-1 by have := m.room; omega]
        push_cast; ring
      rw [if_pos k2]
      have tj : 0 ≤ T * j := by positivity
      linarith
    · exfalso
      have low := anti (q := t+p+2) c' hq
      have e : (2 : ℝ)^(d-(t+p+2)) = J / 2 := by
        rw [hJ, show j-p-1 = d-(t+p+2) + 1 by omega, pow_succ]; ring
      rw [e] at low
      push_cast at low
      have := ha.trans (mul_le_mul_of_nonneg_left low (by linarith))
      rw [eJ] at h1'
      have lt := h1'.trans_le this
      have lt : P * J < ((1 + ε) * (t+p+3) / 2) * J := by
        refine lt.trans_eq ?_
        ring
      have lt := lt_of_mul_lt_mul_right lt Jp.le
      have : (1 + ε) * ((t : ℝ)+p+3) ≤ (3/2) * (t+p+3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
  · rcases Nat.lt_or_ge q j with c | c
    · have k : (2^(j-1) < a ∧ (a : ℝ) ≤ (1 + ε) * (2^(j-1) + d)) := by
        refine ⟨h1, ha.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by linarith))⟩
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [if_pos k]
      have tj : 0 ≤ T * j := by positivity
      linarith
    · have low := anti c hq
      rw [show d - j = t by omega, ← hT] at low
      have h := hb.trans (mul_le_mul_of_nonneg_left low (by linarith))
      have jd : (j : ℝ) ≤ d := by exact_mod_cast (by omega : j ≤ d)
      have : ε * T * j ≤ ε * T * d := mul_le_mul_of_nonneg_left jd εT
      have e : (1 + ε) * ((j + 1) * T) = T * j + T + ε * T * j + ε * T := by ring
      have e' : T * (4 * (ε * d) + 2) = 4 * (ε * T * d) + 2 * T := by ring
      rw [e] at h
      linarith

/-- The upper bound. -/
theorem strip_high (m : Middle d t j p) :
    ∑ a ∈ Finset.Ioc (2^(j-1)) (2^j), (bound d a : ℝ) ≤
      2^d * (strip t j p + (5 * (slack d * d) + 3 * p + 14)) := by
  have hd := m.sum
  have s0 := slack_nonneg d
  have s1 := m.small
  have room := m.room
  have sum := Finset.sum_le_sum fun a (ha : a ∈ Finset.Ioc (2^(j-1)) (2^j)) =>
    place_high m (Finset.mem_Ioc.1 ha).1 (Finset.mem_Ioc.1 ha).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, base_sum hd m.low m.high m.room, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul] at sum
  have dl : (d : ℝ) * (d+1) ≤ 2^j := by exact_mod_cast m.left
  have td : (t : ℝ) ≤ d := by exact_mod_cast (by omega : t ≤ d)
  have dn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have pn : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have tP : (t : ℝ) ≤ 2^p := by exact_mod_cast m.low
  have eJ : (2 : ℝ)^(j-1) = 2^p * 2^(j-p-1) := by rw [← pow_add]; congr 1; omega
  have ej : (2 : ℝ)^j = 2 * (2^p * 2^(j-p-1)) := by rw [← eJ, ← pow_succ']; congr 1; omega
  have ed : (2 : ℝ)^d = 2 * (2^t * 2^p * 2^(j-p-1)) := by rw [← hd, pow_add, ej]; ring
  have card : ((2^j - 2^(j-1) : ℕ) : ℝ) = 2^p * 2^(j-p-1) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
    push_cast; rw [ej, eJ]; ring
  have εt : slack d * t ≤ slack d * d := mul_le_mul_of_nonneg_left td s0
  have εp : slack d * p ≤ 1/2 * p := mul_le_mul_of_nonneg_right s1 pn
  have Jp : (0 : ℝ) < 2^(j-p-1) := by positivity
  have f1 := few (Finset.Ioc (2^(j-1)) (2^j)) (2^(j-1)) (X := (1 + slack d) * (2^(j-1) + d))
    (W := slack d * 2^(j-1) + 2 * d) (c := 2 * (d+1) * 2^t) (by positivity) (by positivity) (by
      push_cast
      have : slack d * d ≤ 1/2 * d := mul_le_mul_of_nonneg_right s1 dn
      nlinarith)
  have f2 := few (Finset.Ioc (2^(j-1)) (2^j)) (2 * t * 2^(j-p-1))
    (X := (1 + slack d) * ((t+p+1) * (2 * 2^(j-p-1))))
    (W := (slack d * d + 2 * p + 2) * (2 * 2^(j-p-1))) (c := 2^t * 2^p / 2) (by positivity)
    (by positivity) (by
      push_cast
      have : (1 + slack d) * (t+p+1) - t ≤ slack d * d + 2 * p + 2 := by nlinarith
      nlinarith)
  have f3 := few (Finset.Ioc (2^(j-1)) (2^j)) (2^(j-1))
    (X := (1 + slack d) * ((t+p+2) * 2^(j-p-1)))
    (W := (slack d * d + 2 * p + 4) * 2^(j-p-1)) (c := 2 * (2^t * 2^p)) (by positivity)
    (by positivity) (by
      push_cast
      rw [eJ]
      have : (1 + slack d) * (t+p+2) - 2^p ≤ slack d * d + 2 * p + 4 := by nlinarith
      nlinarith)
  rw [card] at sum
  set ε := slack d
  set W := ε * d with hW
  have w0 : 0 ≤ W := by positivity
  -- the first error term
  have g1 : (ε * 2^(j-1) + 2 * d) * (2 * (d+1) * 2^t) ≤ 2^d * (W + 5) := by
    have e : (ε * 2^(j-1) + 2 * d) * (2 * ((d : ℝ)+1) * 2^t) =
        2^t * (2 * 2^(j-1)) * (W + ε) + 4 * 2^t * (d * (d+1)) := by rw [hW]; ring
    have e2 : (2 : ℝ)^t * (2 * 2^(j-1)) = 2^d := by rw [ed, eJ]; ring
    have e3 : (2 : ℝ)^t * 2^j = 2^d := by rw [ed, ej]; ring
    have e4 : 4 * (2 : ℝ)^t * (d * (d+1)) ≤ 4 * 2^d := by
      have := mul_le_mul_of_nonneg_left dl (show (0 : ℝ) ≤ 4 * 2^t by positivity)
      rw [← e3]
      linarith
    rw [e, e2]
    have : (2 : ℝ)^d * ε ≤ 2^d * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine sum.trans ?_
  have D : (0 : ℝ) < 2^t * 2^p * 2^(j-p-1) := by positivity
  have total : 2^d * strip t j p + 2^p * 2^(j-p-1) * (2^t * (4 * W + 2)) + 2^d * (W + 5) +
      (W + 2 * p + 2) * (2 * 2^(j-p-1)) * (2^t * 2^p / 2) +
      (W + 2 * p + 4) * 2^(j-p-1) * (2 * (2^t * 2^p)) ≤
      2^d * (strip t j p + (5 * W + 3 * p + 14)) := by
    rw [ed]
    nlinarith [mul_nonneg D.le w0, mul_nonneg D.le pn]
  linarith

end SignProjection.Profile
