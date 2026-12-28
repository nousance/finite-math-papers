module

public import Review.ProductQuotaProof.Balanced

@[expose] public section

/-! # An optimal word is close to one with few runs

From `m = 4096` on. The letters of an optimal word are fixed up to the place where the letter
`false` has occurred `m / 100` times. Later letters `true` are moved to the end. -/

noncomputable section
namespace SignProjection.Quota

open Real

/-! ## Arithmetic -/

theorem log_twelve {m : ℕ} (hm : 4096 ≤ m) : 12 ≤ Nat.log 2 m :=
  (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by simpa using hm)

/-- `(h+2)^2 / 2 ≤ (338/4096) m` for the window `h`. -/
theorem window_square {m : ℕ} (hm : 4096 ≤ m) : 2048 * (window m + 2)^2 ≤ 338 * m := by
  have key : ∀ k, 12 ≤ k → 2048 * (2*k + 2)^2 ≤ 338 * 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ 2 k]; nlinarith
  exact (key _ (log_twelve hm)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))

theorem window_lower {m : ℕ} (hm : 4096 ≤ m) : 24 ≤ window m := by
  have := log_twelve hm; rw [window]; omega

/-- `m 2^(-L)` is small. -/
theorem prefix_pow {m : ℕ} (hm : 4096 ≤ m) : 1000 * m ≤ 2^(m/100) := by
  have key : ∀ k, 40 ≤ k → 100000 * (k+1) ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have := key (m/100) (by omega)
  omega

theorem window_prefix {m : ℕ} (hm : 4096 ≤ m) : window m + 1 ≤ m/100 := by
  have h := window_square hm
  have h' := window_lower hm
  have : 100 * (window m + 1) ≤ m := by nlinarith
  omega

/-- The number of letters `false` is at most `0.51 m`. -/
theorem few_isolated {m s : ℕ} (hm : 4096 ≤ m) (h : m * 2^(2*s) ≤ 4 * (m+1)^2 * 2^m) :
    100 * s ≤ 51 * m := by
  by_contra! c
  obtain ⟨k, hk⟩ : ∃ k, 2*s = m + k := ⟨2*s - m, by omega⟩
  have k1 : m < 50 * k := by omega
  have key : ∀ k, 82 ≤ k → 4 * (50*k + 3) < 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have p := key k (by omega)
  rw [hk, pow_add] at h
  have h' : m * 2^k ≤ 4 * (m+1)^2 := by
    refine Nat.le_of_mul_le_mul_right (c := 2^m) ?_ (by positivity)
    calc _ = m * (2^m * 2^k) := by ring
      _ ≤ _ := h
  have : m * (4 * (m+3)) < m * 2^k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  nlinarith

/-- For three letters `true` or more the product is too small. -/
theorem two_early {m h j s : ℕ} (hm : 4096 ≤ m) (hh : h = window m) (jh : j ≤ h)
    (sm : 100 * s ≤ 51 * m)
    (AB : (m : ℝ)/4 ≤ (2 + h + s / 2^j) * (1 + j/2 + 2/m)) : j ≤ 2 := by
  by_contra! c
  have mp : (4096 : ℝ) ≤ m := by exact_mod_cast hm
  have small : ∀ j, 3 ≤ j → 8 * (2 + j) ≤ 5 * 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j _ ih => rw [pow_succ]; omega
  have k : 8 * (2 + (j : ℝ)) ≤ 5 * 2^j := by exact_mod_cast small j c
  have jp : (0 : ℝ) < 2^j := by positivity
  have sn : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have sm' : 100 * (s : ℝ) ≤ 51 * m := by exact_mod_cast sm
  have w : 2048 * ((h : ℝ) + 2)^2 ≤ 338 * m := by rw [hh]; exact_mod_cast window_square hm
  have jh' : (j : ℝ) ≤ h := by exact_mod_cast jh
  have t : (s : ℝ) / 2^j * (1 + j/2) ≤ 5/16 * s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ jp]
    nlinarith
  have tn : (0 : ℝ) ≤ 2/m := by positivity
  have t1 : (2 : ℝ)/m ≤ 1/2048 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have u : (s : ℝ) / 2^j * (2/m) ≤ 2 := by
    have : (s : ℝ) / 2^j ≤ m := (div_le_self sn (one_le_pow₀ (by norm_num))).trans (by linarith)
    calc _ ≤ (m : ℝ) * (2/m) := mul_le_mul_of_nonneg_right this tn
      _ = 2 := by field_simp
  have v : (2 + (h : ℝ)) * (1 + j/2) ≤ (h+2)^2/2 := by nlinarith
  have hs : (h : ℝ) + 2 ≤ m := by nlinarith
  have v' : (2 + (h : ℝ)) * (2/m) ≤ 2 := by
    calc _ ≤ (m : ℝ) * (2/m) := mul_le_mul_of_nonneg_right (by linarith) tn
      _ = 2 := by field_simp
  nlinarith

/-! ## Cutting the word -/

/-- The prefix up to the `n`-th letter `false`. -/
theorem cut_word {n : ℕ} (w : List Bool) (h : n + 1 ≤ w.count false) :
    ∃ p q, w = p ++ false :: q ∧ p.count false = n := by
  induction w generalizing n with
  | nil => simp at h
  | cons x w ih =>
    cases x
    · cases n with
      | zero => exact ⟨[], w, rfl, rfl⟩
      | succ n =>
        obtain ⟨p, q, rfl, e⟩ := ih (n := n) (by simpa using h)
        exact ⟨false :: p, q, rfl, by simp [e]⟩
    · obtain ⟨p, q, rfl, e⟩ := ih (n := n) (by simpa using h)
      exact ⟨true :: p, q, rfl, by simp [e]⟩

theorem no_true {w : List Bool} (h : w.count true = 0) : w = List.replicate (w.count false) false := by
  have l := count_add w
  rw [List.eq_replicate_iff]
  refine ⟨by omega, fun b hb => ?_⟩
  cases b
  · rfl
  · exact absurd hb (List.count_eq_zero.1 h)

theorem one_true {w : List Bool} (h : w.count true = 1) :
    ∃ t ≤ w.count false, w = List.replicate t false ++ true ::
      List.replicate (w.count false - t) false := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    cases x
    · obtain ⟨t, ht, e⟩ := ih (by simpa using h)
      refine ⟨t+1, by simpa using ht, ?_⟩
      rw [List.replicate_succ, List.cons_append]
      conv_lhs => rw [e]
      simp
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have := no_true (w := w) (by simpa using h)
      conv_lhs => rw [this]
      simp

/-- Moving the later letters `true` to the end. -/
theorem move (q : List Bool) (p : ℕ × ℕ) :
    (run q p).1 ≤ (run (List.replicate (q.count false) false ++
      List.replicate (q.count true) true) p).1 ∧
    (run q p).2 ≤ (run (List.replicate (q.count false) false ++
      List.replicate (q.count true) true) p).2 + 2^(q.count false) * q.count true ∧
    2^(q.count false) * p.2 ≤ (run (List.replicate (q.count false) false ++
      List.replicate (q.count true) true) p).2 := by
  rw [run_append, run_isolated, run_universal]
  refine ⟨fst_le q p, (snd_le q p).trans ?_, by simp only; omega⟩
  simp only
  rw [mul_add]; omega

/-! ## The list -/

/-- The words on the list, for the number `s` of isolated vertices. -/
inductive Listed (m s : ℕ) : List Bool → Prop
  | two : Listed m s (List.replicate s false ++ List.replicate (m-s) true)
  | one (t : ℕ) (pos : 1 ≤ t) (le : t ≤ s) : Listed m s (List.replicate t false ++ true ::
      (List.replicate (s-t) false ++ List.replicate (m-s-1) true))
  | twice : Listed m s (false :: true :: true ::
      (List.replicate (s-1) false ++ List.replicate (m-s-2) true))

theorem isolated_append (a b : ℕ) (l : List Bool) : List.replicate a false ++
    (List.replicate b false ++ l) = List.replicate (a+b) false ++ l := by
  rw [← List.append_assoc, List.replicate_append_replicate]

end SignProjection.Quota
