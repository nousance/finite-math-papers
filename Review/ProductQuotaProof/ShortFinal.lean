module

public import Review.ProductQuotaProof.ShortProgram
public import Review.ProductQuotaProof.Words

@[expose] public section

/-! # The program and the list together -/

noncomputable section
namespace SignProjection.Quota

open Real

/-- The integer part of the centre. -/
def base (m : ℕ) : ℕ := (m + Nat.size m - 2) / 2

theorem size_log {m : ℕ} (pos : 0 < m) : Nat.size m = Nat.log 2 m + 1 := by
  refine le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) m)) ?_
  rw [Nat.succ_le_iff, Nat.lt_size]
  exact Nat.pow_log_le_self 2 pos.ne'

theorem floor_centre {m : ℕ} (hm : 1 ≤ m) : ⌊centre m⌋ = base m := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have s := size_log hm
  have l1 : ((Nat.log 2 m : ℕ) : ℝ) ≤ logb 2 m := by
    rw [le_logb_iff_rpow_le (by norm_num) mp, rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have l2 : logb 2 m < (Nat.log 2 m : ℕ) + 1 := by
    rw [logb_lt_iff_lt_rpow (by norm_num) mp]
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
    have h : (m : ℝ) < 2^(Nat.log 2 m + 1) := by exact_mod_cast this
    rw [← rpow_natCast] at h
    push_cast at h
    exact h
  have e : logb 2 ((m : ℝ)/2) = logb 2 m - 1 := by
    rw [logb_div mp.ne' (by norm_num), logb_self_eq_one (by norm_num)]
  have b1 : 2 * base m ≤ m + Nat.log 2 m - 1 := by unfold base; omega
  have b2 : m + Nat.log 2 m ≤ 2 * base m + 2 := by unfold base; omega
  have b1' : 2 * (base m : ℝ) + 1 ≤ m + (Nat.log 2 m : ℕ) := by
    have : 2 * base m + 1 ≤ m + Nat.log 2 m := by omega
    exact_mod_cast this
  have b2' : (m : ℝ) + (Nat.log 2 m : ℕ) ≤ 2 * base m + 2 := by exact_mod_cast b2
  rw [Int.floor_eq_iff, centre, e]
  push_cast
  constructor <;> linarith

theorem base_bounds {m : ℕ} (hm : 4096 ≤ m) : 2 ≤ base m ∧ base m + 3 ≤ m := by
  have s := size_log (m := m) (by omega)
  have a := log_twelve hm
  have b : Nat.log 2 m < m := Nat.log_lt_self 2 (by omega)
  have c : Nat.log 2 m < m - 8 := by
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    have := prefix_pow hm
    have h : 2^(m/100) ≤ 2^(m-8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold base
  omega

/-- The three values of `s`. -/
def Near (m s : ℕ) : Prop := s = base m - 1 ∨ s = base m ∨ s = base m + 1

theorem listed_length {m s : ℕ} (hs : 1 ≤ s) (hr : s + 2 ≤ m) {w : List Bool}
    (h : Listed m s w) : w.length = m := by
  cases h <;> simp <;> omega

theorem value_shortest {m : ℕ} (hm : 4096 ≤ m) :
    (∃ s, Near m s ∧ Listed m s (ofRuns (shortest m).value.2)) ∧
    (shortest m).value.1 = smaller (ofRuns (shortest m).value.2) ∧
    ∀ s w, Near m s → Listed m s w → smaller w ≤ (shortest m).value.1 := by
  obtain ⟨b1, b2⟩ := base_bounds hm
  let p0 := (candidate m (base m - 1)).value
  let p1 := (candidate m (base m)).value
  let p2 := (candidate m (base m + 1)).value
  let pick (p q : ℕ × List ℕ) := if q.1 ≤ p.1 then p else q
  have v : (shortest m).value = pick (pick p0 p1) p2 := by
    simp only [shortest, Cost.value_bind, value_size, value_add, value_sub, value_half,
      value_better]
    rfl
  let Good (p : ℕ × List ℕ) :=
    (∃ s, Near m s ∧ Listed m s (ofRuns p.2)) ∧ p.1 = smaller (ofRuns p.2)
  have good (s : ℕ) (hs : 1 ≤ s) (n : Near m s) : Good (candidate m s).value := by
    obtain ⟨⟨w, h1, h2, h3⟩, -⟩ := value_candidate (m := m) hs
    subst h2
    exact ⟨⟨s, n, h1⟩, h3⟩
  have gpick {p q : ℕ × List ℕ} (hp : Good p) (hq : Good q) : Good (pick p q) := by
    simp only [pick]; split_ifs <;> assumption
  have l1 (p q : ℕ × List ℕ) : p.1 ≤ (pick p q).1 := by
    simp only [pick]; split_ifs with h
    · exact le_rfl
    · exact (not_le.1 h).le
  have l2 (p q : ℕ × List ℕ) : q.1 ≤ (pick p q).1 := by
    simp only [pick]; split_ifs with h
    · exact h
    · exact le_rfl
  have g := gpick (gpick (good (base m - 1) (by omega) (Or.inl rfl))
    (good (base m) (by omega) (Or.inr (Or.inl rfl))))
    (good (base m + 1) (by omega) (Or.inr (Or.inr rfl)))
  rw [v]
  refine ⟨g.1, g.2, fun s w n h => ?_⟩
  rcases n with rfl | rfl | rfl
  · exact ((value_candidate (by omega)).2 w h).trans ((l1 p0 p1).trans (l1 _ p2))
  · exact ((value_candidate (by omega)).2 w h).trans ((l2 p0 p1).trans (l1 _ p2))
  · exact ((value_candidate (by omega)).2 w h).trans (l2 _ p2)

theorem digits_shortest {m : ℕ} (hm : 4096 ≤ m) : (shortest m).digits ≤ 2 * m := by
  obtain ⟨b1, b2⟩ := base_bounds hm
  have pw : 1000 * m ≤ 2^m := (prefix_pow hm).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _))
  have hD : (2*m+8) * 2^m < 2^(2*m) := by
    rw [two_mul m, pow_add, ← two_mul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have big : 2^m ≤ 2^(2*m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have sz : Nat.size m ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
  have d0 := digits_candidate (m := m) (s := base m - 1) (by omega) (by omega) hD
  have d1 := digits_candidate (m := m) (s := base m) (by omega) (by omega) hD
  have d2 := digits_candidate (m := m) (s := base m + 1) (by omega) (by omega) hD
  have hb : base m = (m + Nat.size m - 2) / 2 := rfl
  simp only [shortest, Cost.digits_bind, max_le_iff, digits_size, digits_add, digits_sub,
    digits_half, value_size, value_add, value_sub, value_half, value_better, digits_better,
    Nat.zero_le, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, d0, d1, d2⟩ <;> omega

/-- The estimate for the list in terms of the three values of `s`. -/
theorem short_near {m M : ℕ} (hm : 4096 ≤ m) (best : Best m M) : ∃ s w, Near m s ∧
    Listed m s w ∧ w.length = m ∧ (M : ℝ) ≤ (1 + m / 2^(m/100)) * smaller w := by
  obtain ⟨s, w, -, -, h1, h2, h3, h4, h5⟩ := short_words hm best
  refine ⟨s, w, ?_, h3, h4, h5⟩
  have f := floor_centre (m := m) (by omega)
  have a : (s : ℤ) ≤ ⌊centre m⌋ + 1 := by
    have : (s : ℤ) - 1 ≤ ⌊centre m⌋ := by rw [Int.le_floor]; push_cast; linarith
    omega
  have b : ⌊centre m⌋ < (s : ℤ) + 2 := by
    rw [Int.floor_lt]; push_cast; linarith
  rw [f] at a b
  obtain ⟨b1, -⟩ := base_bounds hm
  unfold Near
  omega

theorem log_size {m : ℕ} (hm : 4096 ≤ m) : (Nat.size m : ℝ) ≤ 2 * log m ∧ 1 ≤ log m := by
  have mp : (4096 : ℝ) ≤ m := by exact_mod_cast hm
  have one : 1 ≤ log m := by
    rw [le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_d9
    linarith
  have h := window_log (m := m) (by omega)
  have s := size_log (m := m) (by omega)
  refine ⟨?_, one⟩
  -- the window is twice the logarithm
  have p := Nat.pow_log_le_self 2 (x := m) (by omega)
  have p' : (2 : ℝ)^(Nat.log 2 m) ≤ m := by exact_mod_cast p
  have l := log_le_log (by positivity) p'
  rw [log_pow] at l
  have l2 := log_two_gt_d9
  have a : (12 : ℝ) ≤ Nat.log 2 m := by exact_mod_cast log_twelve hm
  rw [s]; push_cast
  nlinarith

/-- The runs that the program returns are on the list. -/
theorem runs_listed {m : ℕ} (hm : 4096 ≤ m) : ∃ s, Near m s ∧
    ((shortest m).value.2 = [s, m-s] ∨
      (∃ t, 1 ≤ t ∧ t ≤ s ∧ (shortest m).value.2 = [t, 1, s-t, m-s-1]) ∨
      (shortest m).value.2 = [1, 2, s-1, m-s-2]) := by
  obtain ⟨b1, b2⟩ := base_bounds hm
  let OnList (l : List ℕ) := ∃ s, Near m s ∧ (l = [s, m-s] ∨
      (∃ t, 1 ≤ t ∧ t ≤ s ∧ l = [t, 1, s-t, m-s-1]) ∨ l = [1, 2, s-1, m-s-2])
  let pick (p q : ℕ × List ℕ) := if q.1 ≤ p.1 then p else q
  have gpick {p q : ℕ × List ℕ} (hp : OnList p.2) (hq : OnList q.2) : OnList (pick p q).2 := by
    simp only [pick]; split_ifs <;> assumption
  have v : (shortest m).value = pick (pick (candidate m (base m - 1)).value
      (candidate m (base m)).value) (candidate m (base m + 1)).value := by
    simp only [shortest, Cost.value_bind, value_size, value_add, value_sub, value_half,
      value_better]
    rfl
  have one (s : ℕ) (n : Near m s) : OnList (candidate m s).value.2 := by
    rcases runs_candidate (m := m) (s := s) (by unfold Near at n; omega) with h | h | h
    · exact ⟨s, n, Or.inl h⟩
    · exact ⟨s, n, Or.inr (Or.inl h)⟩
    · exact ⟨s, n, Or.inr (Or.inr h)⟩
  rw [v]
  exact gpick (gpick (one _ (Or.inl rfl)) (one _ (Or.inr (Or.inl rfl)))) (one _ (Or.inr (Or.inr rfl)))

end SignProjection.Quota
