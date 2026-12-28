module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
public import Review.ProductQuotaProof.Letters

@[expose] public section

/-! # Two runs up to a factor close to one

The estimates behind Lemma 30. After the first letter let `false` be the letter that occurs
`h` times first, and let `j` letters `true` come before. -/

noncomputable section
namespace SignProjection.Quota

/-- The two counts for a word that starts with an isolated vertex. The word `u` has `h` letters
`false` and `j` letters `true`. -/
theorem early (u v : List Bool) {m h j s r : ℕ} (hu : u.count false = h) (hj : u.count true = j)
    (hs : 1 + u.count false + v.count false = s) (hr : u.count true + v.count true = r)
    (hm : s + r = m) :
    (run (false :: (u ++ v)) (1,1)).1 ≤ 2^r * (2 + h) + 2^(r-j) * s ∧
    2 * (run (false :: (u ++ v)) (1,1)).2 ≤ 2^s * (2 + j) + 2^(s-h) * m := by
  have e : run (false :: (u ++ v)) (1,1) = run v (run u (2,2)) := by
    rw [run_cons, run_append]; rfl
  have a1 := fst_le u (2,2)
  have b1 := snd_le u (2,2)
  have a2 := fst_le v (run u (2,2))
  have b2 := snd_le v (run u (2,2))
  rw [e]
  rw [hu, hj] at a1 b1
  have er : r = j + v.count true := by omega
  have es : s = (h + v.count false) + 1 := by omega
  constructor
  · calc _ ≤ 2^(v.count true) * (2^j * (2+h) + v.count false) :=
          a2.trans (Nat.mul_le_mul_left _ (by simpa using a1))
      _ = 2^r * (2+h) + 2^(r-j) * v.count false := by
          rw [show r - j = v.count true by omega, er, pow_add]; ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · calc _ ≤ 2 * (2^(v.count false) * (2^h * (2+j) + v.count true)) :=
          Nat.mul_le_mul_left _ (b2.trans (Nat.mul_le_mul_left _ (by simpa using b1)))
      _ = 2^s * (2+j) + 2^(s-h) * v.count true := by
          rw [show s - h = v.count false + 1 by omega, es, pow_succ, pow_succ, pow_add]; ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- The number of letters that the argument looks at. -/
def window (m : ℕ) : ℕ := 2 * Nat.log 2 m

theorem window_pow {m : ℕ} (pos : 0 < m) : m^2 < 4 * 2^(window m) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
  have e : 4 * 2^(window m) = (2^(Nat.log 2 m + 1))^2 := by
    rw [window, ← pow_mul]; ring
  rw [e]
  exact Nat.pow_lt_pow_left h (by norm_num)

/-- In real numbers: `A = a / 2^r` and `B = b / 2^s`. -/
theorem early_real {m h j s r : ℕ} {a b : ℕ} (hm : 0 < m) (hh : h = window m) (hj : j ≤ r)
    (hs : h ≤ s) (ha : a ≤ 2^r * (2 + h) + 2^(r-j) * s)
    (hb : 2 * b ≤ 2^s * (2 + j) + 2^(s-h) * m) :
    (a : ℝ) ≤ 2^r * (2 + h + s / 2^j) ∧ (b : ℝ) ≤ 2^s * (1 + j/2 + 2/m) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · have : (a : ℝ) ≤ 2^r * (2 + h) + 2^(r-j) * s := by exact_mod_cast ha
    refine this.trans_eq ?_
    rw [pow_sub₀ _ (by norm_num) hj]
    field_simp
  · have : (2 : ℝ) * b ≤ 2^s * (2 + j) + 2^(s-h) * m := by exact_mod_cast hb
    rw [pow_sub₀ _ (by norm_num) hs] at this
    have w : (m : ℝ)^2 < 4 * 2^h := by rw [hh]; exact_mod_cast window_pow hm
    have w' : (2 : ℝ)^s * ((2 : ℝ)^h)⁻¹ * m ≤ 2^s * (4/m) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_le_iff₀ (by positivity), mul_div_assoc', le_div_iff₀ mp]
      nlinarith
    have : (2 : ℝ) * b ≤ 2 * (2^s * (1 + j/2 + 2/m)) := by
      calc (2 : ℝ) * b ≤ 2^s * (2 + j) + 2^s * (4/m) :=
            this.trans (add_le_add_right w' _)
        _ = 2 * (2^s * (1 + j/2 + 2/m)) := by ring
    linarith

/-- The window is small compared to `m`. -/
theorem window_log {m : ℕ} (pos : 0 < m) : (window m : ℝ) ≤ 4 * Real.log m := by
  have h := Nat.pow_log_le_self 2 pos.ne'
  have h' : (2 : ℝ)^(Nat.log 2 m) ≤ m := by exact_mod_cast h
  have l := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at l
  have l2 := Real.log_two_gt_d9
  have : (window m : ℝ) = 2 * Nat.log 2 m := by rw [window]; push_cast; rfl
  rw [this]
  have nn : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
  nlinarith

/-- The size of `m` that the lemma needs. -/
structure Large (m : ℕ) : Prop where
  square : 16 * ((window m + 2)^2 + 1) < m
  linear : 100 * window m + 240 ≤ m

theorem half_pow (j : ℕ) : 2 + j ≤ 2 * 2^j := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

theorem small_pow {j : ℕ} (h : 4 ≤ j) : 16 * (2 + j) ≤ 6 * 2^j := by
  induction j, h using Nat.le_induction with
  | base => norm_num
  | succ j _ ih => rw [pow_succ]; omega

/-- The relative error. -/
def slack (m : ℕ) : ℝ := 40 * (2 + window m) / m

private theorem one_side {m h j s r a b : ℕ} (large : Large m) (hh : h = window m) (hj : j ≤ r)
    (jh : j < h) (hs : h ≤ s) (hm : s + r = m)
    (ha : a ≤ 2^r * (2 + h) + 2^(r-j) * s) (hb : 2 * b ≤ 2^s * (2 + j) + 2^(s-h) * m)
    (prod : m * 2^m ≤ 4 * (a * b)) :
    j ≤ 3 ∧ m ≤ 5 * (s + j) ∧ (a : ℝ) ≤ (1 + slack m) * (twoRun m (s+j)).1 ∧
      (b : ℝ) ≤ (1 + slack m) * (twoRun m (s+j)).2 := by
  have l1 := large.square
  have l2 := large.linear
  rw [← hh] at l1 l2
  have pos : 0 < m := by omega
  have mp : (0 : ℝ) < m := by exact_mod_cast pos
  obtain ⟨A, B⟩ := early_real pos hh hj hs ha hb
  have jp : (0 : ℝ) < 2^j := by positivity
  have hn : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have jn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have sn : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have sm : (s : ℝ) ≤ m := by exact_mod_cast (by omega : s ≤ m)
  have jh' : (j : ℝ) ≤ h := by exact_mod_cast jh.le
  have l1' : 16 * (((h : ℝ) + 2)^2 + 1) < m := by exact_mod_cast l1
  have l2' : 100 * (h : ℝ) + 240 ≤ m := by exact_mod_cast l2
  have tm : (2 : ℝ)/m ≤ 1 := by rw [div_le_one mp]; linarith
  have tn : (0 : ℝ) ≤ 2/m := by positivity
  -- the product of the scaled counts
  have AB : (m : ℝ) / 4 ≤ (2 + h + s / 2^j) * (1 + j/2 + 2/m) := by
    have p : (m : ℝ) * 2^m ≤ 4 * (a * b) := by exact_mod_cast prod
    have q : (a : ℝ) * b ≤ (2^r * (2 + h + s / 2^j)) * (2^s * (1 + j/2 + 2/m)) :=
      mul_le_mul A B (Nat.cast_nonneg _) (by positivity)
    have e : (2 : ℝ)^m = 2^s * 2^r := by rw [← hm, pow_add]
    have pp : (0 : ℝ) < 2^s * 2^r := by positivity
    rw [e] at p
    have : (2 : ℝ)^s * 2^r * (m/4) ≤ 2^s * 2^r * ((2 + h + s / 2^j) * (1 + j/2 + 2/m)) := by
      calc _ ≤ (a : ℝ) * b := by linarith
        _ ≤ _ := q
        _ = _ := by ring
    exact le_of_mul_le_mul_left this pp
  have sj : (s : ℝ) / 2^j * (2/m) ≤ 2 := by
    have : (s : ℝ) / 2^j ≤ m := (div_le_self sn (one_le_pow₀ (by norm_num))).trans sm
    calc _ ≤ (m : ℝ) * (2/m) := mul_le_mul_of_nonneg_right this tn
      _ = 2 := by field_simp
  have j3 : j ≤ 3 := by
    by_contra! c
    have k : 16 * (2 + (j : ℝ)) ≤ 6 * 2^j := by exact_mod_cast small_pow c
    have t : (s : ℝ) / 2^j * (1 + j/2) ≤ 3/16 * m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ jp]
      nlinarith
    have u : (2 + (h : ℝ)) * (1 + j/2 + 2/m) ≤ (h + 2) * (h + 2) := by nlinarith
    nlinarith
  have k : 2 + (j : ℝ) ≤ 2 * 2^j := by exact_mod_cast half_pow j
  have t : (s : ℝ) / 2^j * (1 + j/2) ≤ s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ jp]
    nlinarith
  have j3' : (j : ℝ) ≤ 3 := by exact_mod_cast j3
  have big : (m : ℝ) ≤ 5 * s := by nlinarith
  have big' : m ≤ 5 * (s + j) := by
    have : m ≤ 5 * s := by exact_mod_cast big
    omega
  refine ⟨j3, big', ?_, ?_⟩
  · -- the first count
    have e : (2 : ℝ)^r = 2^(m-(s+j)) * 2^j := by rw [← pow_add]; congr 1; omega
    have j8 : (2 : ℝ)^j ≤ 8 := by
      calc (2 : ℝ)^j ≤ 2^3 := pow_le_pow_right₀ (by norm_num) j3
        _ = 8 := by norm_num
    have q1 : (m : ℝ) ≤ 5 * ((s + j : ℕ) + 1) := by push_cast; linarith
    have cast : (((twoRun m (s+j)).1 : ℕ) : ℝ) = ((s + j : ℕ) + 1) * 2^(m-(s+j)) := by
      simp [twoRun]
    rw [cast]
    calc (a : ℝ) ≤ 2^r * (2 + h + s / 2^j) := A
      _ = 2^(m-(s+j)) * (2^j * (2 + h) + s) := by rw [e]; field_simp
      _ ≤ 2^(m-(s+j)) * ((1 + slack m) * ((s + j : ℕ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 8 * (2 + (h : ℝ)) ≤ slack m * ((s + j : ℕ) + 1) := by
          rw [slack, ← hh, div_mul_eq_mul_div, le_div_iff₀ mp]
          nlinarith
        have c : (s : ℝ) ≤ (s + j : ℕ) + 1 := by push_cast; linarith
        nlinarith
      _ = _ := by ring
  · have cast : (2 : ℝ)^(s+j) ≤ (((twoRun m (s+j)).2 : ℕ) : ℝ) := by
      simp [twoRun]
    have sl : 2/(m : ℝ) ≤ slack m := by
      rw [slack]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (window m)]) mp.le
    calc (b : ℝ) ≤ 2^s * (1 + j/2 + 2/m) := B
      _ ≤ 2^s * ((1 + slack m) * 2^j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
        nlinarith
      _ = (1 + slack m) * 2^(s+j) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cast (by linarith)

private theorem oriented {m : ℕ} (large : Large m) {u v : List Bool}
    (len : (u ++ v).length + 1 = m) (h1 : u.count false = window m)
    (h2 : u.count true < window m)
    (prod : m * 2^m ≤ 4 * ((run (false :: (u ++ v)) (1,1)).1 * (run (false :: (u ++ v)) (1,1)).2)) :
    ∃ q, m ≤ 5 * q ∧ q ≤ m ∧
      ((run (false :: (u ++ v)) (1,1)).1 : ℝ) ≤ (1 + slack m) * (twoRun m q).1 ∧
      ((run (false :: (u ++ v)) (1,1)).2 : ℝ) ≤ (1 + slack m) * (twoRun m q).2 := by
  have cu := count_add u
  have cv := count_add v
  rw [List.length_append] at len
  obtain ⟨ea, eb⟩ := early u v rfl rfl rfl rfl (m := m) (by omega)
  obtain ⟨j3, big, A, B⟩ := one_side large h1 (by omega) (by omega) (by omega) (by omega) ea eb prod
  exact ⟨_, big, by omega, A, B⟩

/-- Lemma 30 for words. -/
theorem two_runs {m : ℕ} (large : Large m) (w : List Bool) (len : w.length = m)
    (prod : m * 2^m ≤ 4 * ((run w (1,1)).1 * (run w (1,1)).2)) :
    ∃ q, m ≤ 5 * q ∧ q ≤ m ∧
      (((run w (1,1)).1 : ℝ) ≤ (1 + slack m) * (twoRun m q).1 ∧
        ((run w (1,1)).2 : ℝ) ≤ (1 + slack m) * (twoRun m q).2 ∨
       ((run w (1,1)).2 : ℝ) ≤ (1 + slack m) * (twoRun m q).1 ∧
        ((run w (1,1)).1 : ℝ) ≤ (1 + slack m) * (twoRun m q).2) := by
  have l1 := large.square
  have l2 := large.linear
  have wpos : 0 < window m := by
    rw [window]
    have : 0 < Nat.log 2 m := Nat.log_pos (by norm_num) (by omega)
    omega
  obtain ⟨x, w', rfl⟩ : ∃ x w', w = x :: w' := by
    cases w with
    | nil => simp at len; omega
    | cons x w' => exact ⟨x, w', rfl⟩
  rw [List.length_cons] at len
  obtain ⟨y, u, v, rfl, h1, h2⟩ := split_word (window m) wpos w' (by omega)
  cases y
  · rw [run_first x false] at prod ⊢
    obtain ⟨q, a, b, c, d⟩ := oriented large len h1 h2 prod
    exact ⟨q, a, b, Or.inl ⟨c, d⟩⟩
  · have e : run (false :: (u.map not ++ v.map not)) (1,1) = (run (x :: (u ++ v)) (1,1)).swap := by
      rw [run_first x true, ← run_swap]
      simp
    have c (b : Bool) : (u.map not).count b = u.count (!b) := by
      have := List.count_map_of_injective u not (fun a b h => by simpa using h) (!b)
      simpa using this
    obtain ⟨q, a, b, c, d⟩ := oriented large (u := u.map not) (v := v.map not)
      (by simpa using len) (by rw [c]; exact h1) (by rw [c]; exact h2) (by
        rw [e, Prod.fst_swap, Prod.snd_swap, mul_comm (run _ _).2]; exact prod)
    rw [e] at c d
    exact ⟨q, a, b, Or.inr ⟨c, d⟩⟩

theorem slack_le {m : ℕ} (h : 3 ≤ m) : slack m ≤ 240 * (Real.log m / m) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have w := window_log (m := m) (by omega)
  have one : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le mp]
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ m := by exact_mod_cast h
    linarith
  rw [slack, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) mp.le

theorem slack_nonneg (m : ℕ) : 0 ≤ slack m := by unfold slack; positivity

theorem eventually_large : ∃ N, ∀ m, N ≤ m → Large m := by
  have t : Filter.Tendsto (fun x : ℝ => Real.log x ^ 2 / x) Filter.atTop (nhds 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have t' := (t.comp tendsto_natCast_atTop_atTop).eventually_lt_const
    (show (0 : ℝ) < 1/1000 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 t'
  refine ⟨max N 24000, fun m hm => ?_⟩
  have m2 : 24000 ≤ m := (le_max_right _ _).trans hm
  have h := hN m ((le_max_left _ _).trans hm)
  have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  simp only [Function.comp_apply] at h
  rw [div_lt_iff₀ mp] at h
  have w := window_log (m := m) (by omega)
  have m2' : (24000 : ℝ) ≤ m := by exact_mod_cast m2
  have wn : (0 : ℝ) ≤ window m := Nat.cast_nonneg _
  have w2 : (window m : ℝ)^2 ≤ 16 * Real.log m ^ 2 := by nlinarith
  constructor
  · have : 16 * (((window m : ℝ) + 2)^2 + 1) < m := by nlinarith [sq_nonneg ((window m : ℝ) - 2)]
    exact_mod_cast this
  · have : 100 * (window m : ℝ) + 240 ≤ m := by nlinarith [sq_nonneg ((window m : ℝ) - 200)]
    exact_mod_cast this

end SignProjection.Quota
