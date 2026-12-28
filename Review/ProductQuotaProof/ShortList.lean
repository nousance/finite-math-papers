module

public import Review.ProductQuotaProof.ShortWords

@[expose] public section

/-! # Proposition 31 for words -/

noncomputable section
namespace SignProjection.Quota

open Real

theorem lead_square {m : ℕ} (pos : 0 < m) : (m : ℝ) * 2^m / 4 ≤ lead m * lead m := by
  have e : (m : ℝ) * 2^m / 4 = 2 ^ (2 * centre m - 1) := by
    rw [rpow_sub_one (by norm_num), two_centre pos]; ring
  rw [e, lead, ← rpow_add (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [off_half m])

theorem lead_lower (m : ℕ) : (2 : ℝ) ^ (centre m - 1/2) ≤ lead m :=
  rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [off_half m])

theorem lead_le_best {m M : ℕ} (two : 2 ≤ m) (best : Best m M) : lead m ≤ M := by
  obtain ⟨q, hq, a, b⟩ := lower two
  have h := best.1 (List.replicate q false ++ List.replicate (m-q) true) (by simp; omega)
  rw [run_two] at h
  calc lead m ≤ min ((twoRun m q).1 : ℝ) (twoRun m q).2 := le_min a b
    _ = ((min (twoRun m q).1 (twoRun m q).2 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ M := by exact_mod_cast h

/-- Comparing a product with bounds for the scaled counts. -/
theorem scaled {m r s : ℕ} {a b α β : ℝ} (hm : s + r = m) (prod : (m : ℝ) * 2^m / 4 ≤ a * b)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ 2^r * α) (hb : b ≤ 2^s * β) : (m : ℝ)/4 ≤ α * β := by
  have pp : (0 : ℝ) < 2^s * 2^r := by positivity
  have e : (2 : ℝ)^m = 2^s * 2^r := by rw [← hm, pow_add]
  have h : a * b ≤ (2^r * α) * (2^s * β) := mul_le_mul ha hb hb0 (ha0.trans ha)
  rw [e] at prod
  refine le_of_mul_le_mul_left (a := 2^s * 2^r) ?_ pp
  calc _ = (m : ℝ) * (2^s * 2^r) / 4 := by ring
    _ ≤ _ := prod.trans h
    _ = _ := by ring

/-- The number of letters `false`. -/
theorem isolated_range {m s : ℕ} (hm : 4096 ≤ m) (hs : s ≤ m) {a b : ℝ}
    (ha : lead m ≤ a) (hb : lead m ≤ b) (sm : 100 * s ≤ 51 * m)
    (A : a ≤ 2^(m-s) * (1 + s)) (B : b ≤ 2^s * (2 + 2/m)) :
    centre m - 2 < s ∧ (s : ℝ) < centre m + 1 := by
  have mp : (4096 : ℝ) ≤ m := by exact_mod_cast hm
  have sm' : 100 * (s : ℝ) ≤ 51 * m := by exact_mod_cast sm
  have half : (2 : ℝ) ^ (1/2 : ℝ) * 2 ^ (1/2 : ℝ) = 2 := by
    rw [← rpow_add (by norm_num)]; norm_num
  have hp : (0 : ℝ) < 2 ^ (1/2 : ℝ) := by positivity
  have h14 : (1.4 : ℝ) < 2 ^ (1/2 : ℝ) := by nlinarith
  constructor
  · have t : (2 : ℝ) + 2/m < 2 ^ (3/2 : ℝ) := by
      have : (2 : ℝ)/m ≤ 1/2048 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have e : (2 : ℝ) ^ (3/2 : ℝ) = 2 * 2 ^ (1/2 : ℝ) := by
        rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add (by norm_num), rpow_one]
      rw [e]; linarith
    have h : (2 : ℝ) ^ (centre m - 1/2) < 2 ^ ((s : ℝ) + 3/2) := by
      calc _ ≤ lead m := lead_lower m
        _ ≤ 2^s * (2 + 2/m) := hb.trans B
        _ < 2^s * 2 ^ (3/2 : ℝ) := mul_lt_mul_of_pos_left t (by positivity)
        _ = _ := by rw [rpow_add (by norm_num), rpow_natCast]
    have := (rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).1 h
    linarith
  · have h : (2 : ℝ) ^ (centre m - 1/2) < 2 ^ (2 * centre m - s + 1/2) := by
      have p : (0 : ℝ) < 2 ^ (2 * centre m - s) := by positivity
      have e : (2 : ℝ)^(m-s) * m = 2 * 2 ^ (2 * centre m - s) := by
        rw [rpow_sub (by norm_num), two_centre (by omega), rpow_natCast,
          pow_sub₀ _ (by norm_num) hs]
        field_simp
      calc _ ≤ lead m := lead_lower m
        _ ≤ 2^(m-s) * (1 + s) := ha.trans A
        _ ≤ 2^(m-s) * (m * 0.6) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1.2 * 2 ^ (2 * centre m - s) := by rw [← mul_assoc, e]; ring
        _ < 2 ^ (2 * centre m - s) * 2 ^ (1/2 : ℝ) := by nlinarith
        _ = _ := by rw [← rpow_add (by norm_num)]
    have := (rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).1 h
    linarith

/-- With two early letters `true` that are not both next to the first letter, the second count
is smaller. -/
theorem slower {n : ℕ} {p : List Bool} (h1 : p.count false = n) (h2 : p.count true = 2)
    (pos : 1 ≤ n) : (∃ p', p = true :: true :: p') ∨
      4 * (run (false :: p ++ [false]) (1,1)).2 ≤ 7 * 2^(n+2) := by
  have fin (l : List Bool) (q : ℕ × ℕ) : (run (l ++ [false]) q).2 ≤
      2^(l.count false + 1) * (q.2 + l.count true) := by
    have := snd_le (l ++ [false]) q
    simpa using this
  match p with
  | [] => simp at h2
  | false :: p' =>
    right
    simp only [List.count_cons_self, List.count_cons_of_ne (by simp : false ≠ true)] at h1 h2
    have h := fin p' (3,4)
    rw [h2, show p'.count false + 1 = n by omega] at h
    have e : run (false :: false :: p' ++ [false]) (1,1) = run (p' ++ [false]) (3,4) := rfl
    rw [e, pow_add]
    simp only at h
    omega
  | [true] => simp at h2
  | true :: false :: p' =>
    right
    simp at h1 h2
    have h := fin p' (5,6)
    rw [h2, h1] at h
    have e : run (false :: true :: false :: p' ++ [false]) (1,1) = run (p' ++ [false]) (5,6) := rfl
    rw [e, pow_add]
    simp only at h
    omega
  | true :: true :: p' => exact Or.inl ⟨p', rfl⟩

/-- The estimate for a word that is oriented as in the paper. -/
theorem oriented_list {m : ℕ} (hm : 4096 ≤ m) {u v : List Bool}
    (len : (u ++ v).length + 1 = m) (h1 : u.count false = window m)
    (h2 : u.count true < window m)
    (ha : lead m ≤ (run (false :: (u ++ v)) (1,1)).1)
    (hb : lead m ≤ (run (false :: (u ++ v)) (1,1)).2) :
    ∃ (s : ℕ) (w : List Bool), s ≤ m ∧ 2 ≤ m - s ∧
      centre m - 2 < s ∧ (s : ℝ) < centre m + 1 ∧ Listed m s w ∧ w.length = m ∧
      ((run (false :: (u ++ v)) (1,1)).1 ≤ (run w (1,1)).1) ∧
      ((run (false :: (u ++ v)) (1,1)).2 : ℝ) ≤ (1 + m / 2^(m/100)) * (run w (1,1)).2 := by
  have mp : (4096 : ℝ) ≤ m := by exact_mod_cast hm
  have cu := count_add u
  have cv := count_add v
  have wl := window_lower hm
  rw [List.length_append] at len
  obtain ⟨ea, eb⟩ := early u v rfl rfl rfl rfl (m := m) (by omega)
  have cw := count_add (false :: (u ++ v))
  have F := fst_le (false :: (u ++ v)) (1,1)
  have cf : (false :: (u ++ v)).count false = 1 + u.count false + v.count false := by simp; omega
  have ct : (false :: (u ++ v)).count true = u.count true + v.count true := by simp
  set w := false :: (u ++ v) with hw
  set a := (run w (1,1)).1
  set b := (run w (1,1)).2
  set s := 1 + u.count false + v.count false
  set r := u.count true + v.count true
  have hsr : s + r = m := by omega
  rw [cf, ct] at F
  obtain ⟨A, B⟩ := early_real (m := m) (by omega) h1 (by omega) (by omega) ea eb
  have an : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have bn : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have lp := lead_pos m
  have prod : (m : ℝ) * 2^m / 4 ≤ a * b :=
    (lead_square (by omega)).trans (mul_le_mul ha hb lp.le an)
  have F' : (a : ℝ) ≤ 2^r * (1 + s) := by exact_mod_cast F
  -- few letters `false`
  have sm : 100 * s ≤ 51 * m := by
    refine few_isolated hm ?_
    have F2 : (a : ℝ) ≤ 2^r * (m+1) := F'.trans
      (mul_le_mul_of_nonneg_left (by
        have : (s : ℝ) ≤ m := by exact_mod_cast (by omega : s ≤ m)
        linarith) (by positivity))
    have q : (m : ℝ) * 2^m / 4 ≤ (2^r * (m+1)) * (2^r * (m+1)) :=
      (lead_square (by omega)).trans (mul_le_mul (ha.trans F2) (ha.trans F2) lp.le (by positivity))
    have e : (2 : ℝ)^m = 2^s * 2^r := by rw [← hsr, pow_add]
    have : (m : ℝ) * 2^(2*s) ≤ 4 * (m+1)^2 * 2^m := by
      have pr : (0 : ℝ) < 2^r * 2^r := by positivity
      refine le_of_mul_le_mul_right ?_ pr
      calc (m : ℝ) * 2^(2*s) * (2^r * 2^r) = (m * 2^m / 4) * (4 * 2^m) := by
            rw [e, two_mul s, pow_add]; ring
        _ ≤ ((2^r * (m+1)) * (2^r * (m+1))) * (4 * 2^m) :=
            mul_le_mul_of_nonneg_right q (by positivity)
        _ = _ := by ring
    exact_mod_cast this
  have sm' : 100 * (s : ℝ) ≤ 51 * m := by exact_mod_cast sm
  have AB := scaled hsr prod an bn A B
  have j2 := two_early hm h1 (by omega) sm AB
  have j2' : ((u.count true : ℕ) : ℝ) ≤ 2 := by exact_mod_cast j2
  have B' : (b : ℝ) ≤ 2^s * (2 + 2/m) :=
    B.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  obtain ⟨low, high⟩ := isolated_range hm (by omega) ha hb sm
    (by rw [show m - s = r by omega]; exact F') B'
  have t1 : (2 : ℝ)/m ≤ 1/2048 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- the prefix
  have wp := window_prefix hm
  set L := m/100 with hL
  have L1 : 40 ≤ L := by omega
  have L2 : 100 * L ≤ m := by omega
  have L2' : 100 * (L : ℝ) ≤ m := by exact_mod_cast L2
  have sL : L ≤ s := by
    have log0 : 0 ≤ logb 2 ((m : ℝ)/2) := logb_nonneg (by norm_num) (by linarith)
    have : (m : ℝ)/2 ≤ centre m := by unfold centre; linarith
    have : (L : ℝ) ≤ s := by linarith
    exact_mod_cast this
  obtain ⟨p0, q, e, cp0⟩ := cut_word (n := L-1) w (by rw [cf]; omega)
  obtain ⟨p, rfl⟩ : ∃ p, p0 = false :: p := by
    cases p0 with
    | nil => simp at cp0; omega
    | cons x p0 =>
      rw [hw, List.cons_append] at e
      exact ⟨p0, by rw [(List.cons.inj e).1]⟩
  have cp : p.count false = L - 2 := by simp at cp0; omega
  let P := false :: p ++ [false]
  have eP : w = P ++ q := by rw [e]; simp [P]
  have Pf : P.count false = L := by simp [P, cp]; omega
  have Pt : P.count true = p.count true := by simp [P]
  have qf : q.count false = s - L := by
    have := congrArg (List.count false) eP
    rw [cf, List.count_append, Pf] at this; omega
  have qt : p.count true + q.count true = r := by
    have := congrArg (List.count true) eP
    rw [ct, List.count_append, Pt] at this; omega
  have er : run w (1,1) = run q (run P (1,1)) := by rw [eP, run_append]
  have p1 := fst_le P (1,1)
  have p2 := le_snd P (1,1)
  rw [Pf, Pt] at p1
  rw [Pf] at p2
  have a1 : (a : ℝ) ≤ 2^r * (1 + L + s / 2^(p.count true)) := by
    have h := fst_le q (run P (1,1))
    rw [← er, qf] at h
    have h' : a ≤ 2^(q.count true) * (2^(p.count true) * (1 + L) + (s - L)) :=
      h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right p1 _))
    have h'' : a ≤ 2^(q.count true) * (2^(p.count true) * (1 + L) + s) :=
      h'.trans (Nat.mul_le_mul_left _ (by omega))
    have : (a : ℝ) ≤ 2^(q.count true) * (2^(p.count true) * (1 + L) + s) := by exact_mod_cast h''
    refine this.trans_eq ?_
    rw [← qt, pow_add]; field_simp
  have pw := prefix_pow hm
  rw [← hL] at pw
  have pw' : 1000 * (m : ℝ) ≤ 2^L := by exact_mod_cast pw
  -- the new word
  let w' := P ++ (List.replicate (s-L) false ++ List.replicate (q.count true) true)
  obtain ⟨m1, m2, m3⟩ := move q (run P (1,1))
  rw [qf, ← er, ← run_append] at m1 m2
  rw [qf, ← run_append] at m3
  have result : (a ≤ (run w' (1,1)).1) ∧ (b : ℝ) ≤ (1 + m / 2^L) * (run w' (1,1)).2 := by
    refine ⟨m1, ?_⟩
    have m2' : (b : ℝ) ≤ (run w' (1,1)).2 + 2^(s-L) * q.count true := by exact_mod_cast m2
    have m3' : (2 : ℝ)^(s-L) * 2^L ≤ (run w' (1,1)).2 := by
      have := (Nat.mul_le_mul_left (2^(s-L)) p2).trans m3
      simp only [mul_one] at this
      exact_mod_cast this
    have qm : ((q.count true : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : q.count true ≤ m)
    have : (2 : ℝ)^(s-L) * q.count true ≤ m / 2^L * (run w' (1,1)).2 := by
      calc _ ≤ (2 : ℝ)^(s-L) * m := mul_le_mul_of_nonneg_left qm (by positivity)
        _ = m / 2^L * (2^(s-L) * 2^L) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left m3' (by positivity)
    linarith
  have len' : w'.length = m := by
    have := count_add w'
    rw [← this]
    simp only [w', List.count_append, Pf, Pt, List.count_replicate]
    simp; omega
  have r2 : 2 ≤ m - s := by omega
  suffices L' : Listed m s w' from ⟨s, w', by omega, r2, low, high, L', len', result⟩
  have u2 : p.count true ≤ 2 := by
    by_contra! c
    have pc : (s : ℝ) / 2^(p.count true) ≤ s / 8 := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) ?_
      calc (8 : ℝ) = 2^3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) c
    have := scaled hsr prod an bn (a1.trans (mul_le_mul_of_nonneg_left
      (show 1 + (L : ℝ) + s / 2^(p.count true) ≤ 1 + m/100 + 51/800 * m by linarith)
      (by positivity))) (B'.trans (mul_le_mul_of_nonneg_left
      (show 2 + 2/(m : ℝ) ≤ 2 + 1/2048 by linarith) (by positivity)))
    nlinarith
  rcases (by omega : p.count true = 0 ∨ p.count true = 1 ∨ p.count true = 2) with c | c | c
  · have hp := no_true c
    have : w' = List.replicate s false ++ List.replicate (m-s) true := by
      simp only [w', P]
      rw [hp, cp, show q.count true = m - s by omega]
      rw [show (false :: List.replicate (L-2) false ++ [false] : List Bool) =
        List.replicate L false by
          rw [← List.replicate_succ, show [false] = List.replicate 1 false from rfl,
            List.replicate_append_replicate]
          congr 1; omega]
      rw [isolated_append]
      congr 2; omega
    rw [this]; exact .two
  · obtain ⟨t, ht, hp⟩ := one_true c
    rw [cp] at ht hp
    have : w' = List.replicate (t+1) false ++ true ::
        (List.replicate (s-(t+1)) false ++ List.replicate (m-s-1) true) := by
      simp only [w', P]
      rw [hp, show q.count true = m - s - 1 by omega]
      rw [show (false :: (List.replicate t false ++ true :: List.replicate (L-2-t) false) ++
          [false] : List Bool) = List.replicate (t+1) false ++ true ::
            List.replicate (L-1-t) false by
          rw [List.replicate_succ, List.cons_append, List.cons_append, List.append_assoc,
            List.cons_append, show [false] = List.replicate 1 false from rfl,
            List.replicate_append_replicate, show L-2-t+1 = L-1-t by omega]]
      rw [List.append_assoc, List.cons_append, isolated_append]
      congr 4; omega
    rw [this]; exact .one _ (by omega) (by omega)
  · rcases slower cp c (by omega) with ⟨p', rfl⟩ | sl
    · have hp := no_true (w := p') (by simpa using c)
      have cp' : p'.count false = L - 2 := by simpa using cp
      have : w' = false :: true :: true ::
          (List.replicate (s-1) false ++ List.replicate (m-s-2) true) := by
        simp only [w', P]
        rw [hp, cp', show q.count true = m - s - 2 by omega]
        rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append,
          List.cons_append, List.cons_append,
          show [false] = List.replicate 1 false from rfl, List.replicate_append_replicate,
          isolated_append]
        congr 5; omega
      rw [this]; exact .twice
    · exfalso
      rw [show L - 2 + 2 = L by omega] at sl
      have b1 : (b : ℝ) ≤ 2^s * (7/4 + 1/1000) := by
        have h := snd_le q (run P (1,1))
        rw [← er, qf] at h
        have h' : (b : ℝ) ≤ 2^(s-L) * ((run P (1,1)).2 + q.count true) := by exact_mod_cast h
        have sl' : 4 * ((run P (1,1)).2 : ℝ) ≤ 7 * 2^L := by exact_mod_cast sl
        have qm : ((q.count true : ℕ) : ℝ) ≤ m := by
          exact_mod_cast (by omega : q.count true ≤ m)
        calc (b : ℝ) ≤ _ := h'
          _ ≤ 2^(s-L) * (2^L * (7/4 + 1/1000)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel sL]
      rw [c] at a1
      have := scaled hsr prod an bn (a1.trans (mul_le_mul_of_nonneg_left
        (show 1 + (L : ℝ) + s / 2^2 ≤ 1 + m/100 + 51/400 * m by linarith) (by positivity))) b1
      nlinarith

/-- Proposition 31 for words. -/
theorem short_words {m M : ℕ} (hm : 4096 ≤ m) (best : Best m M) :
    ∃ (s : ℕ) (w : List Bool), s ≤ m ∧ 2 ≤ m - s ∧
      centre m - 2 < s ∧ (s : ℝ) < centre m + 1 ∧ Listed m s w ∧ w.length = m ∧
      (M : ℝ) ≤ (1 + m / 2^(m/100)) * (min (run w (1,1)).1 (run w (1,1)).2 : ℕ) := by
  have low := lead_le_best (by omega) best
  obtain ⟨all, w, len, att⟩ := best
  have wl := window_lower hm
  have ws := window_square hm
  have big : 2 * window m ≤ m := by nlinarith
  obtain ⟨x, w', rfl⟩ : ∃ x w', w = x :: w' := by
    cases w with
    | nil => simp at len; omega
    | cons x w' => exact ⟨x, w', rfl⟩
  rw [List.length_cons] at len
  obtain ⟨y, u, v, rfl, h1, h2⟩ := split_word (window m) (by omega) w' (by omega)
  have main : ∀ u v : List Bool, (u ++ v).length + 1 = m → u.count false = window m →
      u.count true < window m →
      min (run (false :: (u ++ v)) (1,1)).1 (run (false :: (u ++ v)) (1,1)).2 = M →
      ∃ (s : ℕ) (w : List Bool), s ≤ m ∧ 2 ≤ m - s ∧
        centre m - 2 < s ∧ (s : ℝ) < centre m + 1 ∧ Listed m s w ∧ w.length = m ∧
        (M : ℝ) ≤ (1 + m / 2^(m/100)) * (min (run w (1,1)).1 (run w (1,1)).2 : ℕ) := by
    intro u v len h1 h2 att
    have ha : (M : ℝ) ≤ (run (false :: (u ++ v)) (1,1)).1 := by
      exact_mod_cast att ▸ min_le_left _ _
    have hb : (M : ℝ) ≤ (run (false :: (u ++ v)) (1,1)).2 := by
      exact_mod_cast att ▸ min_le_right _ _
    obtain ⟨s, w, a, b, c, d, e, f, g, h⟩ :=
      oriented_list hm len h1 h2 (low.trans ha) (low.trans hb)
    refine ⟨s, w, a, b, c, d, e, f, ?_⟩
    have g' : ((run (false :: (u ++ v)) (1,1)).1 : ℝ) ≤ (run w (1,1)).1 := by exact_mod_cast g
    have one : (1 : ℝ) ≤ 1 + m / 2^(m/100) := le_add_of_nonneg_right (by positivity)
    rcases min_choice (run w (1,1)).1 (run w (1,1)).2 with k | k <;> rw [k]
    · exact ha.trans (g'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one))
    · exact hb.trans h
  cases y
  · rw [run_first x false] at att
    exact main u v len h1 h2 att
  · have c (b : Bool) : (u.map not).count b = u.count (!b) := by
      have := List.count_map_of_injective u not (fun a b h => by simpa using h) (!b)
      simpa using this
    refine main (u.map not) (v.map not) (by simpa using len) (by rw [c]; exact h1)
      (by rw [c]; exact h2) ?_
    have e : run (false :: (u.map not ++ v.map not)) (1,1) = (run (x :: (u ++ v)) (1,1)).swap := by
      rw [run_first x true, ← run_swap]
      simp
    rw [e, Prod.fst_swap, Prod.snd_swap, min_comm]
    exact att

end SignProjection.Quota
