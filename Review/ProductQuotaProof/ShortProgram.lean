module

public import Review.ProductQuotaProof.Cost
public import Review.ProductQuotaProof.ShortList

@[expose] public section

/-! # Finding the best word on the list -/

namespace SignProjection.Quota

/-- The two counts of `t` isolated vertices, one universal vertex, `s - t` isolated and `r`
universal vertices, where `power = 2^s`. -/
def middle (r power s t : ℕ) : Cost (ℕ × ℕ) := do
  let x ← add s t
  let x ← add x 2
  let a ← shift x r
  let d ← sub s t
  let y ← shift 1 d
  let y ← add y power
  let b ← add y r
  pure (a, b)

/-- Bisection. The first count increases and the second one decreases. -/
def search (f : ℕ → Cost (ℕ × ℕ)) : ℕ → ℕ → ℕ → Cost (ℕ × ℕ)
  | 0, lo, hi => pure (lo, hi)
  | n + 1, lo, hi => do
    let c ← add lo hi
    let c ← half c
    let p ← f c
    if ← compare p.1 p.2 then search f n c hi else search f n lo c

/-- The best word with `s` isolated vertices: the smaller count and the lengths of the runs. -/
def candidate (m s : ℕ) : Cost (ℕ × List ℕ) := do
  let r ← sub m s
  let power ← shift 1 s
  -- two runs
  let a ← add s 1
  let a ← shift a r
  let b ← add power r
  let v ← least a b
  let best := (v, [s, r])
  -- one universal vertex moved forward
  let r1 ← sub r 1
  let n ← size s
  let t ← search (middle r1 power s) n 1 s
  let p ← middle r1 power s t.1
  let v ← least p.1 p.2
  let d ← sub s t.1
  let best ← better best (v, [t.1, 1, d, r1])
  let p ← middle r1 power s t.2
  let v ← least p.1 p.2
  let d ← sub s t.2
  let best ← better best (v, [t.2, 1, d, r1])
  -- two universal vertices after the first vertex
  let r2 ← sub r 2
  let x ← add s 7
  let a ← shift x r2
  let y ← shift power 1
  let b ← add y r2
  let v ← least a b
  let d ← sub s 1
  better best (v, [1, 2, d, r2])

/-- The best word on the whole list. -/
def shortest (m : ℕ) : Cost (ℕ × List ℕ) := do
  let l ← size m
  let x ← add m l
  let x ← sub x 2
  let s ← half x
  let s0 ← sub s 1
  let s2 ← add s 1
  let p0 ← candidate m s0
  let p1 ← candidate m s
  let p2 ← candidate m s2
  let p ← better p0 p1
  better p p2

/-! ## Values -/

def pairAt (r s t : ℕ) : ℕ × ℕ := ((s+t+2) * 2^r, 2^(s-t) + 2^s + r)

theorem value_middle (r s t : ℕ) : (middle r (2^s) s t).value = pairAt r s t := by
  simp [middle, pairAt]

theorem ops_middle (r p s t : ℕ) : (middle r p s t).ops = 7 := by simp [middle]

theorem ops_search {f : ℕ → Cost (ℕ × ℕ)} {k : ℕ} (hf : ∀ t, (f t).ops = k) (n lo hi : ℕ) :
    (search f n lo hi).ops = n * (k + 3) := by
  induction n generalizing lo hi with
  | zero => simp [search]
  | succ n ih =>
    by_cases h : (f ((lo+hi)/2)).value.1 ≤ (f ((lo+hi)/2)).value.2 <;>
      simp [search, h, ih, hf] <;> ring

theorem ops_candidate (m s : ℕ) : (candidate m s).ops = 10 * Nat.size s + 36 := by
  simp [candidate, ops_middle, ops_search (ops_middle _ _ _)]
  ring

theorem ops_shortest (m : ℕ) : (shortest m).ops ≤ 30 * Nat.size m + 200 := by
  have a (s : ℕ) (h : s ≤ 2 * m) : Nat.size s ≤ Nat.size m + 1 := by
    rw [Nat.size_le]
    have := Nat.lt_size_self m
    rw [pow_succ]; omega
  have b := (Nat.size_le (m := m) (n := m)).2 Nat.lt_two_pow_self
  simp only [shortest, Cost.ops_bind, ops_size, ops_add, ops_sub, ops_half, ops_candidate,
    ops_better, value_size, value_add, value_sub, value_half]
  have h0 := a ((m + m.size - 2)/2 - 1) (by omega)
  have h1 := a ((m + m.size - 2)/2) (by omega)
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · simp
  have h2 := a ((m + m.size - 2)/2 + 1) (by omega)
  omega

theorem pairAt_mono (r s : ℕ) {t t' : ℕ} (h : t ≤ t') :
    (pairAt r s t).1 ≤ (pairAt r s t').1 ∧ (pairAt r s t').2 ≤ (pairAt r s t).2 := by
  refine ⟨Nat.mul_le_mul_right _ (by omega), ?_⟩
  simp only [pairAt]
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show s - t' ≤ s - t by omega)
  omega

/-- What the bisection finds. -/
theorem search_spec {f : ℕ → Cost (ℕ × ℕ)} (n lo hi : ℕ) (le : lo ≤ hi) (small : hi - lo ≤ 2^n) :
    lo ≤ (search f n lo hi).value.1 ∧ (search f n lo hi).value.1 ≤ (search f n lo hi).value.2 ∧
    (search f n lo hi).value.2 ≤ hi ∧
    (search f n lo hi).value.2 ≤ (search f n lo hi).value.1 + 1 ∧
    ((search f n lo hi).value.1 = lo ∨
      (f (search f n lo hi).value.1).value.1 ≤ (f (search f n lo hi).value.1).value.2) ∧
    ((search f n lo hi).value.2 = hi ∨
      (f (search f n lo hi).value.2).value.2 ≤ (f (search f n lo hi).value.2).value.1) := by
  induction n generalizing lo hi with
  | zero => simp [search] at small ⊢; omega
  | succ n ih =>
    rw [pow_succ] at small
    by_cases h : (f ((lo+hi)/2)).value.1 ≤ (f ((lo+hi)/2)).value.2
    · have e : (search f (n+1) lo hi).value = (search f n ((lo+hi)/2) hi).value := by
        simp [search, h]
      rw [e]
      obtain ⟨a, b, c, d, i, j⟩ := ih ((lo+hi)/2) hi (by omega) (by omega)
      refine ⟨by omega, b, c, d, Or.inr ?_, j⟩
      rcases i with i | i
      · rw [i]; exact h
      · exact i
    · have e : (search f (n+1) lo hi).value = (search f n lo ((lo+hi)/2)).value := by
        simp [search, h]
      rw [e]
      obtain ⟨a, b, c, d, i, j⟩ := ih lo ((lo+hi)/2) (by omega) (by omega)
      refine ⟨a, b, by omega, d, i, Or.inr ?_⟩
      rcases j with j | j
      · rw [j]; exact (not_le.1 h).le
      · exact j

/-! ## Runs -/

/-- The word with the given lengths of runs, beginning with isolated vertices. -/
def ofRuns : List ℕ → List Bool
  | [] => []
  | i :: l => List.replicate i false ++ match l with
    | [] => []
    | u :: l => List.replicate u true ++ ofRuns l

def smaller (w : List Bool) : ℕ := min (run w (1,1)).1 (run w (1,1)).2

theorem runs_two (s r : ℕ) : ofRuns [s, r] = List.replicate s false ++ List.replicate r true := by
  simp [ofRuns]

theorem runs_four (t u d r : ℕ) : ofRuns [t, u, d, r] = List.replicate t false ++
    (List.replicate u true ++ (List.replicate d false ++ List.replicate r true)) := by
  simp [ofRuns]

theorem run_middle {s t : ℕ} (ht : t ≤ s) (r : ℕ) : run (ofRuns [t, 1, s-t, r]) (1,1) =
    pairAt r s t := by
  rw [runs_four, run_append, run_append, run_append, run_isolated, run_universal, run_isolated,
    run_universal, pairAt]
  refine Prod.ext ?_ ?_
  · simp only; rw [mul_comm]; congr 1; omega
  · simp only
    have : 2^s = 2^(s-t) * 2^t := by rw [← pow_add]; congr 1; omega
    rw [this]; ring

theorem run_twice {s : ℕ} (hs : 1 ≤ s) (r : ℕ) : run (ofRuns [1, 2, s-1, r]) (1,1) =
    ((s+7) * 2^r, 2^s * 2 + r) := by
  rw [runs_four, run_append, run_append, run_append, run_isolated, run_universal, run_isolated,
    run_universal]
  refine Prod.ext ?_ ?_
  · simp only; rw [mul_comm]; congr 1; omega
  · simp only
    have : 2^s = 2^(s-1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [this]; ring

/-- The words on the list as runs. -/
theorem listed_iff {m s : ℕ} (hs : 1 ≤ s) (w : List Bool) : Listed m s w ↔
    w = ofRuns [s, m-s] ∨ (∃ t, 1 ≤ t ∧ t ≤ s ∧ w = ofRuns [t, 1, s-t, m-s-1]) ∨
      w = ofRuns [1, 2, s-1, m-s-2] := by
  constructor
  · rintro (_ | ⟨t, a, b⟩ | _)
    · exact Or.inl (runs_two _ _).symm
    · exact Or.inr (Or.inl ⟨t, a, b, by rw [runs_four]; rfl⟩)
    · exact Or.inr (Or.inr (by rw [runs_four]; rfl))
  · rintro (rfl | ⟨t, a, b, rfl⟩ | rfl)
    · rw [runs_two]; exact .two
    · rw [runs_four]; exact .one t a b
    · rw [runs_four]; exact .twice

theorem value_candidate {m s : ℕ} (hs : 1 ≤ s) :
    (∃ w, Listed m s w ∧ ofRuns (candidate m s).value.2 = w ∧
      (candidate m s).value.1 = smaller w) ∧
    ∀ w, Listed m s w → smaller w ≤ (candidate m s).value.1 := by
  let S := (search (middle (m-s-1) (2^s) s) (Nat.size s) 1 s).value
  have spec := search_spec (f := middle (m-s-1) (2^s) s) (Nat.size s) 1 s hs
    ((Nat.sub_le _ _).trans (Nat.lt_size_self s).le)
  change 1 ≤ S.1 ∧ S.1 ≤ S.2 ∧ S.2 ≤ s ∧ S.2 ≤ S.1 + 1 ∧ (S.1 = 1 ∨ _) ∧ (S.2 = s ∨ _) at spec
  rw [value_middle, value_middle] at spec
  obtain ⟨a, b, c, d, i, j⟩ := spec
  let A : ℕ × List ℕ := (min ((s+1) * 2^(m-s)) (2^s + (m-s)), [s, m-s])
  let B : ℕ × List ℕ := (min (pairAt (m-s-1) s S.1).1 (pairAt (m-s-1) s S.1).2, [S.1, 1, s-S.1, m-s-1])
  let C : ℕ × List ℕ := (min (pairAt (m-s-1) s S.2).1 (pairAt (m-s-1) s S.2).2, [S.2, 1, s-S.2, m-s-1])
  let E : ℕ × List ℕ := (min ((s+7) * 2^(m-s-2)) (2^s * 2 + (m-s-2)), [1, 2, s-1, m-s-2])
  let pick (p q : ℕ × List ℕ) := if q.1 ≤ p.1 then p else q
  have v : (candidate m s).value = pick (pick (pick A B) C) E := by
    simp only [candidate, Cost.value_bind, value_sub, value_shift, value_add, value_least,
      value_size, one_mul, value_better, value_middle, pow_one]
    rfl
  have good {p : ℕ × List ℕ} : Prop := True
  let Good (p : ℕ × List ℕ) := Listed m s (ofRuns p.2) ∧ p.1 = smaller (ofRuns p.2)
  have gA : Good A := by
    refine ⟨(listed_iff hs _).2 (Or.inl rfl), ?_⟩
    simp only [A, smaller, runs_two, run_append, run_isolated, run_universal]
    congr 1
    · ring
    · ring
  have gB : Good B := ⟨(listed_iff hs _).2 (Or.inr (Or.inl ⟨S.1, a, b.trans c, rfl⟩)), by
    simp only [B, smaller]; rw [run_middle (b.trans c)]⟩
  have gC : Good C := ⟨(listed_iff hs _).2 (Or.inr (Or.inl ⟨S.2, a.trans b, c, rfl⟩)), by
    simp only [C, smaller]; rw [run_middle c]⟩
  have gE : Good E := ⟨(listed_iff hs _).2 (Or.inr (Or.inr rfl)), by
    simp only [E, smaller]; rw [run_twice hs]⟩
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
  have g := gpick (gpick (gpick gA gB) gC) gE
  rw [v]
  refine ⟨⟨_, g.1, rfl, g.2⟩, fun w hw => ?_⟩
  have tA := (l1 A B).trans ((l1 _ C).trans (l1 _ E))
  have tB := (l2 A B).trans ((l1 _ C).trans (l1 _ E))
  have tC := (l2 (pick A B) C).trans (l1 _ E)
  have tE := l2 (pick (pick A B) C) E
  rcases (listed_iff hs w).1 hw with rfl | ⟨t, t1, t2, rfl⟩ | rfl
  · exact gA.2.symm.trans_le tA
  · have key : smaller (ofRuns [t, 1, s-t, m-s-1]) ≤ max B.1 C.1 := by
      rw [smaller, run_middle t2]
      rcases (by omega : t ≤ S.1 ∨ S.2 ≤ t) with h | h
      · refine le_max_of_le_left ?_
        rcases i with i | i
        · rw [show t = S.1 by omega]
        · have := (pairAt_mono (m-s-1) s h).1
          simp only [B]
          rw [min_eq_left i]
          exact (min_le_left _ _).trans this
      · refine le_max_of_le_right ?_
        rcases j with j | j
        · rw [show t = S.2 by omega]
        · have := (pairAt_mono (m-s-1) s h).2
          simp only [C]
          rw [min_eq_right j]
          exact (min_le_right _ _).trans this
    exact key.trans (max_le tB tC)
  · exact gE.2.symm.trans_le tE

/-- The runs that the program returns for one value of `s`. -/
theorem runs_candidate {m s : ℕ} (hs : 1 ≤ s) : (candidate m s).value.2 = [s, m-s] ∨
    (∃ t, 1 ≤ t ∧ t ≤ s ∧ (candidate m s).value.2 = [t, 1, s-t, m-s-1]) ∨
      (candidate m s).value.2 = [1, 2, s-1, m-s-2] := by
  obtain ⟨a, b, c, -, -, -⟩ := search_spec (f := middle (m-s-1) (2^s) s) (Nat.size s) 1 s hs
    ((Nat.sub_le _ _).trans (Nat.lt_size_self s).le)
  simp only [candidate, Cost.value_bind, value_sub, value_shift, value_add, value_least,
    value_size, one_mul, value_better, value_middle, pow_one]
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inr rfl) |
    exact Or.inr (Or.inl ⟨_, a, b.trans c, rfl⟩) | exact Or.inr (Or.inl ⟨_, a.trans b, c, rfl⟩)

/-! ## The size of the integers -/

theorem digits_search {f : ℕ → Cost (ℕ × ℕ)} {D H : ℕ} (hD : 2 * H < 2^D)
    (hf : ∀ t ≤ H, (f t).digits ≤ D) (n lo hi : ℕ) (h1 : lo ≤ H) (h2 : hi ≤ H) :
    (search f n lo hi).digits ≤ D := by
  induction n generalizing lo hi with
  | zero => simp [search]
  | succ n ih =>
    have c : (lo+hi)/2 ≤ H := by omega
    by_cases h : (f ((lo+hi)/2)).value.1 ≤ (f ((lo+hi)/2)).value.2
    · simp [search, h, ih _ _ c h2, hf _ c]; omega
    · simp [search, h, ih _ _ h1 c, hf _ c]; omega

theorem digits_middle {m r s t D : ℕ} (hr : r ≤ m) (hs : s ≤ m) (ht : t ≤ s)
    (hD : (2*m+8) * 2^m < 2^D) : (middle r (2^s) s t).digits ≤ D := by
  have pm : 1 ≤ 2^m := Nat.one_le_two_pow
  have ps : 2^s ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hs
  have pd : 2^(s-t) ≤ 2^m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pr : (s+t+2) * 2^r ≤ (2*m+2) * 2^m :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hr)
  have big : 2*m+8 ≤ (2*m+8) * 2^m := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : (2*m+2) * 2^m + 6 * 2^m = (2*m+8) * 2^m := by ring
  have e2 : m ≤ m * 2^m := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : (2*m+8) * 2^m = m * 2^m + m * 2^m + 8 * 2^m := by ring
  simp only [middle, Cost.digits_bind, max_le_iff, digits_add, digits_sub, digits_shift,
    value_add, value_sub, value_shift, Cost.digits_pure, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem digits_candidate {m s D : ℕ} (hs : s ≤ m) (h1 : 1 ≤ s) (hD : (2*m+8) * 2^m < 2^D) :
    (candidate m s).digits ≤ D := by
  have spec := search_spec (f := middle (m-s-1) (2^s) s) (Nat.size s) 1 s h1
    ((Nat.sub_le _ _).trans (Nat.lt_size_self s).le)
  have pm : 1 ≤ 2^m := Nat.one_le_two_pow
  have ps : 2^s ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hs
  have big : 2*m+8 ≤ (2*m+8) * 2^m := Nat.le_mul_of_pos_right _ (by omega)
  have e2 : m ≤ m * 2^m := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : (2*m+8) * 2^m = m * 2^m + m * 2^m + 8 * 2^m := by ring
  have dm (t : ℕ) (ht : t ≤ s) := digits_middle (r := m-s-1) (t := t) (by omega) hs ht hD
  have ds := digits_search (D := D) (H := s) (by omega) (fun t ht => dm t ht) (Nat.size s) 1 s h1 le_rfl
  have a1 : (s+1) * 2^(m-s) ≤ (2*m+8) * 2^m :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have a2 : (s+7) * 2^(m-s-2) ≤ (2*m+8) * 2^m :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have sz : Nat.size s ≤ s := Nat.size_le.2 Nat.lt_two_pow_self
  have d1 := dm _ (spec.2.1.trans spec.2.2.1)
  have d2 := dm _ spec.2.2.1
  simp only [candidate, Cost.digits_bind, max_le_iff, digits_add, digits_sub, digits_shift,
    digits_size, value_add, value_sub, value_shift, value_size, digits_least, digits_better,
    one_mul, pow_one, Nat.zero_le, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ds, d1, ?_, d2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end SignProjection.Quota
