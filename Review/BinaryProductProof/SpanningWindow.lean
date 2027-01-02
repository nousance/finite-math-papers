module

public import Review.BinaryProductProof.SpanningRank

@[expose] public section

/-! # Small checks

Each check of a certificate looks only at the products from `c h` to `(c+1) h - 1` and builds only
the terms there. The bounds are checked for a few cells at a time. So every kernel check is small. -/

namespace SignProjection.Spanning.Tables

/-- The product lies in the window. -/
def within (lo hi : ℕ) (t : ℤ × ℕ × ℕ) : Bool := !Nat.blt t.2.1 lo && Nat.blt t.2.1 hi

theorem within_iff {lo hi : ℕ} {t : ℤ × ℕ × ℕ} : within lo hi t = true ↔ lo ≤ t.2.1 ∧ t.2.1 < hi := by
  rw [within, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq, Nat.blt_eq, not_lt]

/-! The next definitions use recursors and Boolean case distinctions directly. The kernel then
needs few steps. -/

/-- The packed value of the observations at a product `q` above the window's start, second factor `v`. -/
def atS (d K Z q v : ℕ) (O : List Obs) : ℕ → ℤ :=
  O.rec (fun _ => 0) fun o _ ih i =>
    Int.add (Int.mul (o.at d v) (Int.ofNat (Nat.pow Z (Nat.add (Nat.mul K q) i)))) (ih (Nat.succ i))

/-- The sum of `f` over the terms of one line in the window. -/
def lineS (lo hi : ℕ) (f : ℤ → ℕ → ℕ → ℤ) (c : ℤ) (u : ℕ) (l : List ℤ) : ℕ → ℤ :=
  l.rec (fun _ => 0) fun e _ ih v => cond (Nat.blt (Nat.mul u v) lo) (ih (Nat.succ v))
    (cond (Nat.blt (Nat.mul u v) hi) (Int.add (f (Int.mul c e) (Nat.mul u v) v) (ih (Nat.succ v))) 0)

def pairS (lo hi : ℕ) (f : ℤ → ℕ → ℕ → ℤ) (w : List ℤ) (v n : ℕ) (U : List ℤ) : ℕ → ℤ :=
  U.rec (fun _ => 0) fun c _ ih u => cond (Nat.ble hi (Nat.mul u v)) 0
    (cond (Nat.blt (Nat.mul u n) lo) (ih (Nat.succ u))
      (Int.add (lineS lo hi f c u w v) (ih (Nat.succ u))))

def shapeS (lo hi : ℕ) (f : ℤ → ℕ → ℕ → ℤ) (w : List ℤ) (n : ℕ) (c : ℕ × ℕ) : ℤ :=
  cond (Nat.blt (Nat.mul (Nat.add c.1 n) (Nat.add c.2 n)) lo) 0
    (cond (Nat.beq c.1 c.2) (pairS lo hi f w (Nat.succ c.2) (Nat.add c.2 n) w (Nat.succ c.1))
      (Int.add (pairS lo hi f w (Nat.succ c.2) (Nat.add c.2 n) w (Nat.succ c.1))
        (pairS lo hi f w (Nat.succ c.1) (Nat.add c.1 n) w (Nat.succ c.2))))

/-- The same sums over lists. -/
def sumOf (f : ℤ → ℕ → ℕ → ℤ) : List (ℤ × ℕ × ℕ) → ℤ
  | [] => 0
  | t::T => f t.1 t.2.1 t.2.2 + sumOf f T

theorem sumOf_append (f : ℤ → ℕ → ℕ → ℤ) (S T : List (ℤ × ℕ × ℕ)) :
    sumOf f (S ++ T) = sumOf f S + sumOf f T := by
  induction S with
  | nil => simp [sumOf]
  | cons t S ih => rw [List.cons_append, sumOf, sumOf, ih, add_assoc]

theorem line_products (c : ℤ) (u v : ℕ) (l : List ℤ) :
    ∀ t ∈ lineTerms c u v l, u*v ≤ t.2.1 ∧ t.2.1 ≤ u*(v+l.length) := by
  induction l generalizing v with
  | nil => intro t ht; exact absurd ht List.not_mem_nil
  | cons e l ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨le_rfl, Nat.mul_le_mul_left u (Nat.le_add_right _ _)⟩
    · obtain ⟨h1, h2⟩ := ih (v+1) t ht
      refine ⟨(Nat.mul_le_mul_left u (Nat.le_succ v)).trans h1, h2.trans (le_of_eq ?_)⟩
      rw [List.length_cons]; ring

theorem line_far {lo hi : ℕ} {c : ℤ} {u v : ℕ} {l : List ℤ} (h : hi ≤ u*v ∨ u*(v+l.length) < lo) :
    (lineTerms c u v l).filter (within lo hi) = [] := by
  rw [List.filter_eq_nil_iff]
  intro t ht
  obtain ⟨h1, h2⟩ := line_products c u v l t ht
  rw [within_iff]
  omega

theorem line_sum (lo hi : ℕ) (f : ℤ → ℕ → ℕ → ℤ) (c : ℤ) (u v : ℕ) (l : List ℤ) :
    lineS lo hi f c u l v = sumOf f ((lineTerms c u v l).filter (within lo hi)) := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih =>
    change cond (Nat.blt (u*v) lo) (lineS lo hi f c u l (v+1))
      (cond (Nat.blt (u*v) hi) (f (c*e) (u*v) v + lineS lo hi f c u l (v+1)) 0) = _
    rw [Bool.cond_eq_ite, Bool.cond_eq_ite]
    split
    · next h =>
      rw [Nat.blt_eq] at h
      rw [lineTerms, List.filter_cons_of_neg (by rw [within_iff]; simp only; omega), ih]
    · next h =>
      rw [Nat.blt_eq] at h
      split
      · next h' =>
        rw [Nat.blt_eq] at h'
        rw [lineTerms, List.filter_cons_of_pos (by rw [within_iff]; simp only; omega), ih, sumOf]
      · next h' =>
        rw [Nat.blt_eq] at h'
        rw [line_far (Or.inl (not_lt.mp h')), sumOf]

theorem pair_products (w : List ℤ) (v u : ℕ) (U : List ℤ) :
    ∀ t ∈ pairTerms w v u U, u*v ≤ t.2.1 ∧ t.2.1 ≤ (u+U.length)*(v+w.length) := by
  induction U generalizing u with
  | nil => intro t ht; exact absurd ht List.not_mem_nil
  | cons c U ih =>
    intro t ht
    rw [List.length_cons]
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨h1, h2⟩ := line_products c u v w t ht
      exact ⟨h1, h2.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
    · obtain ⟨h1, h2⟩ := ih (u+1) t ht
      exact ⟨(Nat.mul_le_mul_right v (Nat.le_succ u)).trans h1,
        h2.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem pair_far {lo hi : ℕ} {w : List ℤ} {v u : ℕ} {U : List ℤ}
    (h : hi ≤ u*v ∨ (u+U.length)*(v+w.length) < lo) : (pairTerms w v u U).filter (within lo hi) = [] := by
  rw [List.filter_eq_nil_iff]
  intro t ht
  obtain ⟨h1, h2⟩ := pair_products w v u U t ht
  rw [within_iff]
  omega

theorem pair_sum (lo hi : ℕ) (f : ℤ → ℕ → ℕ → ℤ) (w : List ℤ) (v u : ℕ) (U : List ℤ) :
    pairS lo hi f w v (v+w.length) U u = sumOf f ((pairTerms w v u U).filter (within lo hi)) := by
  induction U generalizing u with
  | nil => rfl
  | cons c U ih =>
    change cond (Nat.ble hi (u*v)) 0 (cond (Nat.blt (u*(v+w.length)) lo) (pairS lo hi f w v (v+w.length) U (u+1))
      (lineS lo hi f c u w v + pairS lo hi f w v (v+w.length) U (u+1))) = _
    rw [Bool.cond_eq_ite, Bool.cond_eq_ite]
    split
    · next h => rw [pair_far (Or.inl (Nat.ble_eq.mp h)), sumOf]
    rw [pairTerms, List.filter_append, sumOf_append, ih, line_sum]
    split
    · next h => rw [line_far (Or.inr (Nat.blt_eq.mp h)), sumOf, zero_add]
    · rfl

theorem shape_sum (lo hi d : ℕ) (f : ℤ → ℕ → ℕ → ℤ) (c : ℕ × ℕ) :
    shapeS lo hi f (beta d) (Nat.succ (beta d).length) c = sumOf f ((shapeTerms d c).filter (within lo hi)) := by
  have e : ∀ x, x + Nat.succ (beta d).length = x+1+(beta d).length := fun x => by omega
  change cond (Nat.blt ((c.1 + Nat.succ (beta d).length)*(c.2 + Nat.succ (beta d).length)) lo) 0
    (cond (Nat.beq c.1 c.2)
      (pairS lo hi f (beta d) (c.2+1) (c.2 + Nat.succ (beta d).length) (beta d) (c.1+1))
      (pairS lo hi f (beta d) (c.2+1) (c.2 + Nat.succ (beta d).length) (beta d) (c.1+1) +
        pairS lo hi f (beta d) (c.1+1) (c.1 + Nat.succ (beta d).length) (beta d) (c.2+1))) = _
  rw [e, e, pair_sum, pair_sum, shapeTerms, Bool.cond_eq_ite, Bool.cond_eq_ite]
  split
  · next far =>
    rw [Nat.blt_eq] at far
    have far' : (c.2+1+(beta d).length)*(c.1+1+(beta d).length) < lo := by rwa [Nat.mul_comm]
    split
    · rw [pair_far (Or.inr far), sumOf]
    · rw [List.filter_append, pair_far (Or.inr far), pair_far (Or.inr far'), List.nil_append, sumOf]
  by_cases h : c.1 = c.2
  · rw [ite_eq_left (Nat.beq_eq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (Nat.eq_of_beq_eq_true e)), ite_eq_right h, List.filter_append, sumOf_append]

/-- The indexed coefficients, with the products measured from `lo`. -/
def taggedIn (d K lo : ℕ) (T : List (ℤ × ℕ × ℕ)) : ℕ → List Obs → List (ℤ × ℕ)
  | _, [] => []
  | i, o::O => (T.map fun t => (t.1 * o.at d t.2.2, K*(t.2.1-lo)+i)) ++ taggedIn d K lo T (i+1) O

theorem cut_append (H c : ℕ) (S T : List (ℤ × ℕ)) : cut H c (S ++ T) = cut H c S ++ cut H c T := by
  induction S with
  | nil => rfl
  | cons t S ih =>
    rw [List.cons_append, cut, cut, ih]
    split <;> rfl

theorem scaled_le {K p i m : ℕ} (hi : i < K) : K*m ≤ K*p+i ↔ m ≤ p := by
  constructor
  · intro h
    by_contra no
    have := Nat.mul_le_mul_left K (show p+1 ≤ m by omega)
    rw [Nat.mul_add] at this
    omega
  · intro h
    exact (Nat.mul_le_mul_left K h).trans (Nat.le_add_right _ _)

theorem cut_one (d K h c : ℕ) {i : ℕ} (hi : i < K) (o : Obs) (T : List (ℤ × ℕ × ℕ)) :
    cut (K*h) c (T.map fun t => (t.1 * o.at d t.2.2, K*t.2.1+i)) =
      (T.filter (within (c*h) ((c+1)*h))).map fun t => (t.1 * o.at d t.2.2, K*(t.2.1-c*h)+i) := by
  have e : ∀ m, m*(K*h) = K*(m*h) := fun m => by ring
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.map_cons, cut, ih]
    have iff1 : (Nat.ble (c*(K*h)) (K*t.2.1+i) && Nat.blt (K*t.2.1+i) ((c+1)*(K*h))) = true ↔
        within (c*h) ((c+1)*h) t = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, within_iff, e, e, scaled_le hi, ← not_le, ← not_le,
        scaled_le hi]
    by_cases w : within (c*h) ((c+1)*h) t = true
    · rw [ite_eq_left (iff1.mpr w), List.filter_cons_of_pos w, List.map_cons]
      congr 2
      have := (within_iff.mp w).1
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le this
      rw [hx, e, Nat.add_sub_cancel_left, Nat.mul_add]
      omega
    · rw [ite_eq_right (fun e => w (iff1.mp e)), List.filter_cons_of_neg w]

theorem cut_tagged (d K h c : ℕ) (T : List (ℤ × ℕ × ℕ)) (O : List Obs) {i : ℕ} (hi : i + O.length ≤ K) :
    cut (K*h) c (tagged d K T i O) = taggedIn d K (c*h) (T.filter (within (c*h) ((c+1)*h))) i O := by
  induction O generalizing i with
  | nil => rfl
  | cons o O ih =>
    rw [List.length_cons] at hi
    rw [tagged, taggedIn, cut_append, cut_one d K h c (by omega), ih (by omega)]

theorem pack_append (Z : ℕ) (S T : List (ℤ × ℕ)) : pack Z (S ++ T) = pack Z S + pack Z T := by
  induction S with
  | nil => simp [pack]
  | cons t S ih => rw [List.cons_append, pack, pack, ih, add_assoc]

theorem pack_sum (Z d K lo : ℕ) (T : List (ℤ × ℕ × ℕ)) (O : List Obs) (i : ℕ) :
    pack Z (taggedIn d K lo T i O) = sumOf (fun a p v => Int.mul a (atS d K Z (Nat.sub p lo) v O i)) T := by
  induction O generalizing i with
  | nil =>
    rw [taggedIn, pack]
    induction T with
    | nil => rfl
    | cons t T ih => rw [sumOf, ← ih]; change (0 : ℤ) = t.1 * 0 + 0; ring
  | cons o O ih =>
    rw [taggedIn, pack_append, ih (i+1)]
    clear ih
    induction T with
    | nil => rfl
    | cons t T ihT =>
      rw [sumOf, sumOf, ← ihT, List.map_cons, pack]
      change t.1 * o.at d t.2.2 * ((Z^(K*(t.2.1-lo)+i) : ℕ) : ℤ) + _ +
        (t.1 * atS d K Z (t.2.1-lo) t.2.2 O (i+1) + _) =
        t.1 * (o.at d t.2.2 * ((Z^(K*(t.2.1-lo)+i) : ℕ) : ℤ) + atS d K Z (t.2.1-lo) t.2.2 O (i+1)) + (_ + _)
      ring

/-- The packed integers of one window. -/
def packsIn (Z d : ℕ) (O : List Obs) (h c : ℕ) (B : List (ℕ × ℕ)) : List ℤ :=
  B.map fun b => shapeS (c*h) ((c+1)*h)
    (fun a p v => Int.mul a (atS d O.length Z (Nat.sub p (c*h)) v O 0)) (beta d) (Nat.succ (beta d).length) b

theorem packs_in (Z d : ℕ) (O : List Obs) (h c : ℕ) (B : List (ℕ × ℕ)) :
    packsIn Z d O h c B = packs Z (O.length*h) c (lists d O B) := by
  rw [packsIn, packs, lists, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  rw [Function.comp_apply, cut_tagged d _ h c _ O (by omega), pack_sum, shape_sum]

/-- `dotp` in the short form. -/
def dotS (l : List ℤ) : ℕ → List (ℕ × ℤ) → ℤ :=
  l.rec (fun _ _ => 0) fun x _ ih k L => L.rec 0 fun e T _ =>
    cond (Nat.beq e.1 k) (Int.add (Int.mul e.2 x) (ih (Nat.succ k) T)) (ih (Nat.succ k) (e::T))

theorem dotS_eq (l : List ℤ) (k : ℕ) (L : List (ℕ × ℤ)) : dotS l k L = dotp k l L := by
  induction l generalizing k L with
  | nil => rfl
  | cons x l ih =>
    cases L with
    | nil => rfl
    | cons e L =>
      change cond (Nat.beq e.1 k) (e.2 * x + dotS l (k+1) L) (dotS l (k+1) (e::L)) = _
      rw [ih, ih, dotp, Bool.cond_eq_ite]
      by_cases h : e.1 = k
      · rw [ite_eq_left (Nat.beq_eq.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun e => h (Nat.eq_of_beq_eq_true e)), ite_eq_right h]

/-- `ledPiece` and `voidPiece` with the short scalar product. -/
def ledFast (Z A H c : ℕ) (P : List ℤ) (E : List (ℕ × List (ℕ × ℤ))) : Bool :=
  E.all fun e => Nat.ble (2*(size e.2*A)+1) Z && (Nat.ble ((c+1)*H) e.1 || piece Z H c e.1 (dotS P 0 e.2).natAbs)

def voidFast (Z A : ℕ) (P : List ℤ) (E : List (ℕ × List (ℕ × ℤ))) : Bool :=
  E.all fun e => Nat.ble (2*(size e.2*A)+1) Z && Nat.beq (dotS P 0 e.2).natAbs 0

theorem ledFast_eq (Z A H c : ℕ) (P : List ℤ) (E : List (ℕ × List (ℕ × ℤ))) :
    ledFast Z A H c P E = ledPiece Z A H c P E := by simp only [ledFast, ledPiece, dotS_eq]

theorem voidFast_eq (Z A : ℕ) (P : List ℤ) (E : List (ℕ × List (ℕ × ℤ))) :
    voidFast Z A P E = voidPiece Z A P E := by simp only [voidFast, voidPiece, dotS_eq]

theorem led_window {d M A Z h N : ℕ} {O : List Obs} {B : List (ℕ × ℕ)} {E : List (ℕ × List (ℕ × ℤ))}
    (r : ready d M A O B = true) (pos : 0 < O.length*h) (cover : M ≤ N*h) (up : rising 0 E = true)
    (inside : (E.all fun e => Nat.blt e.1 (N*(O.length*h))) = true)
    (check : ∀ c < N, ledFast Z A (O.length*h) c (packsIn Z d O h c B) E = true) : Led (lists d O B) E :=
  led_sound (N := N) (ready_bounded r) pos
    ((Nat.mul_le_mul_left O.length cover).trans (le_of_eq (by ring))) up inside
    fun c hc => by rw [← packs_in, ← ledFast_eq]; exact check c hc

theorem void_window {d M A Z h N : ℕ} {O : List Obs} {B : List (ℕ × ℕ)} {E : List (ℕ × List (ℕ × ℤ))}
    (r : ready d M A O B = true) (pos : 0 < O.length*h) (cover : M ≤ N*h)
    (check : ∀ c < N, voidFast Z A (packsIn Z d O h c B) E = true) : Void (lists d O B) E :=
  void_sound (N := N) (ready_bounded r) pos
    ((Nat.mul_le_mul_left O.length cover).trans (le_of_eq (by ring)))
    fun c hc => by rw [← packs_in, ← voidFast_eq]; exact check c hc

/-- The bounds for `k` cells at a time. -/
theorem ready_parts {d M A k n : ℕ} {O : List Obs} {B : List (ℕ × ℕ)} (len : B.length ≤ n*k)
    (check : ∀ j < n, ready d M A O ((B.drop (j*k)).take k) = true) : ready d M A O B = true := by
  have split : ∀ b ∈ B, ∃ j < n, b ∈ (B.drop (j*k)).take k := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have pos : 0 < k := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at len; omega
    have e : (i/k)*k + i%k = i := by rw [Nat.mul_comm, Nat.div_add_mod]
    have lt := Nat.mod_lt i pos
    refine ⟨i/k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), List.mem_iff_getElem.mpr ⟨i%k, ?_, ?_⟩⟩
    · rw [List.length_take, List.length_drop]; omega
    · rw [List.getElem_take, List.getElem_drop]
      simp only [e]
  rw [ready, Bool.and_eq_true, fits, bounded, List.all_eq_true, List.all_eq_true]
  constructor
  · intro b hb
    obtain ⟨j, hj, mem⟩ := split b hb
    have h := check j hj
    rw [ready, Bool.and_eq_true, fits, List.all_eq_true] at h
    exact h.1 b mem
  · intro S hS
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hS
    obtain ⟨j, hj, mem⟩ := split b hb
    have h := check j hj
    rw [ready, Bool.and_eq_true, bounded, List.all_eq_true] at h
    exact h.2 _ (List.mem_map_of_mem mem)

theorem led_append {Z A H c : ℕ} {P : List ℤ} {E F : List (ℕ × List (ℕ × ℤ))}
    (h : ledFast Z A H c P E = true) (h' : ledFast Z A H c P F = true) :
    ledFast Z A H c P (E ++ F) = true := by
  rw [ledFast, List.all_append, Bool.and_eq_true]
  exact ⟨h, h'⟩

theorem void_append {Z A : ℕ} {P : List ℤ} {E F : List (ℕ × List (ℕ × ℤ))}
    (h : voidFast Z A P E = true) (h' : voidFast Z A P F = true) : voidFast Z A P (E ++ F) = true := by
  rw [voidFast, List.all_append, Bool.and_eq_true]
  exact ⟨h, h'⟩

end SignProjection.Spanning.Tables
