module

public import Review.BinaryProductProof.SpanningObserve

@[expose] public section

/-! # Certificates for ranks

The coefficients of an observation are the digits of one integer to a large base `Z`. So one
comparison finds the largest index with a nonzero coefficient, and one more shows that all vanish. -/

namespace SignProjection.Spanning.Tables

open Finset

/-! ## Digits -/

theorem digits_small {C : ℕ → ℤ} {B Z : ℕ} (hC : ∀ q, |C q| ≤ B) (hZ : 2*B+1 ≤ Z) (t : ℕ) :
    2 * |∑ q ∈ range t, C q * (Z : ℤ)^q| < (Z : ℤ)^t := by
  have hZ' : (2 : ℤ)*B+1 ≤ Z := by exact_mod_cast hZ
  induction t with
  | zero => simp
  | succ t ih =>
    have pos : (0 : ℤ) < (Z : ℤ)^t := pow_pos (by omega) t
    rw [sum_range_succ, pow_succ]
    have h1 := abs_add_le (∑ q ∈ range t, C q * (Z : ℤ)^q) (C t * (Z : ℤ)^t)
    have h2 : |C t * (Z : ℤ)^t| ≤ B * (Z : ℤ)^t := by
      rw [abs_mul, abs_of_pos pos]
      exact mul_le_mul_of_nonneg_right (hC t) pos.le
    nlinarith

theorem digits_top {C : ℕ → ℤ} {B Z : ℕ} (hC : ∀ q, |C q| ≤ B) (hZ : 2*B+1 ≤ Z) {s : ℕ} (hs : C s ≠ 0) :
    (Z : ℤ)^s < 2 * |∑ q ∈ range (s+1), C q * (Z : ℤ)^q| := by
  have small := digits_small hC hZ s
  have pos : (0 : ℤ) < (Z : ℤ)^s := pow_pos (by omega) s
  rw [sum_range_succ]
  have h2 : (Z : ℤ)^s ≤ |C s * (Z : ℤ)^s| := by
    rw [abs_mul, abs_of_pos pos]
    exact le_mul_of_one_le_left pos.le (Int.one_le_abs hs)
  have h3 : |C s * (Z : ℤ)^s| ≤ |∑ q ∈ range s, C q * (Z : ℤ)^q + C s * (Z : ℤ)^s| +
      |∑ q ∈ range s, C q * (Z : ℤ)^q| := by
    have := abs_sub (∑ q ∈ range s, C q * (Z : ℤ)^q + C s * (Z : ℤ)^s) (∑ q ∈ range s, C q * (Z : ℤ)^q)
    rwa [add_sub_cancel_left] at this
  linarith

theorem digits_last {C : ℕ → ℤ} {Q : ℕ} (hQ : ∀ q, Q ≤ q → C q = 0) {t : ℕ} (ht : C t ≠ 0) :
    ∃ s, t ≤ s ∧ s < Q ∧ C s ≠ 0 ∧ ∀ q, s < q → C q = 0 := by
  classical
  have tQ : t < Q := by by_contra h; exact ht (hQ t (not_lt.mp h))
  let T := (range Q).filter fun q => C q ≠ 0
  have ne : T.Nonempty := ⟨t, mem_filter.mpr ⟨mem_range.mpr tQ, ht⟩⟩
  have h := mem_filter.mp (T.max'_mem ne)
  refine ⟨T.max' ne, T.le_max' t (mem_filter.mpr ⟨mem_range.mpr tQ, ht⟩), mem_range.mp h.1, h.2, fun q lt => ?_⟩
  by_contra no
  have qQ : q < Q := by by_contra h; exact no (hQ q (not_lt.mp h))
  exact absurd (T.le_max' q (mem_filter.mpr ⟨mem_range.mpr qQ, no⟩)) (not_le.mpr lt)

theorem digits_cut {C : ℕ → ℤ} {Q s : ℕ} (sQ : s < Q) (h : ∀ q, s < q → C q = 0) (Z : ℕ) :
    ∑ q ∈ range Q, C q * (Z : ℤ)^q = ∑ q ∈ range (s+1), C q * (Z : ℤ)^q := by
  symm
  refine sum_subset (range_subset_range.mpr sQ) fun q _ hq => ?_
  rw [h q (by have := mem_range.not.mp hq; omega), zero_mul]

theorem digits_zero {C : ℕ → ℤ} {B Z Q : ℕ} (hC : ∀ q, |C q| ≤ B) (hZ : 2*B+1 ≤ Z)
    (hQ : ∀ q, Q ≤ q → C q = 0) (h : ∑ q ∈ range Q, C q * (Z : ℤ)^q = 0) (q : ℕ) : C q = 0 := by
  by_contra no
  obtain ⟨s, -, sQ, hs, above⟩ := digits_last hQ no
  have top := digits_top hC hZ hs
  rw [← digits_cut sQ above, h, abs_zero, mul_zero] at top
  exact absurd top (not_lt.mpr (pow_nonneg (Int.natCast_nonneg Z) s))

theorem digits_lead {C : ℕ → ℤ} {B Z Q t : ℕ} (hC : ∀ q, |C q| ≤ B) (hZ : 2*B+1 ≤ Z)
    (hQ : ∀ q, Q ≤ q → C q = 0) (h1 : (Z : ℤ)^t ≤ 2 * |∑ q ∈ range Q, C q * (Z : ℤ)^q|)
    (h2 : 2 * |∑ q ∈ range Q, C q * (Z : ℤ)^q| < (Z : ℤ)^(t+1)) : C t ≠ 0 ∧ ∀ q, t < q → C q = 0 := by
  have hZ1 : (1 : ℤ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
  have above : ∀ q, t < q → C q = 0 := by
    intro q lt
    by_contra no
    obtain ⟨s, qs, sQ, hs, above⟩ := digits_last hQ no
    have top := digits_top hC hZ hs
    rw [← digits_cut sQ above] at top
    have := pow_le_pow_right₀ hZ1 (show t+1 ≤ s by omega)
    linarith
  refine ⟨fun zero => ?_, above⟩
  have cut : ∑ q ∈ range Q, C q * (Z : ℤ)^q = ∑ q ∈ range t, C q * (Z : ℤ)^q := by
    have big : ∑ q ∈ range Q, C q * (Z : ℤ)^q = ∑ q ∈ range (Q+t), C q * (Z : ℤ)^q :=
      sum_subset (range_subset_range.mpr (by omega)) fun q _ hq => by
        rw [hQ q (by simpa using hq), zero_mul]
    rw [big]
    symm
    refine sum_subset (range_subset_range.mpr (by omega)) fun q _ hq => ?_
    have hq := mem_range.not.mp hq
    rcases (show t = q ∨ t < q by omega) with rfl | lt
    · rw [zero, zero_mul]
    · rw [above q lt, zero_mul]
  rw [cut] at h1
  exact absurd (digits_small hC hZ t) (not_lt.mpr h1)

/-! ## Lists of indexed coefficients -/

def coef (q : ℕ) : List (ℤ × ℕ) → ℤ
  | [] => 0
  | t::S => (if t.2 = q then t.1 else 0) + coef q S

def pack (Z : ℕ) : List (ℤ × ℕ) → ℤ
  | [] => 0
  | t::S => t.1 * (Z^t.2 : ℕ) + pack Z S

/-- The sum of absolute values. -/
def norm : List (ℤ × ℕ) → ℕ
  | [] => 0
  | t::S => t.1.natAbs + norm S

def below (Q : ℕ) : List (ℤ × ℕ) → Bool
  | [] => true
  | t::S => Nat.blt t.2 Q && below Q S

theorem coef_append (q : ℕ) (S T : List (ℤ × ℕ)) : coef q (S ++ T) = coef q S + coef q T := by
  induction S with
  | nil => simp [coef]
  | cons t S ih => rw [List.cons_append, coef, coef, ih, add_assoc]

theorem coef_le (q : ℕ) (S : List (ℤ × ℕ)) : |coef q S| ≤ norm S := by
  induction S with
  | nil => simp [coef, norm]
  | cons t S ih =>
    rw [coef, norm, Nat.cast_add, Int.natCast_natAbs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _

theorem coef_far {Q : ℕ} {S : List (ℤ × ℕ)} (h : below Q S = true) {q : ℕ} (hq : Q ≤ q) : coef q S = 0 := by
  induction S with
  | nil => rfl
  | cons t S ih =>
    rw [below, Bool.and_eq_true, Nat.blt_eq] at h
    rw [coef, ih h.2, ite_eq_right (by omega), add_zero]

theorem pack_eq {Q : ℕ} {S : List (ℤ × ℕ)} (h : below Q S = true) (Z : ℕ) :
    pack Z S = ∑ q ∈ range Q, coef q S * (Z : ℤ)^q := by
  induction S with
  | nil => simp [pack, coef]
  | cons t S ih =>
    rw [below, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [pack, coef, add_mul, sum_add_distrib]
    rw [ih h.2]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr h.1)]
    push_cast; rfl

/-! ## Combinations -/

/-- The combination of the elements of a list with coefficients at increasing positions. -/
def comb {M : Type*} [AddCommGroup M] : ℕ → List M → List (ℕ × ℤ) → M
  | _, [], _ => 0
  | _, _::_, [] => 0
  | k, x::l, e::L => if e.1 = k then e.2 • x + comb (k+1) l L else comb (k+1) l (e::L)

/-- The same for integers, for the kernel. -/
def dotp : ℕ → List ℤ → List (ℕ × ℤ) → ℤ
  | _, [], _ => 0
  | _, _::_, [] => 0
  | k, x::l, e::L => if e.1 = k then e.2 * x + dotp (k+1) l L else dotp (k+1) l (e::L)

def size : List (ℕ × ℤ) → ℕ
  | [] => 0
  | e::L => e.2.natAbs + size L

theorem dotp_eq (k : ℕ) (l : List ℤ) (L : List (ℕ × ℤ)) : dotp k l L = comb k l L := by
  induction l generalizing k L with
  | nil => rfl
  | cons x l ih =>
    cases L with
    | nil => rfl
    | cons e L => rw [dotp, comb, ih, ih, smul_eq_mul]

theorem comb_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N) (k : ℕ) (l : List M)
    (L : List (ℕ × ℤ)) : φ (comb k l L) = comb k (l.map φ) L := by
  induction l generalizing k L with
  | nil => exact map_zero φ
  | cons x l ih =>
    cases L with
    | nil => exact map_zero φ
    | cons e L =>
      rw [List.map_cons, comb, comb]
      split
      · rw [map_add, map_zsmul, ih]
      · exact ih _ _

theorem comb_mem {M : Type*} [AddCommGroup M] (V : AddSubgroup M) (k : ℕ) (l : List M) (L : List (ℕ × ℤ))
    (h : ∀ x ∈ l, x ∈ V) : comb k l L ∈ V := by
  induction l generalizing k L with
  | nil => exact V.zero_mem
  | cons x l ih =>
    have h' : ∀ y ∈ l, y ∈ V := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases L with
    | nil => exact V.zero_mem
    | cons e L =>
      rw [comb]
      split
      · exact V.add_mem (V.zsmul_mem (h x List.mem_cons_self) _) (ih _ _ h')
      · exact ih _ _ h'

/-- The coefficients of a combination of lists. -/
def total (SS : List (List (ℤ × ℕ))) (L : List (ℕ × ℤ)) : ℕ → ℤ := comb 0 (SS.map fun S q => coef q S) L

theorem total_at (SS : List (List (ℤ × ℕ))) (L : List (ℕ × ℤ)) (q : ℕ) :
    total SS L q = comb 0 (SS.map (coef q)) L := by
  have h := comb_map (Pi.evalAddMonoidHom (fun _ : ℕ => ℤ) q) 0 (SS.map fun S q => coef q S) L
  rw [List.map_map] at h
  exact h

theorem comb_le {B : ℕ} (k : ℕ) (l : List ℤ) (L : List (ℕ × ℤ)) (h : ∀ x ∈ l, |x| ≤ B) :
    |comb k l L| ≤ (size L * B : ℕ) := by
  induction l generalizing k L with
  | nil => rw [comb, abs_zero]; exact Int.natCast_nonneg _
  | cons x l ih =>
    have h' : ∀ y ∈ l, |y| ≤ B := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases L with
    | nil => rw [comb, abs_zero]; exact Int.natCast_nonneg _
    | cons e L =>
      rw [comb]
      split
      · refine (abs_add_le _ _).trans ?_
        rw [size, Nat.add_mul, Nat.cast_add]
        refine add_le_add ?_ (ih _ _ h')
        rw [smul_eq_mul, abs_mul, Nat.cast_mul, Int.natCast_natAbs]
        exact mul_le_mul_of_nonneg_left (h x List.mem_cons_self) (abs_nonneg _)
      · exact ih _ _ h'

/-- All lists have indices below `Q` and norm at most `B`. -/
def bounded (Q B : ℕ) (SS : List (List (ℤ × ℕ))) : Bool := SS.all fun S => below Q S && Nat.ble (norm S) B

theorem bounded_mem {Q B : ℕ} {SS : List (List (ℤ × ℕ))} (h : bounded Q B SS = true) {S : List (ℤ × ℕ)}
    (hS : S ∈ SS) : below Q S = true ∧ norm S ≤ B := by
  rw [bounded, List.all_eq_true] at h
  have := h S hS
  rwa [Bool.and_eq_true, Nat.ble_eq] at this

theorem total_le {Q B : ℕ} {SS : List (List (ℤ × ℕ))} (h : bounded Q B SS = true) (L : List (ℕ × ℤ)) (q : ℕ) :
    |total SS L q| ≤ (size L * B : ℕ) := by
  rw [total_at]
  refine comb_le 0 _ L fun x hx => ?_
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
  exact (coef_le q S).trans (by exact_mod_cast (bounded_mem h hS).2)

theorem comb_zero (k : ℕ) (l : List ℤ) (L : List (ℕ × ℤ)) (h : ∀ x ∈ l, x = 0) : comb k l L = 0 := by
  have := comb_le (B := 0) k l L fun x hx => by rw [h x hx]; simp
  rw [mul_zero] at this
  exact abs_nonpos_iff.mp this

theorem total_far {Q B : ℕ} {SS : List (List (ℤ × ℕ))} (h : bounded Q B SS = true) (L : List (ℕ × ℤ)) {q : ℕ}
    (hq : Q ≤ q) : total SS L q = 0 := by
  rw [total_at]
  refine comb_zero 0 _ L fun x hx => ?_
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
  exact coef_far (bounded_mem h hS).1 hq

theorem comb_sum (c : ℕ → List (ℤ × ℕ) → ℤ) (r : Finset ℕ) (k : ℕ) (SS : List (List (ℤ × ℕ))) (L : List (ℕ × ℤ)) :
    comb k (SS.map fun S => ∑ q ∈ r, c q S) L = ∑ q ∈ r, comb k (SS.map (c q)) L := by
  induction SS generalizing k L with
  | nil => simp [comb]
  | cons S SS ih =>
    cases L with
    | nil => simp [comb]
    | cons e L =>
      simp only [List.map_cons, comb]
      split
      · rw [ih, sum_add_distrib, smul_sum]
      · exact ih _ _

theorem comb_scale (c : ℤ) (k : ℕ) (l : List ℤ) (L : List (ℕ × ℤ)) :
    comb k (l.map fun x => x * c) L = comb k l L * c := (comb_map (AddMonoidHom.mulRight c) k l L).symm

theorem dotp_total {Q B : ℕ} {SS : List (List (ℤ × ℕ))} (h : bounded Q B SS = true) (Z : ℕ) (L : List (ℕ × ℤ)) :
    dotp 0 (SS.map (pack Z)) L = ∑ q ∈ range Q, total SS L q * (Z : ℤ)^q := by
  have e : SS.map (pack Z) = SS.map fun S => ∑ q ∈ range Q, coef q S * (Z : ℤ)^q :=
    List.map_congr_left fun S hS => pack_eq (bounded_mem h hS).1 Z
  rw [dotp_eq, e, comb_sum (fun q S => coef q S * (Z : ℤ)^q)]
  refine sum_congr rfl fun q _ => ?_
  rw [total_at, ← comb_scale, List.map_map]
  rfl

/-! ## The checks -/

/-- The packed combination has its largest index at `t`, for increasing `t`. -/
def leads (Z B : ℕ) (packs : List ℤ) : ℕ → List (ℕ × List (ℕ × ℤ)) → Bool
  | _, [] => true
  | k, e::l => Nat.ble k e.1 && Nat.ble (2 * (size e.2 * B) + 1) Z &&
      Nat.ble (Z^e.1) (2 * (dotp 0 packs e.2).natAbs) && Nat.blt (2 * (dotp 0 packs e.2).natAbs) (Z^(e.1+1)) &&
      leads Z B packs (e.1+1) l

def vanish (Z B : ℕ) (packs : List ℤ) (l : List (ℕ × List (ℕ × ℤ))) : Bool :=
  l.all fun e => Nat.ble (2 * (size e.2 * B) + 1) Z && Nat.beq (dotp 0 packs e.2).natAbs 0

theorem vanish_sound {Z Q B : ℕ} {SS : List (List (ℤ × ℕ))} (hb : bounded Q B SS = true)
    {l : List (ℕ × List (ℕ × ℤ))} (h : vanish Z B (SS.map (pack Z)) l = true) {e : ℕ × List (ℕ × ℤ)} (he : e ∈ l)
    (q : ℕ) : total SS e.2 q = 0 := by
  rw [vanish, List.all_eq_true] at h
  have h := h e he
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  have z := Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h.2)
  rw [dotp_total hb] at z
  exact digits_zero (total_le hb e.2) h.1 (fun q => total_far hb e.2) z q

theorem leads_sound {Z Q B : ℕ} {SS : List (List (ℤ × ℕ))} (hb : bounded Q B SS = true)
    {l : List (ℕ × List (ℕ × ℤ))} {k : ℕ} (h : leads Z B (SS.map (pack Z)) k l = true) :
    (∀ e ∈ l, k ≤ e.1 ∧ total SS e.2 e.1 ≠ 0 ∧ ∀ q, e.1 < q → total SS e.2 q = 0) ∧
      l.Pairwise fun e e' => e.1 < e'.1 := by
  induction l generalizing k with
  | nil => exact ⟨fun e he => absurd he List.not_mem_nil, List.Pairwise.nil⟩
  | cons e l ih =>
    rw [leads, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq,
      Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨hk, hz⟩, h1⟩, h2⟩, h3⟩ := h
    obtain ⟨i1, i2⟩ := ih h3
    have cast : ∀ x : ℤ, ((2 * x.natAbs : ℕ) : ℤ) = 2 * |x| := fun x => by
      rw [Nat.cast_mul, Int.natCast_natAbs]; rfl
    have h1 : (Z : ℤ)^e.1 ≤ 2 * |∑ q ∈ range Q, total SS e.2 q * (Z : ℤ)^q| := by
      rw [← dotp_total hb, ← cast]; exact_mod_cast h1
    have h2 : 2 * |∑ q ∈ range Q, total SS e.2 q * (Z : ℤ)^q| < (Z : ℤ)^(e.1+1) := by
      rw [← dotp_total hb, ← cast]; exact_mod_cast h2
    have lead := digits_lead (total_le hb e.2) hz (fun q => total_far hb e.2) h1 h2
    refine ⟨fun e' he' => ?_, List.Pairwise.cons (fun e' he' => (i1 e' he').1) i2⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨hk, lead⟩
    · exact ⟨by have := (i1 e' he').1; omega, (i1 e' he').2⟩

/-- Every combination has its own index as the largest one, and these indices increase. -/
def Led (SS : List (List (ℤ × ℕ))) (E : List (ℕ × List (ℕ × ℤ))) : Prop :=
  (∀ e ∈ E, total SS e.2 e.1 ≠ 0 ∧ ∀ q, e.1 < q → total SS e.2 q = 0) ∧ E.Pairwise fun e e' => e.1 < e'.1

/-- Every combination vanishes. -/
def Void (SS : List (List (ℤ × ℕ))) (E : List (ℕ × List (ℕ × ℤ))) : Prop :=
  ∀ e ∈ E, ∀ q, total SS e.2 q = 0

/-! ## Checks in pieces

The indices are cut into pieces of length `H`. Each piece needs shorter integers. -/

/-- The indices from `c H` to `(c+1) H - 1`, measured from `c H`. -/
def cut (H c : ℕ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => []
  | t::S => if Nat.ble (c*H) t.2 && Nat.blt t.2 ((c+1)*H) then (t.1, t.2 - c*H) :: cut H c S else cut H c S

theorem cut_coef (H c : ℕ) (S : List (ℤ × ℕ)) {q : ℕ} (hq : q < H) : coef q (cut H c S) = coef (c*H+q) S := by
  induction S with
  | nil => rfl
  | cons t S ih =>
    rw [cut, coef]
    split
    · next h =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      rw [coef, ih]
      congr 1
      by_cases e : t.2 = c*H+q
      · rw [ite_eq_left (by omega), ite_eq_left e]
      · rw [ite_eq_right (by omega), ite_eq_right e]
    · next h =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_mul, one_mul] at h
      rw [ih, ite_eq_right (by omega), zero_add]

theorem cut_norm (H c : ℕ) (S : List (ℤ × ℕ)) : below H (cut H c S) = true ∧ norm (cut H c S) ≤ norm S := by
  induction S with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons t S ih =>
    rw [cut, norm]
    split
    · next h =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_mul, one_mul] at h
      refine ⟨?_, ?_⟩
      · rw [below, Bool.and_eq_true, Nat.blt_eq]
        exact ⟨by simp only; omega, ih.1⟩
      · rw [norm]
        exact Nat.add_le_add_left ih.2 _
    · exact ⟨ih.1, ih.2.trans (Nat.le_add_left _ _)⟩

theorem cut_total (H c : ℕ) (SS : List (List (ℤ × ℕ))) (L : List (ℕ × ℤ)) {q : ℕ} (hq : q < H) :
    total (SS.map (cut H c)) L q = total SS L (c*H+q) := by
  rw [total_at, total_at, List.map_map]
  congr 1
  exact List.map_congr_left fun S _ => cut_coef H c S hq

theorem cut_bounded {Q A H : ℕ} (c : ℕ) {SS : List (List (ℤ × ℕ))} (h : bounded Q A SS = true) :
    bounded H A (SS.map (cut H c)) = true := by
  rw [bounded, List.all_eq_true]
  intro S' hS'
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hS'
  rw [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨(cut_norm H c S).1, (cut_norm H c S).2.trans (bounded_mem h hS).2⟩

/-- The packed integers of piece `c`. -/
def packs (Z H c : ℕ) (SS : List (List (ℤ × ℕ))) : List ℤ := SS.map fun S => pack Z (cut H c S)

/-- Piece `c` of a combination with largest index `t`. -/
def piece (Z H c t : ℕ) (x : ℕ) : Bool :=
  if Nat.blt t (c*H) then Nat.beq x 0
  else if Nat.blt t ((c+1)*H) then Nat.ble (Z^(t-c*H)) (2*x) && Nat.blt (2*x) (Z^(t-c*H+1))
  else true

def ledPiece (Z A H c : ℕ) (P : List ℤ) (E : List (ℕ × List (ℕ × ℤ))) : Bool :=
  E.all fun e => Nat.ble (2*(size e.2*A)+1) Z && (Nat.ble ((c+1)*H) e.1 || piece Z H c e.1 (dotp 0 P e.2).natAbs)

def voidPiece (Z A : ℕ) (P : List ℤ) (E : List (ℕ × List (ℕ × ℤ))) : Bool :=
  E.all fun e => Nat.ble (2*(size e.2*A)+1) Z && Nat.beq (dotp 0 P e.2).natAbs 0

def rising : ℕ → List (ℕ × List (ℕ × ℤ)) → Bool
  | _, [] => true
  | k, e::E => Nat.ble k e.1 && rising (e.1+1) E

theorem rising_sound {k : ℕ} {E : List (ℕ × List (ℕ × ℤ))} (h : rising k E = true) :
    (∀ e ∈ E, k ≤ e.1) ∧ E.Pairwise fun e e' => e.1 < e'.1 := by
  induction E generalizing k with
  | nil => exact ⟨fun e he => absurd he List.not_mem_nil, List.Pairwise.nil⟩
  | cons e E ih =>
    rw [rising, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨i1, i2⟩ := ih h.2
    refine ⟨fun e' he' => ?_, List.Pairwise.cons (fun e' he' => i1 e' he') i2⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h.1
    · have := i1 e' he'; omega

theorem packs_total {Q A Z H : ℕ} (c : ℕ) {SS : List (List (ℤ × ℕ))} (hb : bounded Q A SS = true)
    (L : List (ℕ × ℤ)) :
    dotp 0 (packs Z H c SS) L = ∑ q ∈ range H, total (SS.map (cut H c)) L q * (Z : ℤ)^q := by
  rw [← dotp_total (cut_bounded c hb), List.map_map]
  rfl

theorem index_split {H q : ℕ} (hH : 0 < H) : q = (q/H)*H + q%H ∧ q%H < H :=
  ⟨by rw [Nat.mul_comm, Nat.div_add_mod], Nat.mod_lt _ hH⟩

theorem void_sound {Z Q A H N : ℕ} {SS : List (List (ℤ × ℕ))} (hb : bounded Q A SS = true) (hH : 0 < H)
    (cover : Q ≤ N*H) {E : List (ℕ × List (ℕ × ℤ))}
    (h : ∀ c < N, voidPiece Z A (packs Z H c SS) E = true) : Void SS E := by
  intro e he q
  by_cases far : Q ≤ q
  · exact total_far hb e.2 far
  obtain ⟨e1, e2⟩ := index_split (q := q) hH
  have hc : q/H < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have h := h _ hc
  rw [voidPiece, List.all_eq_true] at h
  have h := h e he
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  have z := Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h.2)
  rw [packs_total _ hb] at z
  have b := cut_bounded (H := H) (q/H) hb
  have := digits_zero (total_le b e.2) h.1 (fun q => total_far b e.2) z (q%H)
  rwa [cut_total H _ SS e.2 e2, ← e1] at this

theorem led_sound {Z Q A H N : ℕ} {SS : List (List (ℤ × ℕ))} (hb : bounded Q A SS = true) (hH : 0 < H)
    (cover : Q ≤ N*H) {E : List (ℕ × List (ℕ × ℤ))} (up : rising 0 E = true)
    (inside : (E.all fun e => Nat.blt e.1 (N*H)) = true)
    (h : ∀ c < N, ledPiece Z A H c (packs Z H c SS) E = true) : Led SS E := by
  refine ⟨fun e he => ?_, (rising_sound up).2⟩
  have small : ∀ c < N, 2*(size e.2*A)+1 ≤ Z ∧ (e.1 < c*H → ∀ q < H, total SS e.2 (c*H+q) = 0) ∧
      (c*H ≤ e.1 → e.1 < (c+1)*H → total SS e.2 e.1 ≠ 0 ∧ ∀ q < H, e.1 < c*H+q → total SS e.2 (c*H+q) = 0) := by
    intro c hc
    have h := h c hc
    rw [ledPiece, List.all_eq_true] at h
    have h := h e he
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hz, h⟩ := h
    have b := cut_bounded (H := H) c hb
    have cast : ∀ x : ℤ, ((2 * x.natAbs : ℕ) : ℤ) = 2 * |x| := fun x => by
      rw [Nat.cast_mul, Int.natCast_natAbs]; rfl
    refine ⟨hz, fun lt q hq => ?_, fun le lt => ?_⟩
    · rw [Bool.or_eq_true, Nat.ble_eq, Nat.add_mul, one_mul] at h
      have h := h.resolve_left (by omega)
      rw [piece, ite_eq_left (Nat.blt_eq.mpr lt)] at h
      have z := Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)
      rw [packs_total _ hb] at z
      have := digits_zero (total_le b e.2) hz (fun q => total_far b e.2) z q
      rwa [cut_total H _ SS e.2 hq] at this
    · rw [Bool.or_eq_true, Nat.ble_eq] at h
      have h := h.resolve_left (by omega)
      rw [piece, ite_eq_right (by rw [Nat.blt_eq]; omega), ite_eq_left (Nat.blt_eq.mpr lt), Bool.and_eq_true,
        Nat.ble_eq, Nat.blt_eq] at h
      rw [Nat.add_mul, one_mul] at lt
      have h1 : (Z : ℤ)^(e.1-c*H) ≤ 2 * |∑ q ∈ range H, total (SS.map (cut H c)) e.2 q * (Z : ℤ)^q| := by
        rw [← packs_total _ hb, ← cast]; exact_mod_cast h.1
      have h2 : 2 * |∑ q ∈ range H, total (SS.map (cut H c)) e.2 q * (Z : ℤ)^q| < (Z : ℤ)^(e.1-c*H+1) := by
        rw [← packs_total _ hb, ← cast]; exact_mod_cast h.2
      obtain ⟨l1, l2⟩ := digits_lead (total_le b e.2) hz (fun q => total_far b e.2) h1 h2
      rw [cut_total H _ SS e.2 (by omega), show c*H+(e.1-c*H) = e.1 by omega] at l1
      refine ⟨l1, fun q hq above => ?_⟩
      have := l2 q (by omega)
      rwa [cut_total H _ SS e.2 hq] at this
  rw [List.all_eq_true] at inside
  have inN := Nat.blt_eq.mp (inside e he)
  obtain ⟨e1, e2⟩ := index_split (q := e.1) hH
  have hc : e.1/H < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inN)
  refine ⟨((small _ hc).2.2 (by omega) (by rw [Nat.add_mul, one_mul]; omega)).1, fun q lt => ?_⟩
  by_cases far : Q ≤ q
  · exact total_far hb e.2 far
  obtain ⟨q1, q2⟩ := index_split (q := q) hH
  have hq : q/H < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  rw [q1]
  rcases (Nat.div_le_div_right (c := H) lt.le).lt_or_eq with less | same
  · refine (small _ hq).2.1 ?_ _ q2
    have := Nat.mul_le_mul_right H (Nat.succ_le_of_lt less)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this
    omega
  · rw [same] at e1
    exact ((small _ hq).2.2 (by omega) (by rw [Nat.add_mul, one_mul]; omega)).2 _ q2 (by omega)

end SignProjection.Spanning.Tables
