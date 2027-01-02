module

public import Review.BallsLeadersProof.Main

@[expose] public section

/-! Proposition B.1: the table of two switches that share one line. -/

noncomputable section
namespace BallsLeaders
open Finset BallsWeights Filter Topology
open BallsSigns (Table)
open BallsConc (HalfFull errs Best mem_errs blocks switched Half Copy place tr all_rows Rect IsRect)
open scoped Classical
open BallsRect (A Q P z shared)

variable {r n h : ℕ}

/-- Two switches on X₀ that share exactly row 0. -/
def two (n : ℕ) : Table n := fun i k =>
  if ((i.val = 0 ∨ i.val = n / 2) ∧ (k.val = 0 ∨ k.val = n / 2)) ∨
     ((i.val = 0 ∨ i.val = n / 2 + 1) ∧ (k.val = 1 ∨ k.val = n / 2 + 1)) then !center n i k else center n i k

/-- Place the lines p x at the positions q x and keep the signs in the blocks. -/
theorem fit {m : ℕ} {s : Fin (2 * h) → Bool} (hs : 2 * #{i | s i = true} = 2 * h) (b : Bool) (p q : Fin m → Fin (2 * h))
    (hp : Function.Injective p) (hq : Function.Injective q) (hpq : ∀ x, (q x).val < h ↔ s (p x) = b) :
    ∃ e : Equiv.Perm (Fin (2 * h)), (∀ i, (e i).val < h ↔ s i = b) ∧ ∀ x, e (p x) = q x := by
  suffices H : ∀ S : Finset (Fin m), ∃ e : Equiv.Perm (Fin (2 * h)), (∀ i, (e i).val < h ↔ s i = b) ∧ ∀ x ∈ S, e (p x) = q x by
    obtain ⟨e, h1, h2⟩ := H univ; exact ⟨e, h1, fun x => h2 x (mem_univ x)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => obtain ⟨e, he⟩ := BallsConc.number hs b; exact ⟨e, he, by simp⟩
  | insert y S hy ih =>
    obtain ⟨e, h1, h2⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (p y)) (q y)), fun i => ?_, fun x hx => ?_⟩
    · rw [← h1 i, Equiv.trans_apply]
      have side : (e (p y)).val < h ↔ (q y).val < h := (h1 _).trans (hpq y).symm
      by_cases a : e i = e (p y)
      · rw [a, Equiv.swap_apply_left]; exact side.symm
      by_cases c : e i = q y
      · rw [c, Equiv.swap_apply_right]; exact side
      · rw [Equiv.swap_apply_of_ne_of_ne a c]
    · rw [Equiv.trans_apply]
      by_cases a : x = y
      · rw [a, Equiv.swap_apply_left]
      · have hx := (mem_insert.mp hx).resolve_left a
        rw [Equiv.swap_apply_of_ne_of_ne, h2 x hx]
        · intro c; exact a (hp (e.injective c))
        · rw [h2 x hx]; intro c; exact a (hq c)

/-- A table is known from its signs and errors. -/
theorem eq_errs (X : Table n) (s t : Fin n → Bool) (i j : Fin n) :
    X i j = xor (xor (s i) (t j)) (decide ((i, j) ∈ errs X s t)) := by
  have := mem_errs (X := X) (s := s) (t := t) (i := i) (k := j)
  by_cases hm : (i, j) ∈ errs X s t
  · have := this.mp hm; revert this; simp only [hm]; cases X i j <;> cases s i <;> cases t j <;> simp
  · have := mt this.mpr hm; revert this; simp only [hm]; cases X i j <;> cases s i <;> cases t j <;> simp

/-- The cells that are turned. -/
theorem two_errs (h3 : 3 ≤ h) (i j : Fin (2 * h)) : (i, j) ∈ errs (two (2 * h)) (bs h) (bt h) ↔
    ((i.val = 0 ∨ i.val = h) ∧ (j.val = 0 ∨ j.val = h)) ∨ ((i.val = 0 ∨ i.val = h + 1) ∧ (j.val = 1 ∨ j.val = h + 1)) := by
  rw [mem_errs]
  unfold two center bs bt
  rw [Nat.mul_div_cancel_left h (by norm_num : 0 < 2)]
  by_cases c : ((i.val = 0 ∨ i.val = h) ∧ (j.val = 0 ∨ j.val = h)) ∨ ((i.val = 0 ∨ i.val = h + 1) ∧ (j.val = 1 ∨ j.val = h + 1))
  · simp only [c]
    by_cases a : i.val < h <;> by_cases b : j.val < h <;> simp [a, b]
  · simp only [c]
    by_cases a : i.val < h <;> by_cases b : j.val < h <;> simp [a, b]

def qr (h : ℕ) (hh : 3 ≤ h) : Fin 3 → Fin (2 * h) := ![⟨0, by omega⟩, ⟨h, by omega⟩, ⟨h + 1, by omega⟩]
/-- The columns: u, v say whether the first column of each pair lies in the second block. -/
def qc (h : ℕ) (hh : 3 ≤ h) (u v : Bool) : Fin 4 → Fin (2 * h) :=
  ![⟨if u then h else 0, by split_ifs <;> omega⟩, ⟨if u then 0 else h, by split_ifs <;> omega⟩,
    ⟨if v then h + 1 else 1, by split_ifs <;> omega⟩, ⟨if v then 1 else h + 1, by split_ifs <;> omega⟩]

theorem qr_inj (hh : 3 ≤ h) : Function.Injective (qr h hh) := by
  intro x y e
  have e := congrArg Fin.val e
  fin_cases x <;> fin_cases y <;> simp [qr] at e ⊢ <;> omega

theorem qc_inj (hh : 3 ≤ h) (u v : Bool) : Function.Injective (qc h hh u v) := by
  intro x y e
  have e := congrArg Fin.val e
  cases u <;> cases v <;> fin_cases x <;> fin_cases y <;> simp [qc] at e ⊢ <;> omega

/-- The errors of the table are the pattern of two squares sharing a row. -/
theorem two_place (hh : 3 ≤ h) (u v : Bool) : errs (two (2 * h)) (bs h) (bt h) = place shared (qr h hh) (qc h hh u v) := by
  ext ⟨i, j⟩
  rw [two_errs hh, place, mem_image]
  constructor
  · intro H
    cases u <;> cases v <;> rcases H with ⟨a | a, b | b⟩ | ⟨a | a, b | b⟩
    all_goals
      have at_ (x : Fin 3) (y : Fin 4) (hm : (x, y) ∈ shared) (u v : Bool) (h1 : (qr h hh x).val = i.val) (h2 : (qc h hh u v y).val = j.val) :
          ∃ a ∈ shared, (qr h hh a.1, qc h hh u v a.2) = (i, j) := ⟨(x, y), hm, Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
      first
      | (refine at_ 0 0 (by decide) _ _ ?_ ?_ <;> (simp [qr, qc, a, b]; done))
      | (refine at_ 0 1 (by decide) _ _ ?_ ?_ <;> (simp [qr, qc, a, b]; done))
      | (refine at_ 0 2 (by decide) _ _ ?_ ?_ <;> (simp [qr, qc, a, b]; done))
      | (refine at_ 0 3 (by decide) _ _ ?_ ?_ <;> (simp [qr, qc, a, b]; done))
      | (refine at_ 1 0 (by decide) _ _ ?_ ?_ <;> (simp [qr, qc, a, b]; done))
      | (refine at_ 1 1 (by decide) _ _ ?_ ?_ <;> (simp [qr, qc, a, b]; done))
      | (refine at_ 2 2 (by decide) _ _ ?_ ?_ <;> (simp [qr, qc, a, b]; done))
      | (refine at_ 2 3 (by decide) _ _ ?_ ?_ <;> (simp [qr, qc, a, b]; done))
  · rintro ⟨⟨x, y⟩, hxy, e⟩
    have e1 := congrArg (fun c : Fin (2 * h) × Fin (2 * h) => c.1.val) e
    have e2 := congrArg (fun c : Fin (2 * h) × Fin (2 * h) => c.2.val) e
    simp only at e1 e2
    rw [← e1, ← e2]
    revert hxy
    cases u <;> cases v <;> fin_cases x <;> fin_cases y <;> simp [qr, qc, shared]

theorem two_half (hh : 3 ≤ h) : HalfFull (two (2 * h)) := by
  refine half_of_balanced (bs_half h) (bt_half h) ?_
  have one (p : Fin (2 * h) → Prop) [DecidablePred p] (x : Fin (2 * h)) (hp : ∀ i, p i ↔ i = x) : #{i | p i} = 1 := by
    rw [card_eq_one]; exact ⟨x, by ext i; simp [hp]⟩
  have pair (p : Fin (2 * h) → Prop) [DecidablePred p] (x y : Fin (2 * h)) (hxy : x ≠ y) (hp : ∀ i, p i ↔ i = x ∨ i = y) : #{i | p i} = 2 := by
    rw [card_eq_two]; exact ⟨x, y, hxy, by ext i; simp [hp]⟩
  have none (p : Fin (2 * h) → Prop) [DecidablePred p] (hp : ∀ i, ¬ p i) : #{i | p i} = 0 := by simp [hp]
  let o : Fin (2 * h) := ⟨0, by omega⟩
  let o' : Fin (2 * h) := ⟨1, by omega⟩
  let w : Fin (2 * h) := ⟨h, by omega⟩
  let w' : Fin (2 * h) := ⟨h + 1, by omega⟩
  constructor
  · intro i
    simp only [two_errs hh, bt, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq]
    by_cases a : i.val = 0
    · rw [pair _ w w' (by simp [w, w', Fin.ext_iff]) fun k => by simp only [w, w', Fin.ext_iff]; omega,
        pair _ o o' (by simp [o, o', Fin.ext_iff]) fun k => by simp only [o, o', Fin.ext_iff]; omega]
    by_cases b : i.val = h
    · rw [one _ w fun k => by simp only [w, Fin.ext_iff]; omega, one _ o fun k => by simp only [o, Fin.ext_iff]; omega]
    by_cases c : i.val = h + 1
    · rw [one _ w' fun k => by simp only [w', Fin.ext_iff]; omega, one _ o' fun k => by simp only [o', Fin.ext_iff]; omega]
    · rw [none _ fun k => by omega, none _ fun k => by omega]
  · intro j
    simp only [two_errs hh, bs, decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases a : j.val = 0 ∨ j.val = h
    · rw [one _ o fun k => by simp only [o, Fin.ext_iff]; omega, one _ w fun k => by simp only [w, Fin.ext_iff]; omega]
    by_cases b : j.val = 1 ∨ j.val = h + 1
    · rw [one _ o fun k => by simp only [o, Fin.ext_iff]; omega, one _ w' fun k => by simp only [w', Fin.ext_iff]; omega]
    · rw [none _ fun k => by omega, none _ fun k => by omega]

/-- The value of P at the table. -/
theorem two_P (hr : 1 ≤ r) (hh : 9 ≤ h) {s t : Fin (2 * h) → Bool} (hb : Best (two (2 * h)) s t) :
    P r (errs (two (2 * h)) s t) = P r shared := by
  have e := two_place (h := h) (by omega) false false
  have c : #(errs (two (2 * h)) (bs h) (bt h)) ≤ 8 := by rw [e]; exact card_image_le.trans (by decide)
  have u := (BallsConc.unique_errs (X := two (2 * h)) (s := bs h) (t := bt h) (by omega) s t).resolve_right fun hlt => by
    have := hb (bs h) (bt h); omega
  rw [u, e]
  exact BallsConc.P_place hr shared (qr_inj _) (qc_inj _ _ _)

theorem qc_side (hh : 3 ≤ h) (b u u' v v' : Bool) (h1 : u' ≠ u) (h2 : v' ≠ v) (x : Fin 4) :
    (qc h hh (u == b) (v == b) x).val < h ↔ ![u, u', v, v'] x = !b := by
  have w1 : 0 < h := by omega
  have w2 : 1 < h := by omega
  fin_cases x <;> cases b <;> cases u <;> cases u' <;> cases v <;> cases v' <;> simp [qc, w1, w2] at h1 h2 ⊢

/-- Uniqueness when the pattern shares a row. -/
theorem from_copy (hh : 3 ≤ h) {X : Table (2 * h)} (hX : HalfFull X) {s t : Fin (2 * h) → Bool}
    (hC : Copy shared (errs X s t)) : Same X (two (2 * h)) := by
  obtain ⟨p, q, hp, hq, hH⟩ := hC
  have hh4 : 4 < 2 * h := by omega
  have ht : 2 * #{k | t k = true} = 2 * h := by
    by_contra hn
    have : (univ : Finset (Fin (2 * h))) ⊆ univ.image p := fun i _ => by
      obtain ⟨k, hk⟩ := all_rows (s := s) hX hn i
      rw [hH] at hk
      obtain ⟨x, -, e⟩ := mem_image.mp hk
      exact mem_image.mpr ⟨x.1, mem_univ _, congrArg Prod.fst e⟩
    have := (card_le_card this).trans card_image_le
    rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at this; omega
  have hs : 2 * #{k | s k = true} = 2 * h := by
    by_contra hn
    have : (univ : Finset (Fin (2 * h))) ⊆ univ.image q := fun i _ => by
      obtain ⟨k, hk⟩ := all_rows (s := t) (BallsConc.half_tr hX) hn i
      rw [← BallsConc.tr_errs, BallsConc.mem_tr, hH] at hk
      obtain ⟨x, -, e⟩ := mem_image.mp hk
      exact mem_image.mpr ⟨x.2, mem_univ _, congrArg Prod.snd e⟩
    have := (card_le_card this).trans card_image_le
    rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at this; omega
  have hB := BallsConc.balanced_errs hX hs ht
  have cell (x : Fin 3) (y : Fin 4) : (p x, q y) ∈ errs X s t ↔ (x, y) ∈ shared := by
    rw [hH]
    constructor
    · intro hm
      obtain ⟨c, hc, e⟩ := mem_image.mp hm
      have e1 := hp (congrArg Prod.fst e); have e2 := hq (congrArg Prod.snd e)
      rwa [show (x, y) = c from (Prod.ext e1 e2).symm]
    · exact fun hm => mem_image.mpr ⟨(x, y), hm, rfl⟩
  have inR {i j} (hm : (i, j) ∈ errs X s t) : (∃ x, p x = i) ∧ ∃ y, q y = j := by
    rw [hH] at hm
    obtain ⟨c, -, e⟩ := mem_image.mp hm
    exact ⟨⟨c.1, congrArg Prod.fst e⟩, ⟨c.2, congrArg Prod.snd e⟩⟩
  -- opposite signs
  have oc (x : Fin 3) (y : Fin 4) (hm : (x, y) ∈ shared) : ∃ y', (x, y') ∈ shared ∧ t (q y') ≠ t (q y) := by
    obtain ⟨k, h1, h2⟩ := (BallsConc.side_of (E := fun i k => (i, k) ∈ errs X s t) (fun i => by convert hB.1 i)).one ((cell x y).mpr hm)
    obtain ⟨y', rfl⟩ := (inR h1).2
    exact ⟨y', (cell x y').mp h1, h2⟩
  have or (x : Fin 3) (y : Fin 4) (hm : (x, y) ∈ shared) : ∃ x', (x', y) ∈ shared ∧ s (p x') ≠ s (p x) := by
    obtain ⟨k, h1, h2⟩ := (BallsConc.side_of (E := fun k i => (i, k) ∈ errs X s t) (fun i => by convert hB.2 i)).one ((cell x y).mpr hm)
    obtain ⟨x', rfl⟩ := (inR h1).1
    exact ⟨x', (cell x' y).mp h1, h2⟩
  have t1 : t (q 1) ≠ t (q 0) := by
    obtain ⟨y', h1, h2⟩ := oc 1 0 (by decide)
    fin_cases y' <;> simp [shared] at h1 h2 ⊢; exact h2
  have t3 : t (q 3) ≠ t (q 2) := by
    obtain ⟨y', h1, h2⟩ := oc 2 2 (by decide)
    fin_cases y' <;> simp [shared] at h1 h2 ⊢; exact h2
  have s1 : s (p 1) ≠ s (p 0) := by
    obtain ⟨y', h1, h2⟩ := or 0 0 (by decide)
    fin_cases y' <;> simp [shared] at h1 h2 ⊢; exact h2
  have s2 : s (p 2) ≠ s (p 0) := by
    obtain ⟨y', h1, h2⟩ := or 0 2 (by decide)
    fin_cases y' <;> simp [shared] at h1 h2 ⊢; exact h2
  set b := s (p 0) with hb
  obtain ⟨e, he, e'⟩ := fit hs b p (qr h hh) hp (qr_inj hh) (fun x => by
    fin_cases x
    · simp [qr, hb]; omega
    · simpa [qr] using s1
    · simpa [qr] using s2)
  obtain ⟨f, hf, f'⟩ := fit ht (!b) q (qc h hh (t (q 0) == b) (t (q 2) == b)) hq (qc_inj hh _ _) (fun x => by
    refine (qc_side hh b _ _ _ _ t1 t3 x).trans ?_
    have : ![t (q 0), t (q 1), t (q 2), t (q 3)] x = t (q x) := by fin_cases x <;> rfl
    rw [this])
  refine ⟨e, f, fun i j => ?_⟩
  rw [eq_errs X s t, eq_errs (two (2 * h)) (bs h) (bt h)]
  have m : (e i, f j) ∈ errs (two (2 * h)) (bs h) (bt h) ↔ (i, j) ∈ errs X s t := by
    rw [two_place hh (t (q 0) == b) (t (q 2) == b), hH]
    unfold place
    simp only [mem_image, Prod.mk.injEq]
    refine exists_congr fun c => and_congr_right fun _ => and_congr ?_ ?_
    · rw [← e', e.injective.eq_iff]
    · rw [← f', f.injective.eq_iff]
  have a1 : bs h (e i) = (s i == b) := by
    have := he i; unfold bs; rw [Bool.eq_iff_iff]; simpa using this
  have a2 : bt h (f j) = (t j == b) := by
    have := hf j; unfold bt; simp only [this]; cases t j <;> cases b <;> simp
  rw [a1, a2]
  simp only [m]
  cases s i <;> cases t j <;> cases b <;> simp

/-- Fourth place. -/
theorem fourth (hr : 1 ≤ r) : ∃ N : ℕ, ∀ h : ℕ, N ≤ h → ∀ F : Table (2 * h),
    F = (if r ≤ 2 then turned (2 * h) 6 else two (2 * h)) →
    HalfFull F ∧ #(ball r F) < #(ball r (turned (2 * h) 4)) ∧
    ∀ X : Table (2 * h), HalfFull X → Equivalent X (turned (2 * h) 0) ∨ Equivalent X (turned (2 * h) 2) ∨
      Equivalent X (turned (2 * h) 4) ∨ Equivalent X F ∨ #(ball r X) < #(ball r F) := by
  obtain ⟨δ, d0, gap⟩ := BallsConc.uniform hr
  have z46 : z r 6 < z r 4 := BallsRect.z_anti hr (by norm_num)
  have s4 := BallsConc.shared_lt hr
  obtain ⟨w, hw⟩ : ∃ w, w = if r ≤ 2 then z r 6 else P r shared := ⟨_, rfl⟩
  have w4 : w < z r 4 := by rw [hw]; split_ifs; exacts [z46, s4]
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ δ ∧ 2 * ε ≤ z r 4 - w :=
    ⟨min (δ / 2) ((z r 4 - w) / 2), by simp only [lt_min_iff]; exact ⟨by linarith, by linarith⟩,
      by have := min_le_left (δ / 2) ((z r 4 - w) / 2); linarith,
      by have := min_le_right (δ / 2) ((z r 4 - w) / 2); linarith⟩
  obtain ⟨N, hN⟩ := close hr e0
  refine ⟨max N 13, fun h hh F hF => ?_⟩
  have hn : N ≤ h := (le_max_left _ _).trans hh
  have h13 : 13 ≤ h := (le_max_right _ _).trans hh
  have at4 : |frac r (turned (2 * h) 4) - z r 4| < ε := by
    obtain ⟨s, t, hb⟩ := best_exists (turned (2 * h) (2 * 2))
    have := hN h hn (by omega) _ (turned_half (by omega) (by omega)) s t hb
    rwa [turned_P hr (by omega) hb] at this
  have FH : HalfFull F := by
    rw [hF]; split_ifs
    exacts [turned_half (k := 3) (by omega) (by omega), two_half (by omega)]
  have atF : |frac r F - w| < ε := by
    obtain ⟨s, t, hb⟩ := best_exists F
    have := hN h hn (by omega) _ FH s t hb
    have e : P r (errs F s t) = w := by
      rw [hw]; rw [hF] at hb ⊢
      split_ifs at hb ⊢
      exacts [turned_P (k := 3) hr (by omega) hb, two_P hr (by omega) hb]
    rwa [e] at this
  have a4 := abs_lt.mp at4
  have aF := abs_lt.mp atF
  refine ⟨FH, frac_lt.mp (by linarith), fun X hX => ?_⟩
  obtain ⟨s, t, hb⟩ := best_exists X
  rcases (errs X s t).eq_empty_or_nonempty with g | g
  · exact .inl (from_none hX g)
  by_cases g2 : Rect 2 (errs X s t)
  · exact .inr (.inl (from_rect (k := 1) le_rfl (by omega) hX g2))
  by_cases g4 : Rect 4 (errs X s t)
  · exact .inr (.inr (.inl (from_rect (k := 2) (by norm_num) (by omega) hX g4)))
  refine .inr (.inr (.inr ?_))
  have u := (gap (by omega) hX hb g g2 g4).2
  have v := abs_lt.mp (hN h hn (by omega) X hX s t hb)
  by_cases r2 : r ≤ 2
  · rw [if_pos r2] at hF hw
    by_cases g6 : Rect 6 (errs X s t)
    · exact .inl (hF ▸ from_rect (k := 3) (by norm_num) (by omega) hX g6)
    · have := u.1 r2 g6
      exact .inr (frac_lt.mp (by linarith))
  · rw [if_neg r2] at hF hw
    by_cases g6 : Copy shared (errs X s t) ∨ Copy shared (tr (errs X s t))
    · refine .inl (hF ▸ ?_)
      rcases g6 with g6 | g6
      · exact .inl (from_copy (by omega) hX g6)
      · rw [BallsConc.tr_errs] at g6
        exact .inr (from_copy (by omega) (BallsConc.half_tr hX) g6)
    · have := u.2 (by omega) g6
      exact .inr (frac_lt.mp (by linarith))

end BallsLeaders
