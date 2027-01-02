module

public import Review.BallsLeadersProof.Shared

@[expose] public section

/-! Any two switches on X₀ that share exactly one line give the same table up to permutations and transposition. -/

noncomputable section
namespace BallsLeaders
open Finset BallsWeights
open BallsSigns (Table)
open BallsConc (HalfFull errs Best mem_errs blocks switched Half Copy place tr all_rows Rect IsRect)
open scoped Classical
open BallsRect (A Q P z shared)

variable {r n h : ℕ}

/-- Interchange zeros and ones in the rows i, a and columns c, d. -/
def turn (Y : Table n) (i a c d : Fin n) : Table n := fun x y =>
  if (x = i ∨ x = a) ∧ (y = c ∨ y = d) then !Y x y else Y x y

/-- The four cells have ones exactly at two opposite corners. -/
def Switch (Y : Table n) (i a c d : Fin n) : Prop := Y i c = Y a d ∧ Y i d = Y a c ∧ Y i c ≠ Y i d

theorem Switch.tr {Y : Table n} {i a c d : Fin n} (g : Switch Y i a c d) : Switch (fun y x => Y x y) c d i a :=
  ⟨g.1, g.2.1.symm, fun e => g.2.2 (e.trans g.2.1.symm)⟩

theorem turn_tr (Y : Table n) (i a c d : Fin n) : (fun y x => turn Y i a c d x y) = turn (fun y x => Y x y) c d i a := by
  funext y x; unfold turn; simp only [and_comm]

theorem Switch.half {Y : Table n} (hY : HalfFull Y) {i a c d : Fin n} (g : Switch Y i a c d) : HalfFull (turn Y i a c d) := by
  have key {Y : Table n} (hY : HalfFull Y) {i a c d : Fin n} (g : Switch Y i a c d) (x : Fin n) :
      2 * #{y | turn Y i a c d x y = true} = n := by
    by_cases hx : x = i ∨ x = a
    · have ne : Y x c = !Y x d := by
        obtain ⟨g1, g2, g3⟩ := g
        rcases hx with rfl | rfl
        · revert g3; cases Y x c <;> cases Y x d <;> simp
        · rw [← g1, ← g2]; revert g3; cases Y i c <;> cases Y i d <;> simp
      have e (y : Fin n) : turn Y i a c d x y = Y x (Equiv.swap c d y) := by
        unfold turn
        by_cases h1 : y = c
        · subst h1; rw [Equiv.swap_apply_left]; simp [hx, ne]
        by_cases h2 : y = d
        · subst h2; rw [Equiv.swap_apply_right]; simp [hx, ne]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
      simp only [e]
      refine Eq.trans ?_ (hY.1 x); congr 1
      refine card_nbij' (Equiv.swap c d) (Equiv.swap c d) ?_ ?_ ?_ ?_ <;> intro y hy <;> simp at hy ⊢ <;> exact hy
    · have e (y : Fin n) : turn Y i a c d x y = Y x y := by unfold turn; simp [hx]
      simp only [e]; exact hY.1 x
  refine ⟨key hY g, fun y => ?_⟩
  have := key (BallsConc.half_tr hY) g.tr y
  rw [← turn_tr] at this; exact this

theorem turn_errs (Y : Table n) (i a c d : Fin n) (s t : Fin n → Bool) (x y : Fin n) :
    (x, y) ∈ errs (turn Y i a c d) s t ↔ (((x = i ∨ x = a) ∧ (y = c ∨ y = d)) ↔ (x, y) ∉ errs Y s t) := by
  rw [mem_errs, mem_errs]; unfold turn
  by_cases g : (x = i ∨ x = a) ∧ (y = c ∨ y = d)
  · simp only [g, if_true]; cases Y x y <;> cases s x <;> cases t y <;> simp
  · simp only [g, if_false]; cases Y x y <;> cases s x <;> cases t y <;> simp

theorem no_center_errs (h : ℕ) (x y : Fin (2 * h)) : (x, y) ∉ errs (center (2 * h)) (bs h) (bt h) := by
  have := BallsConc.block_errs h ∅ ∅
  have e : switched h ∅ ∅ = center (2 * h) := by rw [center_blocks]; funext i j; simp [switched]
  rw [e] at this
  change errs _ (bs h) (bt h) = _ at this
  rw [this]; simp

theorem copy_of (ρ α β c d c' d' : Fin n) (h1 : α ≠ ρ) (h2 : β ≠ ρ) (h3 : α ≠ β) (h4 : c ≠ d) (h5 : c' ≠ d')
    (h6 : c ≠ c') (h7 : c ≠ d') (h8 : d ≠ c') (h9 : d ≠ d') {E : Finset (Fin n × Fin n)}
    (hE : ∀ x y, (x, y) ∈ E ↔ ((x = ρ ∨ x = α) ∧ (y = c ∨ y = d)) ∨ ((x = ρ ∨ x = β) ∧ (y = c' ∨ y = d'))) : Copy shared E := by
  refine ⟨![ρ, α, β], ![c, d, c', d'], ?_, ?_, ?_⟩
  · intro x y e; fin_cases x <;> fin_cases y <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm] at e ⊢
  · intro x y e
    fin_cases x <;> fin_cases y <;>
      simp [h4, h5, h6, h7, h8, h9, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm] at e ⊢
  · ext ⟨x, y⟩
    rw [hE, place, shared]
    simp only [image_insert, image_singleton, mem_insert, mem_singleton, Prod.mk.injEq]
    simp
    tauto

theorem logic {e A B : Prop} (h : ¬ e) (h' : ¬ (A ∧ B)) : (B ↔ ¬ (A ↔ ¬ e)) ↔ A ∨ B := by tauto

theorem flip_or {α : Type} {x a b : α} {q : Prop} : ((x = a ∨ x = b) ∧ q) ↔ ((x = b ∨ x = a) ∧ q) := by rw [or_comm]

/-- Two switches that share a row and no column. -/
theorem share_row (hh : 3 ≤ h) {i a c d i' a' c' d' : Fin (2 * h)} (g : Switch (center (2 * h)) i a c d)
    (g' : Switch (turn (center (2 * h)) i a c d) i' a' c' d') (rows : #(({i, a} : Finset (Fin (2 * h))) ∩ {i', a'}) = 1)
    (cols : #(({c, d} : Finset (Fin (2 * h))) ∩ {c', d'}) = 0) :
    Same (turn (turn (center (2 * h)) i a c d) i' a' c' d') (two (2 * h)) := by
  have hc : HalfFull (center (2 * h)) := center_half (even_two_mul h)
  have H := g'.half (g.half hc)
  refine from_copy hh H (s := bs h) (t := bt h) ?_
  have ia : i ≠ a := by rintro rfl; exact g.2.2 g.1
  have ia' : i' ≠ a' := by rintro rfl; exact g'.2.2 g'.1
  have cd : c ≠ d := by rintro rfl; exact g.2.2 rfl
  have cd' : c' ≠ d' := by rintro rfl; exact g'.2.2 rfl
  have dis := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp cols)
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or] at dis
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := dis
  have hE (x y : Fin (2 * h)) : (x, y) ∈ errs (turn (turn (center (2 * h)) i a c d) i' a' c' d') (bs h) (bt h) ↔
      ((x = i ∨ x = a) ∧ (y = c ∨ y = d)) ∨ ((x = i' ∨ x = a') ∧ (y = c' ∨ y = d')) := by
    rw [turn_errs, turn_errs]
    have n0 := no_center_errs h x y
    have ex : ¬ ((y = c ∨ y = d) ∧ (y = c' ∨ y = d')) := by
      rintro ⟨rfl | rfl, e | e⟩
      exacts [k1 e, k2 e, k3 e, k4 e]
    have ex : ¬ (((x = i ∨ x = a) ∧ (y = c ∨ y = d)) ∧ ((x = i' ∨ x = a') ∧ (y = c' ∨ y = d'))) := fun q => ex ⟨q.1.2, q.2.2⟩
    exact logic n0 ex
  obtain ⟨ρ, hρ⟩ := card_eq_one.mp rows
  have m := (Finset.ext_iff.mp hρ)
  simp only [mem_inter, mem_insert, mem_singleton] at m
  have mm := (m ρ).mpr rfl
  obtain ⟨m1, m2⟩ := mm
  rcases m1 with rfl | rfl <;> rcases m2 with e | e
  · refine copy_of ρ a a' c d c' d' ia.symm (fun q => ia' (by rw [← e, q])) (fun q => ia ((m a).mp ⟨.inr rfl, .inr q⟩).symm) cd cd' k1 k2 k3 k4 fun x y => ?_
    rw [hE, ← e]
  · refine copy_of ρ a i' c d c' d' ia.symm (fun q => ia' (by rw [← e, q])) (fun q => ia ((m a).mp ⟨.inr rfl, .inl q⟩).symm) cd cd' k1 k2 k3 k4 fun x y => ?_
    rw [hE, ← e]; exact or_congr Iff.rfl flip_or
  · refine copy_of ρ i a' c d c' d' ia (fun q => ia' (by rw [← e, q])) (fun q => ia ((m i).mp ⟨.inl rfl, .inr q⟩)) cd cd' k1 k2 k3 k4 fun x y => ?_
    rw [hE, ← e]; exact or_congr flip_or Iff.rfl
  · refine copy_of ρ i i' c d c' d' ia (fun q => ia' (by rw [← e, q])) (fun q => ia ((m i).mp ⟨.inl rfl, .inl q⟩)) cd cd' k1 k2 k3 k4 fun x y => ?_
    rw [hE, ← e]; exact or_congr flip_or flip_or

theorem center_tr (n : ℕ) : (fun j i => center n i j) = center n := by
  funext i j; unfold center; congr 1; exact propext Iff.comm

theorem any_switches (hh : 3 ≤ h) {i a c d i' a' c' d' : Fin (2 * h)} (g : Switch (center (2 * h)) i a c d)
    (g' : Switch (turn (center (2 * h)) i a c d) i' a' c' d')
    (one : #(({i, a} : Finset (Fin (2 * h))) ∩ {i', a'}) + #(({c, d} : Finset (Fin (2 * h))) ∩ {c', d'}) = 1) :
    Equivalent (turn (turn (center (2 * h)) i a c d) i' a' c' d') (two (2 * h)) := by
  by_cases rows : #(({i, a} : Finset (Fin (2 * h))) ∩ {i', a'}) = 1
  · exact .inl (share_row hh g g' rows (by omega))
  · right
    have g1 := g.tr; have g2 := g'.tr
    rw [turn_tr] at g2 ⊢
    rw [turn_tr] at ⊢
    rw [center_tr] at g1 g2 ⊢
    exact share_row hh g1 g2 (by omega) (by omega)

theorem Same.tr {X Y : Table n} (h : Same X Y) : Same (fun j i => X i j) (fun j i => Y i j) := by
  obtain ⟨e, f, h⟩ := h; exact ⟨f, e, fun i j => h j i⟩

theorem equiv_symm {X Y : Table n} (h : Equivalent X Y) : Equivalent Y X := by
  rcases h with h | h
  · exact .inl h.symm
  · exact .inr h.symm.tr

theorem equiv_trans {X Y Z : Table n} (h : Equivalent X Y) (h' : Equivalent Y Z) : Equivalent X Z := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (h.trans h')
  · exact .inr (h.tr.trans h')
  · exact .inr (h.trans h')
  · exact .inl (h.tr.trans h')

theorem half_switches {i a c d i' a' c' d' : Fin (2 * h)} (g : Switch (center (2 * h)) i a c d)
    (g' : Switch (turn (center (2 * h)) i a c d) i' a' c' d') : HalfFull (turn (turn (center (2 * h)) i a c d) i' a' c' d') :=
  g'.half (g.half (center_half (even_two_mul h)))

/-- The table is a result of two such switches. -/
theorem two_is (hh : 3 ≤ h) : ∃ i a c d a' c' d' : Fin (2 * h), Switch (center (2 * h)) i a c d ∧
    Switch (turn (center (2 * h)) i a c d) i a' c' d' ∧
    #(({i, a} : Finset (Fin (2 * h))) ∩ {i, a'}) + #(({c, d} : Finset (Fin (2 * h))) ∩ {c', d'}) = 1 ∧
    two (2 * h) = turn (turn (center (2 * h)) i a c d) i a' c' d' := by
  have w0 : 0 < h := by omega
  have w1 : 1 < h := by omega
  have w2 : h ≠ 0 := by omega
  have w3 : h ≠ 1 := by omega
  refine ⟨⟨0, by omega⟩, ⟨h, by omega⟩, ⟨0, by omega⟩, ⟨h, by omega⟩, ⟨h + 1, by omega⟩, ⟨1, by omega⟩, ⟨h + 1, by omega⟩, ?_, ?_, ?_, ?_⟩
  · simp [Switch, center, w0, w2]
  · simp [Switch, turn, center, w0, w1, w2, w3, w2.symm, w3.symm]
  · have e1 : (({⟨0, by omega⟩, ⟨h, by omega⟩} : Finset (Fin (2 * h))) ∩ {⟨0, by omega⟩, ⟨h + 1, by omega⟩}) = {⟨0, by omega⟩} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, Fin.ext_iff]; omega
    have e2 : (({⟨0, by omega⟩, ⟨h, by omega⟩} : Finset (Fin (2 * h))) ∩ {⟨1, by omega⟩, ⟨h + 1, by omega⟩}) = ∅ := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, Fin.ext_iff, notMem_empty, iff_false]; omega
    rw [e1, e2]; simp
  · funext x y
    unfold two turn
    simp only [Fin.ext_iff, Nat.mul_div_cancel_left h (by norm_num : 0 < 2)]
    by_cases a1 : (x.val = 0 ∨ x.val = h) ∧ (y.val = 0 ∨ y.val = h)
    · have a2 : ¬ ((x.val = 0 ∨ x.val = h + 1) ∧ (y.val = 1 ∨ y.val = h + 1)) := by omega
      simp only [a1, a2, or_false, if_true, if_false]
    · by_cases a2 : (x.val = 0 ∨ x.val = h + 1) ∧ (y.val = 1 ∨ y.val = h + 1)
      · simp only [a1, a2, false_or, if_true, if_false]
      · simp only [a1, a2, false_or, if_false]

end BallsLeaders
