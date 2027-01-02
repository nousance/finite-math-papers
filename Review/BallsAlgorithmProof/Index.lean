module

public import Review.BallsAlgorithmProof.Count

@[expose] public section

/-! Converting between a table and its lexicographic index. -/

noncomputable section
namespace BallsAlg
open Finset
open scoped Classical

variable {m n : ℕ}

/-- The prescription q with the entry at the cell c fixed to be v. -/
def fix (q : Prescription m n) (c : Fin m × Fin n) (v : Bool) : Prescription m n :=
  fun i j => if i = c.1 ∧ j = c.2 then some v else q i j

/-- All cells, row by row. -/
def cells (m n : ℕ) : List (Fin m × Fin n) := List.finRange m ×ˢ List.finRange n

def index (X : Table m n) (ρ : ℕ) : List (Fin m × Fin n) → Prescription m n → Table m n → ℕ
  | [], _, _ => 0
  | c :: L, q, Y =>
    if q c.1 c.2 = none then
      if Y c.1 c.2 = true then count X ρ (fix q c false) + index X ρ L (fix q c true) Y else index X ρ L (fix q c false) Y
    else index X ρ L q Y

def tableAt (X : Table m n) (ρ : ℕ) : List (Fin m × Fin n) → Prescription m n → ℕ → Table m n
  | [], q, _ => fun i j => (q i j).getD false
  | c :: L, q, t =>
    if q c.1 c.2 = none then
      if t < count X ρ (fix q c false) then tableAt X ρ L (fix q c false) t
      else tableAt X ρ L (fix q c true) (t - count X ρ (fix q c false))
    else tableAt X ρ L q t

/-- Cells in reading order. -/
def Earlier (c c' : Fin m × Fin n) : Prop := c.1 < c'.1 ∨ c.1 = c'.1 ∧ c.2 < c'.2

def Less (Z Y : Table m n) : Prop :=
  ∃ c : Fin m × Fin n, Z c.1 c.2 = false ∧ Y c.1 c.2 = true ∧ ∀ c', Earlier c' c → Z c'.1 c'.2 = Y c'.1 c'.2

def LessL : List (Fin m × Fin n) → Table m n → Table m n → Prop
  | [], _, _ => False
  | c :: L, Z, Y => (Z c.1 c.2 = false ∧ Y c.1 c.2 = true) ∨ (Z c.1 c.2 = Y c.1 c.2 ∧ LessL L Z Y)

lemma mem_fix {X : Table m n} {ρ : ℕ} {q : Prescription m n} {c : Fin m × Fin n} (hq : q c.1 c.2 = none) (v : Bool) (Z : Table m n) :
    Z ∈ sphere X ρ (fix q c v) ↔ Z ∈ sphere X ρ q ∧ Z c.1 c.2 = v := by
  unfold sphere
  simp only [mem_filter, mem_univ, true_and]
  have : Agrees (fix q c v) Z ↔ Agrees q Z ∧ Z c.1 c.2 = v := by
    unfold Agrees fix
    constructor
    · intro h
      refine ⟨fun i j b hb => h i j b ?_, h c.1 c.2 v (by simp)⟩
      rw [ite_eq_right]; · exact hb
      rintro ⟨rfl, rfl⟩; rw [hq] at hb; cases hb
    · rintro ⟨h1, h2⟩ i j b hb
      split_ifs at hb with h
      · rw [h.1, h.2, h2]; exact Option.some.inj hb
      · exact h1 i j b hb
  rw [this]; tauto

lemma split_card {X : Table m n} {ρ : ℕ} {q : Prescription m n} {c : Fin m × Fin n} (hq : q c.1 c.2 = none) :
    #(sphere X ρ q) = #(sphere X ρ (fix q c false)) + #(sphere X ρ (fix q c true)) := by
  rw [← card_filter_add_card_filter_not (s := sphere X ρ q) (fun Z => Z c.1 c.2 = false)]
  congr 2 <;> ext Z <;> rw [mem_fix hq, mem_filter] <;> simp

lemma index_list (X : Table m n) (ρ : ℕ) : ∀ (L : List (Fin m × Fin n)) (q : Prescription m n) (Y : Table m n), Y ∈ sphere X ρ q →
    index X ρ L q Y = #{Z ∈ sphere X ρ q | LessL L Z Y}
  | [], q, Y, _ => by unfold index; symm; rw [card_eq_zero, filter_eq_empty_iff]; exact fun _ _ h => h
  | c :: L, q, Y, hY => by
    unfold index
    by_cases hq : q c.1 c.2 = none
    · rw [ite_eq_left hq]
      by_cases hc : Y c.1 c.2 = true
      · rw [ite_eq_left hc, index_list X ρ L _ Y ((mem_fix hq _ _).2 ⟨hY, hc⟩), count_eq,
          ← card_filter_add_card_filter_not (s := (sphere X ρ q).filter fun Z => LessL (c :: L) Z Y) (fun Z => Z c.1 c.2 = false),
          filter_filter, filter_filter]
        congr 2
        · ext Z; rw [mem_fix hq, mem_filter]; unfold LessL; rw [hc]; simp; tauto
        · ext Z; rw [mem_filter, mem_filter, mem_fix hq, LessL, hc]; cases Z c.1 c.2 <;> simp
      · have hc : Y c.1 c.2 = false := by simpa using hc
        rw [hc, ite_eq_right (by simp), index_list X ρ L _ Y ((mem_fix hq _ _).2 ⟨hY, hc⟩)]
        congr 1; ext Z; rw [mem_filter, mem_filter, mem_fix hq, LessL, hc]; simp; tauto
    · rw [ite_eq_right hq, index_list X ρ L q Y hY]
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hq
      have h1 := (mem_filter.1 hY).2.2.2 _ _ v hv
      congr 1; ext Z
      rw [mem_filter, mem_filter, LessL]
      refine and_congr_right fun hZ => ?_
      have h2 := (mem_filter.1 hZ).2.2.2 _ _ v hv
      rw [h1, h2]; cases v <;> simp

lemma lessL_irrefl : ∀ (L : List (Fin m × Fin n)) (Y : Table m n), ¬ LessL L Y Y
  | [], _ => id
  | c :: L, Y => by
    unfold LessL
    rintro (⟨h, h2⟩ | ⟨-, h⟩)
    · rw [h] at h2; cases h2
    · exact lessL_irrefl L Y h

lemma index_lt {X : Table m n} {ρ : ℕ} {L : List (Fin m × Fin n)} {q : Prescription m n} {Y : Table m n} (hY : Y ∈ sphere X ρ q) :
    index X ρ L q Y < #(sphere X ρ q) := by
  rw [index_list X ρ L q Y hY]
  exact card_lt_card ((filter_ssubset).2 ⟨Y, hY, lessL_irrefl L Y⟩)

def Covers (L : List (Fin m × Fin n)) (q : Prescription m n) : Prop := ∀ c : Fin m × Fin n, q c.1 c.2 = none → c ∈ L

lemma Covers.fix {c : Fin m × Fin n} {L : List (Fin m × Fin n)} {q : Prescription m n} (h : Covers (c :: L) q) (v : Bool) : Covers L (fix q c v) := by
  intro x hx
  unfold BallsAlg.fix at hx
  split_ifs at hx with h1
  rcases List.mem_cons.1 (h x hx) with rfl | h2
  · exact absurd ⟨rfl, rfl⟩ h1
  · exact h2

lemma Covers.tail {c : Fin m × Fin n} {L : List (Fin m × Fin n)} {q : Prescription m n} (h : Covers (c :: L) q) (hq : q c.1 c.2 ≠ none) : Covers L q := by
  intro x hx
  rcases List.mem_cons.1 (h x hx) with rfl | h2
  · exact absurd hx hq
  · exact h2

lemma table_index (X : Table m n) (ρ : ℕ) : ∀ (L : List (Fin m × Fin n)) (q : Prescription m n) (Y : Table m n), Covers L q → Y ∈ sphere X ρ q →
    tableAt X ρ L q (index X ρ L q Y) = Y
  | [], q, Y, h, hY => by
    unfold tableAt
    funext i j
    have h2 : q i j ≠ none := fun h3 => by have := h (i, j) h3; simp at this
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h2
    rw [hv]; exact ((mem_filter.1 hY).2.2.2 i j v hv).symm
  | c :: L, q, Y, h, hY => by
    unfold tableAt index
    by_cases hq : q c.1 c.2 = none
    · rw [ite_eq_left hq, ite_eq_left hq]
      by_cases hc : Y c.1 c.2 = true
      · rw [ite_eq_left hc, ite_eq_right (by omega), Nat.add_sub_cancel_left]
        exact table_index X ρ L _ Y (h.fix _) ((mem_fix hq _ _).2 ⟨hY, hc⟩)
      · have hc' : Y c.1 c.2 = false := by simpa using hc
        have hm := (mem_fix hq false Y).2 ⟨hY, hc'⟩
        rw [ite_eq_right hc, ite_eq_left (by rw [count_eq]; exact index_lt hm)]
        exact table_index X ρ L _ Y (h.fix _) hm
    · rw [ite_eq_right hq, ite_eq_right hq]
      exact table_index X ρ L q Y (h.tail hq) hY

lemma table_mem (X : Table m n) (ρ : ℕ) : ∀ (L : List (Fin m × Fin n)) (q : Prescription m n) (t : ℕ), Covers L q → t < #(sphere X ρ q) →
    tableAt X ρ L q t ∈ sphere X ρ q ∧ index X ρ L q (tableAt X ρ L q t) = t
  | [], q, t, h, ht => by
    have key : ∀ Y ∈ sphere X ρ q, Y = tableAt X ρ [] q t := by
      intro Y hY
      unfold tableAt
      funext i j
      have h2 : q i j ≠ none := fun h3 => by have := h (i, j) h3; simp at this
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h2
      rw [hv]; exact (mem_filter.1 hY).2.2.2 i j v hv
    obtain ⟨Y, hY⟩ := card_pos.1 (Nat.zero_lt_of_lt ht)
    have h1 : #(sphere X ρ q) ≤ 1 := card_le_one.2 fun Z hZ Z' hZ' => (key Z hZ).trans (key Z' hZ').symm
    refine ⟨key Y hY ▸ hY, ?_⟩
    unfold index; omega
  | c :: L, q, t, h, ht => by
    unfold tableAt index
    by_cases hq : q c.1 c.2 = none
    · simp only [ite_eq_left hq]
      have hs := split_card (X := X) (ρ := ρ) hq
      by_cases hc : t < count X ρ (fix q c false)
      · simp only [ite_eq_left hc]
        have hr := table_mem X ρ L (fix q c false) t (h.fix _) (by rw [← count_eq]; exact hc)
        have h3 := (mem_fix hq _ _).1 hr.1
        exact ⟨h3.1, by rw [ite_eq_right (by rw [h3.2]; simp)]; exact hr.2⟩
      · simp only [ite_eq_right hc]
        have hc2 := hc
        rw [count_eq] at hc2
        have hr := table_mem X ρ L (fix q c true) (t - count X ρ (fix q c false)) (h.fix _) (by rw [count_eq]; omega)
        have h3 := (mem_fix hq _ _).1 hr.1
        exact ⟨h3.1, by rw [ite_eq_left h3.2, hr.2]; omega⟩
    · simp only [ite_eq_right hq]
      exact table_mem X ρ L q t (h.tail hq) ht

lemma lessL_iff : ∀ (L : List (Fin m × Fin n)), L.Pairwise Earlier → ∀ Z Y : Table m n,
    (LessL L Z Y ↔ ∃ c ∈ L, Z c.1 c.2 = false ∧ Y c.1 c.2 = true ∧ ∀ c' ∈ L, Earlier c' c → Z c'.1 c'.2 = Y c'.1 c'.2)
  | [], _, _, _ => by simp [LessL]
  | c :: L, hL, Z, Y => by
    have hL := List.pairwise_cons.1 hL
    have asymm : ∀ x y : Fin m × Fin n, Earlier x y → ¬ Earlier y x := by
      intro x y h1 h2; unfold Earlier at h1 h2; omega
    unfold LessL
    rw [lessL_iff L hL.2 Z Y]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, x, hx, h2, h3, h4⟩)
      · refine ⟨c, List.mem_cons_self, h1, h2, fun c' hc' he => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | h
        · exact absurd he (asymm _ _ he)
        · exact absurd he (asymm _ _ (hL.1 c' h))
      · refine ⟨x, List.mem_cons_of_mem _ hx, h2, h3, fun c' hc' he => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | h
        · exact h1
        · exact h4 c' h he
    · rintro ⟨x, hx, h2, h3, h4⟩
      rcases List.mem_cons.1 hx with rfl | h
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h4 c List.mem_cons_self (hL.1 x h), x, h, h2, h3, fun c' hc' he => h4 c' (List.mem_cons_of_mem _ hc') he⟩

lemma product_pairwise {l₂ : List (Fin n)} (h2 : l₂.Pairwise (· < ·)) : ∀ l₁ : List (Fin m), l₁.Pairwise (· < ·) →
    (l₁ ×ˢ l₂).Pairwise Earlier
  | [], _ => by simp
  | x :: l, h => by
    have h := List.pairwise_cons.1 h
    have e : (x :: l) ×ˢ l₂ = l₂.map (fun y => (x, y)) ++ l ×ˢ l₂ := by simp
    rw [e, List.pairwise_append]
    refine ⟨?_, product_pairwise h2 l h.2, ?_⟩
    · rw [List.pairwise_map]; exact h2.imp fun h => Or.inr ⟨rfl, h⟩
    · intro c hc c' hc'
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc
      have := List.pair_mem_product (x := c'.1) (y := c'.2) |>.1 hc'
      exact Or.inl (h.1 _ this.1)

lemma mem_cells (c : Fin m × Fin n) : c ∈ cells m n :=
  List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩

lemma lessL_cells (Z Y : Table m n) : LessL (cells m n) Z Y ↔ Less Z Y := by
  have := lessL_iff _ (product_pairwise (List.pairwise_lt_finRange n) _ (List.pairwise_lt_finRange m)) Z Y
  refine Iff.trans this ?_
  unfold Less
  exact ⟨fun ⟨c, _, h1, h2, h3⟩ => ⟨c, h1, h2, fun c' h => h3 c' (mem_cells c') h⟩,
    fun ⟨c, h1, h2, h3⟩ => ⟨c, mem_cells c, h1, h2, fun c' _ h => h3 c' h⟩⟩

theorem cells_length (m n : ℕ) : (cells m n).length = m * n := by
  unfold cells; rw [List.length_product, List.length_finRange, List.length_finRange]

theorem index_eq {X : Table m n} {ρ : ℕ} {q : Prescription m n} {Y : Table m n} (hY : Y ∈ sphere X ρ q) :
    index X ρ (cells m n) q Y = #{Z ∈ sphere X ρ q | Less Z Y} := by
  rw [index_list X ρ _ q Y hY]
  congr 1; ext Z; rw [mem_filter, mem_filter, lessL_cells]

theorem tableAt_index {X : Table m n} {ρ : ℕ} {q : Prescription m n} {Y : Table m n} (hY : Y ∈ sphere X ρ q) :
    tableAt X ρ (cells m n) q (index X ρ (cells m n) q Y) = Y := table_index X ρ _ q Y (fun c _ => mem_cells c) hY

theorem index_tableAt {X : Table m n} {ρ : ℕ} {q : Prescription m n} {t : ℕ} (ht : t < #(sphere X ρ q)) :
    tableAt X ρ (cells m n) q t ∈ sphere X ρ q ∧ index X ρ (cells m n) q (tableAt X ρ (cells m n) q t) = t :=
  table_mem X ρ _ q t (fun c _ => mem_cells c) ht

end BallsAlg
