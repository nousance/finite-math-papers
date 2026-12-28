module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Tables with balanced rows, cut into two halves

Every table with h + h rows of weight a is a pair of tables with h rows. Complementing the second one
turns equal column sums of the two halves into column sums h of the whole table. -/

noncomputable section
namespace MarginHalf
open Finset
open scoped Classical

variable {n : ℕ}

/-- Tables with row sums a. -/
def Tab (u n a : ℕ) : Finset (Fin u → Fin n → Bool) := {Y | ∀ i, ∑ j, (Y i j).toNat = a}

/-- The column sums. -/
def cols {u : ℕ} (Y : Fin u → Fin n → Bool) (j : Fin n) : ℕ := ∑ i, (Y i j).toNat

/-- The tables with given column sums. -/
def Sums (u a : ℕ) (t : Fin n → ℕ) : Finset (Fin u → Fin n → Bool) := {Y ∈ Tab u n a | cols Y = t}

lemma mem_tab {u a : ℕ} {Y : Fin u → Fin n → Bool} : Y ∈ Tab u n a ↔ ∀ i, ∑ j, (Y i j).toNat = a := by
  simp [Tab]

lemma mem_sums {u a : ℕ} {t : Fin n → ℕ} {Y : Fin u → Fin n → Bool} :
    Y ∈ Sums u a t ↔ (∀ i, ∑ j, (Y i j).toNat = a) ∧ cols Y = t := by
  simp [Sums, mem_tab]

lemma card_row (n a : ℕ) : #{x : Fin n → Bool | ∑ j, (x j).toNat = a} = n.choose a := by
  have : n.choose a = #(powersetCard a (univ : Finset (Fin n))) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [this]
  apply card_nbij' (fun x => univ.filter fun j => x j = true) (fun s j => decide (j ∈ s))
  · intro x hx
    have := (mem_filter.1 (mem_coe.1 hx)).2
    refine mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, ?_⟩)
    rw [← this, card_filter]
    apply sum_congr rfl; intro j _; cases x j <;> simp
  · intro s hs
    obtain ⟨-, h⟩ := mem_powersetCard.1 (mem_coe.1 hs)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have e : ∀ j, (decide (j ∈ s)).toNat = if j ∈ s then 1 else 0 := by
      intro j; by_cases hj : j ∈ s <;> simp [hj]
    simp only [e]
    rw [← h, sum_boole]
    simp
  · intro x _; funext j; simp
  · intro s _; ext j; simp

lemma card_tab (u n a : ℕ) : #(Tab u n a) = n.choose a ^ u := by
  have : Tab u n a = Fintype.piFinset fun _ : Fin u => {x : Fin n → Bool | ∑ j, (x j).toNat = a} := by
    ext Y; simp [mem_tab, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp only [card_row, prod_const, card_univ, Fintype.card_fin]

/-- Cutting a table after p rows. -/
lemma split (p q a : ℕ) (t : Fin n → ℕ) :
    #(Sums (p + q) a t) = #{z ∈ Tab p n a ×ˢ Tab q n a | cols z.1 + cols z.2 = t} := by
  have c : ∀ Y : Fin (p + q) → Fin n → Bool,
      cols (fun i => Y (Fin.castAdd q i)) + cols (fun i => Y (Fin.natAdd p i)) = cols Y := by
    intro Y; funext j; simp only [cols, Pi.add_apply]; rw [Fin.sum_univ_add]
  apply card_nbij' (fun Y => (fun i => Y (Fin.castAdd q i), fun i => Y (Fin.natAdd p i)))
    (fun z => Fin.append z.1 z.2)
  · intro Y hY
    obtain ⟨h1, h2⟩ := mem_sums.1 (mem_coe.1 hY)
    exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_tab.2 fun i => h1 _, mem_tab.2 fun i => h1 _⟩, (c Y).trans h2⟩)
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    refine mem_coe.2 (mem_sums.2 ⟨fun i => ?_, ?_⟩)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using mem_tab.1 h3 i
      · simpa using mem_tab.1 h4 i
    · rw [← c, ← h2]; simp
  · intro Y _; exact Fin.append_castAdd_natAdd
  · intro z _; simp

/-- The complement of a table. -/
def flip {u : ℕ} (Y : Fin u → Fin n → Bool) : Fin u → Fin n → Bool := fun i j => !Y i j

lemma flip_flip {u : ℕ} (Y : Fin u → Fin n → Bool) : flip (flip Y) = Y := by funext i j; simp [flip]

lemma not_nat (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl

lemma flip_tab {u a : ℕ} {Y : Fin u → Fin (a + a) → Bool} (h : Y ∈ Tab u (a + a) a) : flip Y ∈ Tab u (a + a) a := by
  rw [mem_tab] at h ⊢
  intro i
  have : ∑ j, (flip Y i j).toNat + ∑ j, (Y i j).toNat = a + a := by
    rw [← sum_add_distrib]; exact (sum_congr rfl fun j _ => not_nat (Y i j)).trans (by simp)
  have := h i
  omega

lemma flip_cols {u : ℕ} (Y : Fin u → Fin n → Bool) (j : Fin n) : cols (flip Y) j + cols Y j = u := by
  unfold cols
  rw [← sum_add_distrib]; exact (sum_congr rfl fun i _ => not_nat (Y i j)).trans (by simp)

/-- Column sums h correspond to pairs with equal column sums. -/
lemma balanced_pairs (h a : ℕ) : #(Sums (h + h) a fun _ : Fin (a + a) => h) =
    #{z ∈ Tab h (a + a) a ×ˢ Tab h (a + a) a | cols z.1 = cols z.2} := by
  rw [split]
  apply card_nbij' (fun z => (z.1, flip z.2)) (fun z => (z.1, flip z.2))
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h3, flip_tab h4⟩, ?_⟩)
    funext j
    have e1 := congrFun h2 j
    have e2 := flip_cols z.2 j
    simp only [Pi.add_apply] at e1
    dsimp only; omega
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h3, flip_tab h4⟩, ?_⟩)
    funext j
    have e1 := congrFun h2 j
    have e2 := flip_cols z.2 j
    simp only [Pi.add_apply]
    omega
  · intro z _; simp [flip_flip]
  · intro z _; simp [flip_flip]

/-- Cauchy-Schwarz for pairs with a prescribed sum against pairs with equal values. -/
lemma sum_pairs {A : Type*} (T : Finset A) (f : A → Fin n → ℕ) (t : Fin n → ℕ) :
    #{z ∈ T ×ˢ T | f z.1 + f z.2 = t} ≤ #{z ∈ T ×ˢ T | f z.1 = f z.2} := by
  set S := T.image f
  let P : (Fin n → ℕ) → ℕ := fun v => #{x ∈ T | f x = v}
  let Q : (Fin n → ℕ) → ℕ := fun v => #{x ∈ T | v + f x = t}
  have pairs : ∀ R : (Fin n → ℕ) → A → Prop,
      #{z ∈ T ×ˢ T | R (f z.1) z.2} = ∑ v ∈ S, P v * #{x ∈ T | R v x} := by
    intro R
    rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := S)]
    · apply sum_congr rfl
      intro v _
      rw [← card_product]
      congr 1
      ext z
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, h4 ▸ h3⟩
      · rintro ⟨⟨h1, h4⟩, h2, h3⟩; exact ⟨⟨⟨h1, h2⟩, h4 ▸ h3⟩, h4⟩
    · intro z hz
      exact mem_coe.2 (mem_image_of_mem _ (mem_product.1 (mem_filter.1 (mem_coe.1 hz)).1).1)
  have e1 := pairs fun v x => v + f x = t
  have e2 := pairs fun v x => v = f x
  have e3 : #{z ∈ T ×ˢ T | f z.1 = f z.2} = ∑ v ∈ S, P v ^ 2 := by
    refine Eq.trans (by congr!) (e2.trans (sum_congr rfl fun v _ => ?_))
    rw [sq]; congr 2; ext x; simp only [mem_filter, eq_comm]
  refine (le_of_eq (Eq.trans (by congr!) e1)).trans (le_trans ?_ (le_of_eq e3.symm))
  have QP : ∑ v ∈ S, Q v ^ 2 ≤ ∑ v ∈ S, P v ^ 2 := by
    have big : ∀ v ∈ S, Q v ≠ 0 → t - v ∈ S ∧ Q v = P (t - v) ∧ v ≤ t := by
      intro v _ hv
      obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero hv)
      obtain ⟨x1, x2⟩ := mem_filter.1 hx
      have le : v ≤ t := fun j => by rw [← x2]; exact Nat.le_add_right _ _
      have eq : ∀ y, v + f y = t ↔ f y = t - v := by
        intro y
        constructor
        · intro h; funext j; have := congrFun h j; simp only [Pi.add_apply] at this; simp only [Pi.sub_apply]; omega
        · intro h; funext j; have := congrFun h j; have := le j
          simp only [Pi.sub_apply] at *; simp only [Pi.add_apply]; omega
      refine ⟨mem_image.2 ⟨x, x1, (eq x).1 x2⟩, ?_, le⟩
      change #_ = #_
      congr 1; ext y; simp only [mem_filter, eq]
    calc ∑ v ∈ S, Q v ^ 2 = ∑ v ∈ S with Q v ≠ 0, P (t - v) ^ 2 := by
          rw [sum_filter]
          apply sum_congr rfl
          intro v hv
          split_ifs with h
          · rw [(big v hv h).2.1]
          · push Not at h; rw [h]; rfl
      _ = ∑ v ∈ (S.filter fun v => Q v ≠ 0).image (fun v => t - v), P v ^ 2 := by
          rw [sum_image]
          intro v hv w hw e
          obtain ⟨v1, v2⟩ := mem_filter.1 (mem_coe.1 hv)
          obtain ⟨w1, w2⟩ := mem_filter.1 (mem_coe.1 hw)
          have a := (big v v1 v2).2.2
          have b := (big w w1 w2).2.2
          funext j
          have := congrFun e j; have := a j; have := b j
          simp only [Pi.sub_apply] at *; omega
      _ ≤ _ := by
          apply sum_le_sum_of_subset
          intro v hv
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
          obtain ⟨w1, w2⟩ := mem_filter.1 hw
          exact (big w w1 w2).1
  have key : 2 * ∑ v ∈ S, P v * Q v ≤ 2 * ∑ v ∈ S, P v ^ 2 := by
    calc _ = ∑ v ∈ S, 2 * (P v * Q v) := mul_sum _ _ _
      _ ≤ ∑ v ∈ S, (P v ^ 2 + Q v ^ 2) := sum_le_sum fun v _ => by
          have := two_mul_le_add_sq (P v) (Q v); linarith
      _ = ∑ v ∈ S, P v ^ 2 + ∑ v ∈ S, Q v ^ 2 := sum_add_distrib
      _ ≤ _ := by linarith
  exact le_trans (le_of_eq (by congr!)) (Nat.le_of_mul_le_mul_left key two_pos)

/-- Equal column sums admit the most tables. -/
theorem most_balanced (h a : ℕ) (t : Fin (a + a) → ℕ) :
    #(Sums (h + h) a t) ≤ #(Sums (h + h) a fun _ : Fin (a + a) => h) := by
  rw [balanced_pairs, split]; exact sum_pairs _ _ _

theorem few (u a : ℕ) (t : Fin n → ℕ) : #(Sums u a t) ≤ n.choose a ^ u := by
  rw [← card_tab]; exact card_filter_le _ _

/-- The lower bound for the number of regular tables. -/
theorem many (h a : ℕ) : (a + a).choose a ^ (h + h) ≤ (h + 1) ^ (a + a) * #(Sums (h + h) a fun _ : Fin (a + a) => h) := by
  rw [balanced_pairs]
  set T := Tab h (a + a) a with hT
  let R : Finset (Fin (a + a) → ℕ) := Fintype.piFinset fun _ => range (h + 1)
  have cR : #R = (h + 1) ^ (a + a) := by simp [R, Fintype.card_piFinset]
  have into : ∀ x ∈ T, cols x ∈ R := by
    intro x _
    rw [Fintype.mem_piFinset]; intro j; rw [mem_range]
    have := flip_cols x j; omega
  have e : #{z ∈ T ×ˢ T | cols z.1 = cols z.2} = ∑ v ∈ R, #{x ∈ T | cols x = v} ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun z => cols z.1) (t := R)]
    · apply sum_congr rfl
      intro v _
      rw [sq, ← card_product]
      congr 1
      ext z
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
      · rintro ⟨⟨h1, h4⟩, h2, h3⟩; exact ⟨⟨⟨h1, h2⟩, h4.trans h3.symm⟩, h4⟩
    · intro z hz
      exact mem_coe.2 (into _ (mem_product.1 (mem_filter.1 (mem_coe.1 hz)).1).1)
  rw [e, ← cR, pow_add, ← card_tab, ← hT, ← sq]
  have : #T = ∑ v ∈ R, #{x ∈ T | cols x = v} := card_eq_sum_card_fiberwise (fun x hx => mem_coe.2 (into x (mem_coe.1 hx)))
  rw [this]
  exact sq_sum_le_card_mul_sum_sq

/-- Removing rows. -/
theorem remove (q h a : ℕ) (t : Fin (a + a) → ℕ) :
    #(Sums (q + (h + h)) a t) ≤ (a + a).choose a ^ q * #(Sums (h + h) a fun _ : Fin (a + a) => h) := by
  rw [split, card_eq_sum_card_fiberwise (f := fun z => z.1) (t := Tab q (a + a) a)
    (fun z hz => mem_coe.2 (mem_product.1 (mem_filter.1 (mem_coe.1 hz)).1).1), ← card_tab, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro A _
  refine le_trans ?_ (most_balanced h a fun j => t j - cols A j)
  apply card_le_card_of_injOn (fun z => z.2)
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    refine mem_coe.2 (mem_filter.2 ⟨(mem_product.1 h3).2, ?_⟩)
    funext j
    have := congrFun h4 j
    simp only [Pi.add_apply, h2] at this
    dsimp only
    omega
  · intro z hz w hw e
    exact Prod.ext ((mem_filter.1 (mem_coe.1 hz)).2.trans (mem_filter.1 (mem_coe.1 hw)).2.symm) e

end MarginHalf
