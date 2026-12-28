module

public import Review.MarginMatchProof.Rows
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # Two linked columns are rare, whatever a few rows are

Exchanging two columns on balanced sets of rows gives 2^r regular tables from every table with a
given pair of linked columns, and the table can be recovered from the result. -/

noncomputable section
namespace MarginMatch
open Finset MarginLowRank.Answer
open scoped Classical

variable {n : ℕ}

/-- Rows with an entry 1 in column j and 0 in column l. -/
def ten (X : Fin n → Fin n → Bool) (j l : Fin n) : Finset (Fin n) := {i | X i j = true ∧ X i l = false}

lemma ten_symm {a : ℕ} {X : Fin n → Fin n → Bool} (hX : Regular a a X) (j l : Fin n) : #(ten X j l) = #(ten X l j) := by
  have h1 := hX.2 j
  have h2 := hX.2 l
  have e : ∀ u v : Fin n, #{i | X i u = true} = #(ten X u v) + #{i | X i u = true ∧ X i v = true} := by
    intro u v
    rw [← card_filter_add_card_filter_not (s := ({i | X i u = true} : Finset _)) (fun i => X i v = false), filter_filter, filter_filter]
    congr 2
    ext i; simp
  rw [e j l] at h1
  rw [e l j] at h2
  have : #{i | X i j = true ∧ X i l = true} = #{i | X i l = true ∧ X i j = true} := by congr 1; ext i; simp [and_comm]
  omega

/-- Some third column differs from column j in many rows. -/
lemma far_column {a r : ℕ} {X : Fin n → Fin n → Bool} (hX : Regular a a X) (j j' : Fin n)
    (h : n * r + a < a * (n - a)) : ∃ l, l ≠ j ∧ l ≠ j' ∧ r ≤ #(ten X j l) := by
  by_contra hh
  push Not at hh
  have tot : ∑ l, #(ten X j l) = a * (n - a) := by
    have h1 : ∀ l, #(ten X j l) = ∑ i with X i j = true, if X i l = false then 1 else 0 := by
      intro l; unfold ten; rw [← filter_filter, card_filter]
    simp only [h1]
    rw [sum_comm]
    have h2 : ∀ i, (∑ l, if X i l = false then 1 else 0) = n - a := by
      intro i
      rw [← card_filter]
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun l => X i l = true)
      rw [hX.1 i, card_univ, Fintype.card_fin] at this
      have e : #{l | X i l = false} = #{l | ¬ X i l = true} := by simp
      omega
    rw [sum_congr rfl fun i _ => h2 i, sum_const, hX.2 j, smul_eq_mul]
  have le : ∀ l, #(ten X j l) ≤ r + if l = j' then a else 0 := by
    intro l
    by_cases e : l = j
    · subst e
      have : ten X l l = ∅ := filter_eq_empty_iff.2 fun i _ h => by have := h.1.symm.trans h.2; simp at this
      rw [this]; simp
    · by_cases e' : l = j'
      · rw [ite_eq_left e']
        have : #(ten X j l) ≤ a := by
          rw [← hX.2 j]; exact card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩
        exact this.trans (Nat.le_add_left _ _)
      · have := hh l e e'; rw [ite_eq_right e']; omega
  have := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin n))) => le l
  rw [tot, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- The rows of the exchange. -/
def Good (r : ℕ) (U : Finset (Fin n)) (X : Fin n → Fin n → Bool) (j l : Fin n) (w : Fin r × Bool ↪ Fin n) : Prop :=
  ∀ x, w x ∉ U ∧ X (w x) j = !x.2 ∧ X (w x) l = x.2

lemma good_exists {a r : ℕ} {U : Finset (Fin n)} {X : Fin n → Fin n → Bool} (hX : Regular a a X) {j l : Fin n}
    (h : r + #U ≤ #(ten X j l)) : ∃ w, Good r U X j l w := by
  have pick : ∀ u v, r + #U ≤ #(ten X u v) → ∃ f : Fin r ↪ Fin n, ∀ t, f t ∈ ten X u v \ U := by
    intro u v h
    have : r ≤ #(ten X u v \ U) := by have := le_card_sdiff U (ten X u v); omega
    obtain ⟨S, sS, cS⟩ := exists_subset_card_eq this
    let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cS])).symm
    exact ⟨⟨fun t => e t, fun s t h => e.injective (Subtype.ext h)⟩, fun t => sS (e t).2⟩
  obtain ⟨f, hf⟩ := pick j l h
  obtain ⟨g, hg⟩ := pick l j (by rw [← ten_symm hX]; exact h)
  have hf' := fun t => (mem_filter.1 (mem_sdiff.1 (hf t)).1).2
  have hg' := fun t => (mem_filter.1 (mem_sdiff.1 (hg t)).1).2
  refine ⟨⟨fun x => if x.2 then g x.1 else f x.1, ?_⟩, ?_⟩
  · rintro ⟨s, b⟩ ⟨t, c⟩ h
    cases b <;> cases c <;> simp only [if_true, Bool.false_eq_true, if_false] at h
    · rw [f.injective h]
    · have := (hf' s).1; rw [h, (hg' t).2] at this; simp at this
    · have := (hg' s).2; rw [h, (hf' t).1] at this; simp at this
    · rw [g.injective h]
  · rintro ⟨t, b⟩
    cases b
    · exact ⟨(mem_sdiff.1 (hf t)).2, (hf' t).1, (hf' t).2⟩
    · exact ⟨(mem_sdiff.1 (hg t)).2, (hg' t).2, (hg' t).1⟩

/-- The exchange pattern of a subset of the pairs. -/
def tw {r : ℕ} (S : Fin r → Bool) : Equiv.Perm (Fin r × Bool) where
  toFun x := (x.1, xor (S x.1) x.2)
  invFun x := (x.1, xor (S x.1) x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The table after the exchange. -/
def exch {r : ℕ} (X : Fin n → Fin n → Bool) (j l : Fin n) (w : Fin r × Bool ↪ Fin n) (S : Fin r → Bool) :
    Fin n → Fin n → Bool := fun i y => if y = j ∨ y = l then X (Equiv.Perm.viaFintypeEmbedding (tw S) w i) y else X i y

lemma exch_row {r : ℕ} {U : Finset (Fin n)} {X : Fin n → Fin n → Bool} {j l : Fin n} {w : Fin r × Bool ↪ Fin n}
    (hw : Good r U X j l w) (S : Fin r → Bool) (i : Fin n) :
    (exch X j l w S i = X i) ∨ i ∉ U ∧ exch X j l w S i = X i ∘ Equiv.swap j l := by
  by_cases hi : i ∈ Set.range w
  · obtain ⟨⟨t, b⟩, rfl⟩ := hi
    have v : Equiv.Perm.viaFintypeEmbedding (tw S) w (w (t, b)) = w (t, xor (S t) b) := Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
    cases hS : S t
    · left
      funext y; unfold exch; rw [v, hS]; simp
    · right
      refine ⟨(hw _).1, ?_⟩
      have h1 := hw (t, b)
      have h2 := hw (t, !b)
      funext y
      have v' : Equiv.Perm.viaFintypeEmbedding (tw S) w (w (t, b)) = w (t, !b) := by rw [v, hS]; simp
      show (if y = j ∨ y = l then X (Equiv.Perm.viaFintypeEmbedding (tw S) w (w (t, b))) y else X (w (t, b)) y) = X (w (t, b)) (Equiv.swap j l y)
      rw [v']
      by_cases e : y = j
      · subst e; rw [ite_eq_left (Or.inl rfl), Equiv.swap_apply_left, h2.2.1, h1.2.2]; simp
      by_cases e' : y = l
      · subst e'; rw [ite_eq_left (Or.inr rfl), Equiv.swap_apply_right, h2.2.2, h1.2.1]
      · rw [ite_eq_right (by simp [e, e']), Equiv.swap_apply_of_ne_of_ne e e']
  · left
    funext y; unfold exch
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hi]; simp

lemma exch_reg {a r : ℕ} {U : Finset (Fin n)} {X : Fin n → Fin n → Bool} (hX : Regular a a X) {j l : Fin n}
    {w : Fin r × Bool ↪ Fin n} (hw : Good r U X j l w) (S : Fin r → Bool) : Regular a a (exch X j l w S) := by
  constructor
  · intro i
    rcases exch_row hw S i with h | ⟨-, h⟩
    · rw [h]; exact hX.1 i
    · rw [h, ← hX.1 i]
      exact card_equiv (Equiv.swap j l) fun y => by simp
  · intro y
    by_cases h : y = j ∨ y = l
    · rw [← hX.2 y]
      exact card_equiv (Equiv.Perm.viaFintypeEmbedding (tw S) w) fun i => by simp [exch, h]
    · rw [← hX.2 y]; simp [exch, h]

/-- Tables with the event E and a given pair of linked columns, told apart by a third column. -/
lemma pair_count {a r : ℕ} (U : Finset (Fin n)) (E : (Fin n → Fin n → Bool) → Prop)
    (hE : ∀ X Y, (∀ i ∈ U, X i = Y i) → E X → E Y) {j j' l : Fin n} (h1 : j ≠ j') (h2 : l ≠ j) (h3 : l ≠ j') (σ : Bool) :
    #{X : Fin n → Fin n → Bool | Regular a a X ∧ E X ∧ (∀ i, X i j = xor σ (X i j')) ∧ ∃ w, Good r U X j l w} * 2 ^ r ≤
      #{X : Fin n → Fin n → Bool | Regular a a X ∧ E X} := by
  obtain ⟨ex, ex1⟩ : ∃ ex : (Fin n → Fin n → Bool) → (Fin r → Bool) → Fin n → Fin n → Bool,
      ∀ X, (∃ w, Good r U X j l w) → ∃ w, Good r U X j l w ∧ ∀ S, ex X S = exch X j l w S := by
    refine ⟨fun X S => if h : ∃ w, Good r U X j l w then exch X j l h.choose S else X, fun X h => ?_⟩
    exact ⟨h.choose, h.choose_spec, fun S => dite_eq_left h⟩
  have c2 : 2 ^ r = #(univ : Finset (Fin r → Bool)) := by simp
  rw [c2, ← card_product]
  apply card_le_card_of_injOn (fun q => ex q.1 q.2)
  · rintro ⟨X, S⟩ hq
    obtain ⟨hq, -⟩ := mem_product.1 (mem_coe.1 hq)
    obtain ⟨-, reg, e, -, hw⟩ := mem_filter.1 hq
    obtain ⟨w, hw, hx⟩ := ex1 X hw
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    show Regular a a (ex X S) ∧ E (ex X S)
    rw [hx]
    refine ⟨exch_reg reg hw S, hE X _ (fun i hi => ?_) e⟩
    rcases exch_row hw S i with h | ⟨h, -⟩
    · exact h.symm
    · exact absurd hi h
  · rintro ⟨X, S⟩ hq ⟨X', S'⟩ hq' e
    have e0 : ex X S = ex X' S' := e
    clear e
    obtain ⟨hq, -⟩ := mem_product.1 (mem_coe.1 hq)
    obtain ⟨hq', -⟩ := mem_product.1 (mem_coe.1 hq')
    obtain ⟨-, -, -, lk, hw⟩ := mem_filter.1 hq
    obtain ⟨-, -, -, lk', hw'⟩ := mem_filter.1 hq'
    obtain ⟨w, hw, hx⟩ := ex1 X hw
    obtain ⟨w', hw', hx'⟩ := ex1 X' hw'
    have e : exch X j l w S = exch X' j l w' S' := by rw [← hx, ← hx']; exact e0
    have oth : ∀ i y, y ≠ j → y ≠ l → X i y = X' i y := by
      intro i y y1 y2
      have := congrFun (congrFun e i) y
      simpa [exch, y1, y2] using this
    have cj : ∀ i, X i j = X' i j := fun i => by rw [show X i j = xor σ (X i j') from lk i, show X' i j = xor σ (X' i j') from lk' i, oth i j' h1.symm h3.symm]
    have cl : ∀ i, X i l = X' i l := by
      intro i
      have both : ∀ (Z : Fin n → Fin n → Bool) (v : Fin r × Bool ↪ Fin n) T, Good r U Z j l v →
          (exch Z j l v T i j).toNat + (exch Z j l v T i l).toNat = (Z i j).toNat + (Z i l).toNat := by
        intro Z v T hv
        rcases exch_row hv T i with h | ⟨-, h⟩
        · rw [h]
        · rw [h]; simp [add_comm]
      have b1 := both X w S hw
      have b2 := both X' w' S' hw'
      rw [e, b2, cj] at b1
      have : (X i l).toNat = (X' i l).toNat := by omega
      revert this; cases X i l <;> cases X' i l <;> simp
    have XX : X = X' := by
      funext i y
      by_cases y1 : y = j
      · rw [y1]; exact cj i
      by_cases y2 : y = l
      · rw [y2]; exact cl i
      exact oth i y y1 y2
    subst XX
    refine Prod.ext rfl (funext fun t => ?_)
    show S t = S' t
    have e' : exch X j l w S = exch X j l w S' := by rw [← hx, ← hx]; exact e0
    have val : ∀ T : Fin r → Bool, exch X j l w T (w (t, false)) j = !(T t) := by
      intro T
      unfold exch
      rw [ite_eq_left (Or.inl rfl), Equiv.Perm.viaFintypeEmbedding_apply_image]
      show X (w (t, xor (T t) false)) j = _
      rw [(hw _).2.1]; simp
    have := congrFun (congrFun e' (w (t, false))) j
    rw [val, val] at this
    simpa using this

lemma xor_link {p : ℝ} {X : Fin n → Fin n → Bool} {j j' : Fin n} (h : Linked p (fun j i => X i j) j j') :
    ∃ σ, ∀ i, X i j = xor σ (X i j') := by
  rcases h with h | ⟨-, h⟩
  · exact ⟨false, fun i => by simpa using congrFun h i⟩
  · exact ⟨true, fun i => by simpa using h i⟩

/-- An event about a few rows and a linked pair of columns. -/
theorem columns_rare {a r : ℕ} {p : ℝ} (U : Finset (Fin n)) (E : (Fin n → Fin n → Bool) → Prop)
    (hE : ∀ X Y, (∀ i ∈ U, X i = Y i) → E X → E Y) (room : n * (r + #U) + a < a * (n - a)) :
    pr n n a a (fun X => E X ∧ ∃ j j', j ≠ j' ∧ Linked p (fun j i => X i j) j j') ≤
      2 * n ^ 3 / 2 ^ r * pr n n a a E := by
  have cnt : #{X : Fin n → Fin n → Bool | Regular a a X ∧ E X ∧ ∃ j j', j ≠ j' ∧ Linked p (fun j i => X i j) j j'} * 2 ^ r ≤
      2 * n ^ 3 * #{X : Fin n → Fin n → Bool | Regular a a X ∧ E X} := by
    let G : (Fin n × Fin n × Fin n) × Bool → Finset (Fin n → Fin n → Bool) := fun q =>
      if q.1.1 ≠ q.1.2.1 ∧ q.1.2.2 ≠ q.1.1 ∧ q.1.2.2 ≠ q.1.2.1 then
        ({X : Fin n → Fin n → Bool | Regular a a X ∧ E X ∧ (∀ i, X i q.1.1 = xor q.2 (X i q.1.2.1)) ∧ ∃ w, Good r U X q.1.1 q.1.2.2 w} : Finset _)
      else ∅
    have sub : ({X : Fin n → Fin n → Bool | Regular a a X ∧ E X ∧ ∃ j j', j ≠ j' ∧ Linked p (fun j i => X i j) j j'} : Finset _) ⊆
        univ.biUnion G := by
      intro X hX
      obtain ⟨-, reg, e, j, j', ne, lk⟩ := mem_filter.1 hX
      obtain ⟨l, l1, l2, l3⟩ := far_column reg j j' room
      obtain ⟨σ, hσ⟩ := xor_link lk
      refine mem_biUnion.2 ⟨((j, j', l), σ), mem_univ _, ?_⟩
      simp only [G]
      rw [ite_eq_left ⟨ne, l1, l2⟩]
      exact mem_filter.2 ⟨mem_univ _, reg, e, hσ, good_exists reg l3⟩
    calc _ ≤ (∑ q, #(G q)) * 2 ^ r := Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ q, #(G q) * 2 ^ r := sum_mul _ _ _
      _ ≤ ∑ _q : (Fin n × Fin n × Fin n) × Bool, #{X : Fin n → Fin n → Bool | Regular a a X ∧ E X} := by
          refine sum_le_sum fun q _ => ?_
          simp only [G]
          split_ifs with h
          · exact pair_count U E hE h.1 h.2.1 h.2.2 q.2
          · simp
      _ = _ := by
          rw [sum_const, card_univ, smul_eq_mul]
          congr 1
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  unfold pr
  rw [← mul_div_assoc]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have cnt' : ((#{X : Fin n → Fin n → Bool | Regular a a X ∧ E X ∧ ∃ j j', j ≠ j' ∧ Linked p (fun j i => X i j) j j'} * 2 ^ r : ℕ) : ℝ) ≤
      ((2 * n ^ 3 * #{X : Fin n → Fin n → Bool | Regular a a X ∧ E X} : ℕ) : ℝ) := by exact_mod_cast cnt
  push_cast at cnt'
  convert cnt' using 3
  congr 1; ext X; simp only [mem_filter]

end MarginMatch
