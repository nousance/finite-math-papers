module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The two tests for a signed difference

Companion to Paper 11 on prescribed off-diagonal entries, Sections 2 and 3: Lemma 2.1, Proposition 2.2
and Lemma 3.1 for the matrix (4), defined entry by entry through the reverse scan. Positions are
counted from zero here, so `k - i` in the paper is the number `k - (i + 1)` of positions after `i`. -/

noncomputable section
namespace FiniteMath.Verification.SymmQuadraticSteps
open Matrix Finset
open scoped Classical

/-- The labels at one position: the affine functions `z ↦ u + v z` on a finite field. -/
def Label (F : Type) [Field F] : Type := {f : F → F // ∃ u v : F, ∀ z, f z = u + v * z}

instance (F : Type) [Field F] [Fintype F] : Fintype (Label F) :=
  inferInstanceAs (Fintype {f : F → F // ∃ u v : F, ∀ z, f z = u + v * z})

/-- The choices made before the matrix is written down, for `k` positions and `w` signed differences:
a finite field at each position, any order of the labels there, and different reserved evaluation
points for all later positions `t`, all `j` and both signs (`true` is `+`, `false` is `-`).
The values `point i t j σ` with `t ≤ i` are never used. -/
structure Choices (k w : ℕ) where
  F : Fin k → Type
  field : ∀ i, Field (F i)
  finite : ∀ i, Fintype (F i)
  order : ∀ i, LinearOrder (Label (F i))
  point : ∀ i : Fin k, Fin k → Fin w → Bool → F i
  distinct : ∀ (i t t' : Fin k) (j j' : Fin w) (σ σ' : Bool), i < t → i < t' →
    point i t j σ = point i t' j' σ' → t = t' ∧ j = j' ∧ σ = σ'

attribute [instance] Choices.field Choices.finite Choices.order

variable {k w : ℕ}

/-- The size `q_i` of the field at position `i`. -/
def Choices.q (S : Choices k w) (i : Fin k) : ℕ := Fintype.card (S.F i)

/-- The row and column indices: all words of `k` labels. -/
abbrev Choices.Word (S : Choices k w) : Type := ∀ i, Label (S.F i)

/-- The lexicographic order of the words. -/
def Before {S : Choices k w} (x y : S.Word) : Prop := ∃ i, (∀ h, h < i → x h = y h) ∧ x i < y i

/-- At position `i`, the evaluations of `x_i` and `y_i` reserved for `t`, `j`, `σ` agree. -/
def Agree {S : Choices k w} (x y : S.Word) (i t : Fin k) (j : Fin w) (σ : Bool) : Prop :=
  (x i).1 (S.point i t j σ) = (y i).1 (S.point i t j σ)

/-- The two reflections. -/
inductive Rule | symmetric | alternating

/-- `D_i = [x_i ≠ y_i]`. -/
def D {S : Choices k w} (x y : S.Word) (i : Fin k) : ℤ := if x i ≠ y i then 1 else 0

/-- `s_i` for either rule. -/
def s (R : Rule) {S : Choices k w} (x y : S.Word) (i : Fin k) : ℤ :=
  match R with
  | .symmetric => D x y i
  | .alternating => if x i < y i then 1 else if x i = y i then 0 else -1

/-- The initial bits `(P, N)` at position `t`, for the sign `e = ε_j`. -/
def start (R : Rule) {S : Choices k w} (x y : S.Word) (t : Fin k) (e : ℤ) : ℤ × ℤ :=
  (if e * s R x y t = 1 then 1 else 0, if e * s R x y t = -1 then 1 else 0)

/-- The update of the two bits at a position `i` before `t`, by the table of the paper. (Both
evaluations never agree when `x_i ≠ y_i`, by Lemma 2.1.) -/
def update (R : Rule) {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (i : Fin k)
    (b : ℤ × ℤ) : ℤ × ℤ :=
  let u : ℤ := D x y t * if s R x y i = 1 then 1 else 0
  let v : ℤ := D x y t * if s R x y i = -1 then 1 else 0
  if x i = y i then b
  else if Agree x y i t j true then (b.1, v)
  else if Agree x y i t j false then (u, b.2)
  else (u, u)

/-- The final bits: start at `t` and scan the positions before `t` in reverse order. (`foldr` applies
the last position of the list first.) -/
def bits (R : Rule) {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (e : ℤ) : ℤ × ℤ :=
  ((List.finRange k).filter (· < t)).foldr (update R x y t j) (start R x y t e)

/-- `H = P - N`. -/
def H (R : Rule) {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (e : ℤ) : ℤ :=
  (bits R x y t j e).1 - (bits R x y t j e).2

variable {K : Type} [Field K]

/-- The matrix (4), with entries `∑ t, ∑ j, λ_j H_(t j)` in `K`. -/
def A (S : Choices k w) (R : Rule) (ε : Fin w → ℤ) (lam : Fin w → K) : Matrix S.Word S.Word K :=
  Matrix.of fun x y => ∑ t, ∑ j, lam j * (H R x y t j (ε j) : K)

/-- There are `q²` labels over a field with `q` elements. -/
theorem card_label (F : Type) [Field F] [Fintype F] :
    Fintype.card (Label F) = Fintype.card F ^ 2 := by
  let f : F × F → Label F := fun p => ⟨fun z => p.1 + p.2 * z, p.1, p.2, fun _ => rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u, v⟩ ⟨u', v'⟩ h
      have h' : ∀ z, u + v * z = u' + v' * z := fun z => congrFun (congrArg Subtype.val h) z
      have h0 : u = u' := by simpa using h' 0
      have h1 := h' 1
      subst h0
      simpa using h1
    · rintro ⟨g, u, v, h⟩
      exact ⟨(u, v), Subtype.ext (funext fun z => (h z).symm)⟩
  rw [← Fintype.card_of_bijective hf, Fintype.card_prod, sq]

/-- The construction can be started for all prime powers `q_i ≥ 2w(k-i)`. -/
theorem choices_exist (k w : ℕ) (q : Fin k → ℕ) (hq : ∀ i, IsPrimePow (q i))
    (large : ∀ i : Fin k, 2 * w * (k - (i.val + 1)) ≤ q i) :
    ∃ S : Choices k w, ∀ i, S.q i = q i := by
  have field : ∀ i, ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q i := by
    intro i
    obtain ⟨p, n, hp, hn, h⟩ := (isPrimePow_nat_iff _).mp (hq i)
    have := Fact.mk hp
    let : Fintype (GaloisField p n) := Fintype.ofFinite _
    exact ⟨GaloisField p n, inferInstance, inferInstance,
      (Fintype.card_eq_nat_card.trans (GaloisField.card p n hn.ne')).trans h⟩
  choose F hF hF' hcard using field
  have emb : ∀ i, Nonempty (({t : Fin k // i < t} × Fin w × Bool) ↪ F i) := by
    intro i
    apply Function.Embedding.nonempty_of_card_le
    rw [hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_subtype]
    have : (univ.filter (i < ·)).card = k - (i.val + 1) := by
      rw [show univ.filter (i < ·) = Finset.Ioi i by ext; simp, Fin.card_Ioi]
      omega
    rw [this]
    exact le_trans (le_of_eq (by ring)) (large i)
  let e := fun i => (emb i).some
  let o : ∀ i, LinearOrder (Label (F i)) := fun i =>
    LinearOrder.lift' (Fintype.equivFin (Label (F i))) (Equiv.injective _)
  refine ⟨⟨F, hF, hF', o, fun i t j σ => if h : i < t then e i (⟨t, h⟩, j, σ) else 0, ?_⟩, hcard⟩
  intro i t t' j j' σ σ' h h' eq
  simp only [dite_eq_left h, dite_eq_left h'] at eq
  have := (e i).injective eq
  simpa using this

/-- Lemma 2.1. Equal labels agree in all evaluations. Different labels agree in at most one, across all
later positions, summands and signs. -/
theorem one_match (S : Choices k w) (x y : S.Word) (i : Fin k) :
    (x i = y i → ∀ (t : Fin k) (j : Fin w) (σ : Bool), i < t → Agree x y i t j σ) ∧
    (x i ≠ y i → ∀ (t t' : Fin k) (j j' : Fin w) (σ σ' : Bool), i < t → i < t' →
      Agree x y i t j σ → Agree x y i t' j' σ' → t = t' ∧ j = j' ∧ σ = σ') := by
  constructor
  · intro h t j σ _
    rw [Agree, h]
  · intro h t t' j j' σ σ' ht ht' h1 h2
    apply S.distinct i t t' j j' σ σ' ht ht'
    by_contra hne
    apply h
    unfold Agree at h1 h2
    obtain ⟨u, v, hx⟩ := (x i).2
    obtain ⟨u', v', hy⟩ := (y i).2
    rw [hx, hy] at h1 h2
    have h3 : (v - v') * (S.point i t j σ - S.point i t' j' σ') = 0 := by linear_combination h1 - h2
    have h4 : v = v' := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hne))
    subst h4
    have h5 : u = u' := add_right_cancel h1
    subst h5
    exact Subtype.ext (funext fun z => (hx z).trans (hy z).symm)

theorem D_symm {S : Choices k w} (x y : S.Word) (i : Fin k) : D y x i = D x y i := by
  simp only [D, ne_comm]

theorem D_or {S : Choices k w} (x y : S.Word) (i : Fin k) : D x y i = 0 ∨ D x y i = 1 := by
  unfold D; split <;> simp

theorem agree_symm {S : Choices k w} (x y : S.Word) (i t : Fin k) (j : Fin w) (σ : Bool) :
    Agree y x i t j σ ↔ Agree x y i t j σ := eq_comm

theorem s_symmetric {S : Choices k w} (x y : S.Word) (i : Fin k) :
    s .symmetric y x i = s .symmetric x y i := D_symm x y i

theorem s_alternating {S : Choices k w} (x y : S.Word) (i : Fin k) :
    s .alternating y x i = - s .alternating x y i := by
  simp only [s]
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · simp [h, h.not_gt, h.ne']
  · simp [h]
  · simp [h, h.not_gt, h.ne']

theorem s_ne {S : Choices k w} (x y : S.Word) (i : Fin k) (h : x i ≠ y i) :
    s .alternating x y i = 1 ∨ s .alternating x y i = -1 := by
  simp only [s, ite_eq_right h]
  split <;> simp

theorem s_eq (R : Rule) {S : Choices k w} (x y : S.Word) (i : Fin k) (h : x i = y i) :
    s R x y i = 0 := by
  cases R <;> simp [s, D, h]

theorem s_lt (R : Rule) {S : Choices k w} (x y : S.Word) (i : Fin k) (h : x i < y i) :
    s R x y i = 1 := by
  cases R <;> simp [s, D, h, h.ne]

/-- A property of the two bits that holds at the start and is kept by updates holds at the end. -/
theorem fold_ind {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (j : Fin w)
    (C : ℤ × ℤ → Prop) (l : List (Fin k)) (b : ℤ × ℤ) (h0 : C b)
    (h : ∀ i b, C b → C (update R x y t j i b)) : C (l.foldr (update R x y t j) b) := by
  induction l with
  | nil => exact h0
  | cons i l ih => exact h i _ ih

/-- Each bit is `0` or `D_t`. -/
def Small (d : ℤ) (b : ℤ × ℤ) : Prop := (b.1 = 0 ∨ b.1 = d) ∧ (b.2 = 0 ∨ b.2 = d)

theorem start_small {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (e : ℤ) :
    Small (D x y t) (start R x y t e) := by
  by_cases h : x t = y t
  · simp [Small, start, s_eq R x y t h]
  · have : D x y t = 1 := ite_eq_left h
    rw [this]
    unfold start Small
    constructor <;> dsimp only <;> split <;> simp

theorem update_small {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (j : Fin w) (i : Fin k)
    (b : ℤ × ℤ) (h : Small (D x y t) b) : Small (D x y t) (update R x y t j i b) := by
  have aux : ∀ (p : Prop) [Decidable p], D x y t * (if p then 1 else 0) = 0 ∨
      D x y t * (if p then 1 else 0) = D x y t := by
    intro p _; split <;> simp
  unfold update
  dsimp only
  split
  · exact h
  split
  · exact ⟨h.1, aux _⟩
  split
  · exact ⟨aux _, h.2⟩
  · exact ⟨aux _, aux _⟩

theorem fold_small {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (j : Fin w) (e : ℤ)
    (l : List (Fin k)) : Small (D x y t) (l.foldr (update R x y t j) (start R x y t e)) :=
  fold_ind R x y t j _ l _ (start_small R x y t e) (update_small R x y t j)

theorem bits_symmetric {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (e : ℤ) :
    bits .symmetric y x t j e = bits .symmetric x y t j e := by
  have h1 : start .symmetric y x t e = start .symmetric x y t e := by
    simp only [start, s_symmetric x y]
  have h2 : update .symmetric y x t j = update .symmetric x y t j := by
    funext i b
    simp only [update, s_symmetric x y, D_symm x y, agree_symm x y, eq_comm (a := y i)]
  rw [bits, bits, h1, h2]

/-- Under the alternating rule each bit `b` becomes `D_t - b`. -/
theorem bits_alternating {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (e : ℤ)
    (he : e = 1 ∨ e = -1) :
    bits .alternating y x t j e =
      (D x y t - (bits .alternating x y t j e).1, D x y t - (bits .alternating x y t j e).2) := by
  unfold bits
  induction (List.finRange k).filter (· < t) with
  | nil =>
    simp only [List.foldr_nil, start, s_alternating x y]
    by_cases h : x t = y t
    · simp [D, s_eq _ x y t h, h]
    · have hD : D x y t = 1 := ite_eq_left h
      rw [hD]
      rcases s_ne x y t h with h | h <;> rcases he with he | he <;> rw [h, he] <;> norm_num
  | cons i l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    generalize l.foldr (update .alternating x y t j) (start .alternating x y t e) = b
    simp only [update, s_alternating x y, D_symm x y, agree_symm x y, eq_comm (a := y i)]
    by_cases h : x i = y i
    · simp only [ite_eq_left h]
    simp only [ite_eq_right h]
    rcases s_ne x y i h with h | h <;> rw [h] <;> by_cases h1 : Agree x y i t j true <;>
      by_cases h2 : Agree x y i t j false <;> simp [h1, h2]

/-- Positions where the words agree change nothing. -/
theorem fold_equal {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (j : Fin w)
    (l : List (Fin k)) (b : ℤ × ℤ) (h : ∀ i ∈ l, x i = y i) :
    l.foldr (update R x y t j) b = b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih fun i hi => h i (List.mem_cons_of_mem _ hi), update]
    exact ite_eq_left (h i List.mem_cons_self)

/-- The scan split at a position `i < t`. -/
theorem split (t i : Fin k) (h : i < t) : ∃ l l' : List (Fin k),
    (List.finRange k).filter (· < t) = l ++ i :: l' ∧ ∀ h ∈ l, h < i := by
  have hm : i ∈ (List.finRange k).filter (· < t) := by simp [h]
  obtain ⟨l, l', e⟩ := List.append_of_mem hm
  refine ⟨l, l', e, ?_⟩
  have hp : ((List.finRange k).filter (· < t)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange k).filter _
  rw [e, List.pairwise_append] at hp
  exact fun h hh => hp.2.2 h hh i List.mem_cons_self

/-- The difference for one pair, when `i` is the first position where the words differ. -/
theorem H_first {S : Choices k w} (R : Rule) (x y : S.Word) (i : Fin k)
    (eq : ∀ h, h < i → x h = y h) (lt : x i < y i) (t : Fin k) (j : Fin w) (e : ℤ)
    (he : e = 1 ∨ e = -1) :
    (t < i → H R x y t j e = 0) ∧ (t = i → H R x y t j e = e) ∧
    (i < t → H R x y t j e = 0 ∨ H R x y t j e = 1 ∧ ∃ σ, Agree x y i t j σ) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · have hs := fold_small R x y t j e ((List.finRange k).filter (· < t))
    have hD : D x y t = 0 := by simp [D, eq t h]
    rw [hD] at hs
    simp only [Small, or_self] at hs
    simp only [H, bits, hs.1, hs.2, sub_self]
  · rintro rfl
    have : bits R x y t j e = start R x y t e :=
      fold_equal R x y t j _ _ fun h hh => eq h (by simpa using hh)
    simp only [H, this, start, s_lt R x y t lt, mul_one]
    rcases he with he | he <;> rw [he] <;> norm_num
  · obtain ⟨l, l', hl, hll⟩ := split t i h
    have : bits R x y t j e =
        update R x y t j i (l'.foldr (update R x y t j) (start R x y t e)) := by
      rw [bits, hl, List.foldr_append, List.foldr_cons]
      exact fold_equal R x y t j _ _ fun h hh => eq h (hll h hh)
    have hs := fold_small R x y t j e l'
    rw [H, this]
    generalize l'.foldr (update R x y t j) (start R x y t e) = b at hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [update, s_lt R x y i lt, ite_eq_right lt.ne]
    by_cases h1 : Agree x y i t j true
    · rw [ite_eq_left h1]
      rcases D_or x y t with hD | hD <;> rw [hD] at hs1 ⊢ <;> rcases hs1 with h | h <;> rw [h] <;>
        first
        | (left; norm_num; done)
        | exact Or.inr ⟨by norm_num, true, h1⟩
    rw [ite_eq_right h1]
    by_cases h2 : Agree x y i t j false
    · rw [ite_eq_left h2]
      rcases D_or x y t with hD | hD <;> rw [hD] at hs2 ⊢ <;> rcases hs2 with h | h <;> rw [h] <;>
        first
        | (left; norm_num; done)
        | exact Or.inr ⟨by norm_num, false, h2⟩
    rw [ite_eq_right h2]
    left
    exact sub_self _

/-- Proposition 2.2. Let `a` and `l_j` be in `L`, let `ε_j` be `1` or `-1`, and let
`a = ∑ j, ε_j λ_j` with `λ_j = l_j - a`. For any choices the matrix is hollow, has the chosen reflection
and has its entries above the diagonal, in the lexicographic order of the words, in `L`. -/
theorem correct (S : Choices k w) (R : Rule) (L : Finset K) (a : K) (ha : a ∈ L)
    (l : Fin w → K) (hl : ∀ j, l j ∈ L) (ε : Fin w → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (signed : a = ∑ j, (ε j : K) * (l j - a)) :
    (∀ x, A S R ε (fun j => l j - a) x x = 0) ∧
    (∀ x y, A S R ε (fun j => l j - a) y x =
      match R with
      | .symmetric => A S R ε (fun j => l j - a) x y
      | .alternating => -A S R ε (fun j => l j - a) x y) ∧
    ∀ x y, Before x y → A S R ε (fun j => l j - a) x y ∈ L := by
  have refl : ∀ x y, A S R ε (fun j => l j - a) y x =
      match R with
      | .symmetric => A S R ε (fun j => l j - a) x y
      | .alternating => -A S R ε (fun j => l j - a) x y := by
    intro x y
    cases R
    · simp only [A, Matrix.of_apply, H, bits_symmetric x y]
    · simp only [A, Matrix.of_apply, H]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [bits_alternating x y t j _ (hε j)]
      push_cast
      ring
  refine ⟨fun x => ?_, refl, fun x y hxy => ?_⟩
  · simp only [A, Matrix.of_apply]
    refine sum_eq_zero fun t _ => sum_eq_zero fun j _ => ?_
    have : bits R x x t j (ε j) = start R x x t (ε j) := fold_equal R x x t j _ _ fun _ _ => rfl
    simp [H, this, start, s_eq R x x t rfl]
  · obtain ⟨i, eq, lt⟩ := hxy
    have first := fun t j => H_first R x y i eq lt t j (ε j) (hε j)
    simp only [A, Matrix.of_apply]
    let g : Fin k × Fin w → K := fun p =>
      if i < p.1 then (l p.2 - a) * (H R x y p.1 p.2 (ε p.2) : K) else 0
    have total : (∑ t, ∑ j, (l j - a) * (H R x y t j (ε j) : K)) = a + ∑ p, g p := by
      have h1 : a = ∑ t, if t = i then ∑ j, (ε j : K) * (l j - a) else 0 := by
        rw [Finset.sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
        exact signed
      rw [Fintype.sum_prod_type]
      nth_rw 2 [h1]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rcases lt_trichotomy t i with h | h | h
      · simp [g, (first t _).1 h, h.ne, h.not_gt]
      · subst h
        simp [g, (first t _).2.1 rfl, mul_comm]
      · simp [g, h.ne', h]
    rw [total]
    by_cases hz : ∀ p, g p = 0
    · simpa [hz] using ha
    push Not at hz
    obtain ⟨p, hp⟩ := hz
    have live : ∀ p, g p ≠ 0 → i < p.1 ∧ g p = l p.2 - a ∧ ∃ σ, Agree x y i p.1 p.2 σ := by
      intro p hp
      have h : i < p.1 := by
        by_contra h
        exact hp (ite_eq_right h)
      simp only [g, ite_eq_left h] at hp ⊢
      rcases (first p.1 p.2).2.2 h with h0 | ⟨h1, h2⟩
      · simp [h0] at hp
      · exact ⟨h, by simp [h1], h2⟩
    obtain ⟨h1, h2, σ, h3⟩ := live p hp
    rw [Finset.sum_eq_single p ?_ (by simp), h2, add_sub_cancel]
    · exact hl _
    · intro p' _ hne
      by_contra hp'
      obtain ⟨h1', _, σ', h3'⟩ := live p' hp'
      have := (one_match S x y i).2 lt.ne _ _ _ _ _ _ h1' h1 h3' h3
      exact hne (Prod.ext this.1 this.2.1)

/-- A matrix has rank at most the number of its possible row data. -/
theorem rank_rows {m β : Type} [Fintype m] [Fintype β] (M : Matrix m m K) (f : m → β)
    (h : ∀ x x', f x = f x' → ∀ y, M x y = M x' y) : M.rank ≤ Fintype.card β := by
  let N : Matrix β m K := Matrix.of fun b y => if hb : ∃ x, f x = b then M hb.choose y else 0
  have : M = N.submatrix f id := by
    ext x y
    have hb : ∃ x', f x' = f x := ⟨x, rfl⟩
    simp only [N, Matrix.submatrix_apply, Matrix.of_apply, dite_eq_left hb, id]
    exact h _ _ hb.choose_spec.symm y
  rw [this]
  exact (N.rank_submatrix_le f id).trans N.rank_le_card_height

theorem rank_add_le' {m : Type} [Fintype m] (X Y : Matrix m m K) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin X,
    ← Matrix.finrank_range_mulVecLin Y, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_smul_le' {m : Type} [Fintype m] (c : K) (X : Matrix m m K) :
    (c • X).rank ≤ X.rank := by
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    Matrix.rank_mul_le_right (c • (1 : Matrix m m K)) X

theorem rank_sum_le' {m ι : Type} [Fintype m] (s : Finset ι) (B : ι → Matrix m m K) :
    (∑ i ∈ s, B i).rank ≤ ∑ i ∈ s, (B i).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

/-- The bit `P` for `σ = true`, the bit `N` for `σ = false`. -/
def side (σ : Bool) (b : ℤ × ℤ) : ℤ := if σ then b.1 else b.2

/-- A bit is kept where its own evaluations agree. -/
theorem fold_agree {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (j : Fin w) (σ : Bool)
    (l : List (Fin k)) (b : ℤ × ℤ) (hl : ∀ i ∈ l, i < t) (h : ∀ i ∈ l, Agree x y i t j σ) :
    side σ (l.foldr (update R x y t j) b) = side σ b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ← ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    generalize l.foldr (update R x y t j) b = b'
    have hi := h i List.mem_cons_self
    have hit := hl i List.mem_cons_self
    unfold update
    dsimp only
    split
    · rfl
    · rename_i hne
      cases σ
      · have : ¬ Agree x y i t j true := fun h' => by
          have := (one_match S x y i).2 hne _ _ _ _ _ _ hit hit hi h'
          simp at this
        rw [ite_eq_right this, ite_eq_left hi]
        rfl
      · rw [ite_eq_left hi]
        rfl

/-- A failed test sets its bit independently of the previous value. -/
theorem update_fail {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (j : Fin w) (σ : Bool)
    (i : Fin k) (h : ¬ Agree x y i t j σ) (b b' : ℤ × ℤ) :
    side σ (update R x y t j i b) = side σ (update R x y t j i b') := by
  have hne : x i ≠ y i := fun e => h (by rw [Agree, e])
  unfold update
  dsimp only
  rw [ite_eq_right hne, ite_eq_right hne]
  cases σ
  · rw [ite_eq_right h, ite_eq_right h]
    split <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]
    split <;> rfl

/-- `i` is the least position before `t` where the evaluations disagree, or `t` if they all agree. -/
def Last {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (σ : Bool) (i : Fin k) : Prop :=
  (∀ h, h < i → Agree x y h t j σ) ∧ (i < t → ¬ Agree x y i t j σ)

/-- The value of the bit on piece `i`. -/
def last {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (j : Fin w) (σ : Bool) (e : ℤ)
    (i : Fin k) : ℤ :=
  if i < t then side σ (update R x y t j i (0, 0)) else side σ (start R x y t e)

theorem last_eq {S : Choices k w} (R : Rule) (x y : S.Word) (t : Fin k) (j : Fin w) (σ : Bool)
    (e : ℤ) (i : Fin k) (hi : i ≤ t) (h : Last x y t j σ i) :
    side σ (bits R x y t j e) = last R x y t j σ e i := by
  rcases hi.lt_or_eq with lt | rfl
  · obtain ⟨l, l', hl, hll⟩ := split t i lt
    rw [last, ite_eq_left lt, bits, hl, List.foldr_append, List.foldr_cons,
      fold_agree R x y t j σ l _ (fun h hh => (hll h hh).trans lt) (fun h' hh => h.1 h' (hll h' hh))]
    exact update_fail R x y t j σ i (h.2 lt) _ _
  · rw [last, ite_eq_right (lt_irrefl _), bits]
    exact fold_agree R x y i j σ _ _ (fun h hh => by simpa using hh)
      (fun h' hh => h.1 h' (by simpa using hh))

theorem last_unique {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (σ : Bool)
    (i i' : Fin k) (hi : i ≤ t) (hi' : i' ≤ t) (h : Last x y t j σ i) (h' : Last x y t j σ i') :
    i = i' := by
  rcases lt_trichotomy i i' with lt | h0 | lt
  · exact absurd (h'.1 i lt) (h.2 (lt.trans_le hi'))
  · exact h0
  · exact absurd (h.1 i' lt) (h'.2 (lt.trans_le hi))

theorem last_exists {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (σ : Bool) :
    ∃ i, i ≤ t ∧ Last x y t j σ i := by
  let B : Finset (Fin k) := univ.filter fun i => i ≤ t ∧ (i < t → ¬ Agree x y i t j σ)
  have hB : B.Nonempty := ⟨t, by simp [B]⟩
  have hm := B.min'_mem hB
  simp only [B, mem_filter, mem_univ, true_and] at hm
  refine ⟨B.min' hB, hm.1, fun h hh => ?_, hm.2⟩
  by_contra hc
  have : h ∈ B := by
    simp only [B, mem_filter, mem_univ, true_and]
    exact ⟨(hh.trans_le hm.1).le, fun _ => hc⟩
  exact absurd (B.min'_le h this) (not_le.mpr hh)

/-- Piece `i` of the matrix of one bit. -/
def piece (K : Type) [Field K] (S : Choices k w) (R : Rule) (t : Fin k) (j : Fin w) (σ : Bool)
    (e : ℤ) (i : Fin k) : Matrix S.Word S.Word K :=
  Matrix.of fun x y => if Last x y t j σ i then (last R x y t j σ e i : K) else 0

theorem sum_piece (S : Choices k w) (R : Rule) (t : Fin k) (j : Fin w) (σ : Bool) (e : ℤ) :
    (Matrix.of fun x y : S.Word => (side σ (bits R x y t j e) : K)) =
      ∑ i ∈ univ.filter (· ≤ t), piece K S R t j σ e i := by
  ext x y
  obtain ⟨i, hi, h⟩ := last_exists x y t j σ
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp only [piece, Matrix.of_apply, ite_eq_left h, last_eq R x y t j σ e i hi h]
  · intro i' hi' hne
    simp only [piece, Matrix.of_apply]
    exact ite_eq_right fun h' => hne (last_unique x y t j σ i' i (by simpa using hi') hi h' h)
  · intro h'
    exact absurd (by simp [hi]) h'

theorem last_congr (S : Choices k w) (t : Fin k) (j : Fin w) (σ : Bool) (i : Fin k)
    (x x' y : S.Word) (h : ∀ h, h < i → (x h).1 (S.point h t j σ) = (x' h).1 (S.point h t j σ))
    (hi : x i = x' i) : Last x y t j σ i ↔ Last x' y t j σ i := by
  unfold Last
  refine and_congr (forall_congr' fun h' => forall_congr' fun hh => ?_) ?_
  · rw [Agree, Agree, h h' hh]
  · rw [Agree, Agree, hi]

theorem last_value (S : Choices k w) (R : Rule) (t : Fin k) (j : Fin w) (σ : Bool) (e : ℤ)
    (i : Fin k) (x x' y : S.Word) (hi : x i = x' i) (ht : x t = x' t) :
    last R x y t j σ e i = last R x' y t j σ e i := by
  have hs : ∀ i, x i = x' i → s R x y i = s R x' y i := by
    intro i h
    cases R <;> simp only [s, D, h]
  have hD : D x y t = D x' y t := by simp only [D, ht]
  simp only [last, update, start, hs i hi, hs t ht, hD, hi, Agree]
  congr!

theorem piece_rank (S : Choices k w) (R : Rule) (t : Fin k) (j : Fin w) (σ : Bool) (e : ℤ)
    (i : Fin k) : (piece K S R t j σ e i).rank ≤
      (∏ h ∈ univ.filter (· < i), S.q h) * S.q i ^ 2 * if i = t then 1 else S.q t ^ 2 := by
  have hc : Fintype.card (∀ h : {h : Fin k // h < i}, S.F h) =
      ∏ h ∈ univ.filter (· < i), S.q h := by
    rw [Fintype.card_pi]
    exact (Finset.prod_subtype (univ.filter (· < i)) (by simp) S.q).symm
  by_cases hit : i = t
  · subst hit
    rw [ite_eq_left rfl, mul_one]
    refine (rank_rows (piece K S R i j σ e i)
      (fun x => ((fun h => (x h.1).1 (S.point h.1 i j σ), x i) :
        (∀ h : {h : Fin k // h < i}, S.F h) × Label (S.F i))) ?_).trans ?_
    · intro x x' hx y
      obtain ⟨h1, h2⟩ := Prod.mk.inj hx
      simp only [piece, Matrix.of_apply, last_value S R i j σ e i x x' y h2 h2,
        last_congr S i j σ i x x' y (fun h hh => congrFun h1 ⟨h, hh⟩) h2]
    · rw [Fintype.card_prod, hc, card_label]
      exact le_rfl
  · rw [ite_eq_right hit]
    refine (rank_rows (piece K S R t j σ e i)
      (fun x => (((fun h => (x h.1).1 (S.point h.1 t j σ), x i), x t) :
        ((∀ h : {h : Fin k // h < i}, S.F h) × Label (S.F i)) × Label (S.F t))) ?_).trans ?_
    · intro x x' hx y
      obtain ⟨h0, h3⟩ := Prod.mk.inj hx
      obtain ⟨h1, h2⟩ := Prod.mk.inj h0
      simp only [piece, Matrix.of_apply, last_value S R t j σ e i x x' y h2 h3,
        last_congr S t j σ i x x' y (fun h hh => congrFun h1 ⟨h, hh⟩) h2]
    · rw [Fintype.card_prod, Fintype.card_prod, hc, card_label, card_label]
      exact le_rfl

/-- The bound for one bit and one position `t`. -/
def cost (S : Choices k w) (t : Fin k) : ℕ := ∑ i ∈ univ.filter (· ≤ t),
  (∏ h ∈ univ.filter (· < i), S.q h) * S.q i ^ 2 * if i = t then 1 else S.q t ^ 2

theorem bit_rank (S : Choices k w) (R : Rule) (t : Fin k) (j : Fin w) (σ : Bool) (e : ℤ) :
    (Matrix.of fun x y : S.Word => (side σ (bits R x y t j e) : K)).rank ≤ cost S t := by
  rw [sum_piece]
  exact (rank_sum_le' _ _).trans (sum_le_sum fun i _ => piece_rank S R t j σ e i)

theorem sum_cost (S : Choices k w) : ∑ t, cost S t =
    ∑ i : Fin k, (∏ h ∈ univ.filter (· < i), S.q h) * S.q i ^ 2 *
      (1 + ∑ t ∈ univ.filter (i < ·), S.q t ^ 2) := by
  simp only [cost, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (1 : ℕ) = ∑ t : Fin k, if i = t then 1 else 0 := by simp
  nth_rw 2 [h1]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rcases lt_trichotomy i t with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

/-- Lemma 3.1. The rank of the same matrix over `K`, for any coefficients. -/
theorem pieces (S : Choices k w) (R : Rule) (ε : Fin w → ℤ) (lam : Fin w → K) :
    (A S R ε lam).rank ≤ 2 * w * ∑ i : Fin k, (∏ h ∈ univ.filter (· < i), S.q h) * S.q i ^ 2 *
      (1 + ∑ t ∈ univ.filter (i < ·), S.q t ^ 2) := by
  have hA : A S R ε lam = ∑ t, ∑ j, lam j •
      ((Matrix.of fun x y : S.Word => (side true (bits R x y t j (ε j)) : K)) +
        (-1 : K) • Matrix.of fun x y : S.Word => (side false (bits R x y t j (ε j)) : K)) := by
    ext x y
    simp only [A, H, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, side,
      ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hA, ← sum_cost, mul_sum]
  refine (rank_sum_le' _ _).trans (sum_le_sum fun t _ => ?_)
  refine (rank_sum_le' _ _).trans ?_
  have h : ∀ j ∈ (univ : Finset (Fin w)), (lam j •
      ((Matrix.of fun x y : S.Word => (side true (bits R x y t j (ε j)) : K)) +
        (-1 : K) • Matrix.of fun x y : S.Word => (side false (bits R x y t j (ε j)) : K))).rank ≤
      2 * cost S t := by
    intro j _
    refine (rank_smul_le' _ _).trans ((rank_add_le' _ _).trans ?_)
    rw [two_mul]
    exact Nat.add_le_add (bit_rank S R t j true _)
      ((rank_smul_le' _ _).trans (bit_rank S R t j false _))
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end FiniteMath.Verification.SymmQuadraticSteps
