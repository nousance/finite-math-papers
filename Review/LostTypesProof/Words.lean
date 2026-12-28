module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

/-!
# Symmetrised products of balanced variables

Variables carry weights in ℤ/k, and an involution negates the weights. A product is balanced
if its weights sum to zero. Sums of a balanced product and its mirror image are polynomials
in those of degree at most k.
-/

noncomputable section
open Finset
open scoped Classical
namespace LostTypes.Words
set_option linter.unusedSectionVars false

variable {V : Type*} {k : ℕ} [NeZero k]

/-- The total weight of a product. -/
def wt (w : V → ZMod k) (M : Multiset V) : ZMod k := (M.map w).sum

@[simp] theorem wt_add (w : V → ZMod k) (M N : Multiset V) : wt w (M + N) = wt w M + wt w N := by
  simp [wt]

@[simp] theorem wt_zero (w : V → ZMod k) : wt w 0 = 0 := rfl

@[simp] theorem wt_cons (w : V → ZMod k) (v : V) (M : Multiset V) :
    wt w (v ::ₘ M) = w v + wt w M := by simp [wt]

/-- No proper part of a balanced product is balanced. -/
def minimal (w : V → ZMod k) (M : Multiset V) : Prop :=
  ∀ A B, A + B = M → A ≠ 0 → B ≠ 0 → wt w A ≠ 0

/-- The weights of the proper parts of x ∷ N that contain x. -/
def parts (w : V → ZMod k) (x : V) (N : Multiset V) : Finset (ZMod k) :=
  univ.filter fun s => ∃ A B, A + B = N ∧ B ≠ 0 ∧ s = w x + wt w A

theorem card_parts {w : V → ZMod k} {x : V} {N : Multiset V} (h : minimal w (x ::ₘ N)) :
    N.card ≤ (parts w x N).card := by
  induction N using Quotient.inductionOn with | h l =>
  have key : ∀ i ∈ range l.length, w x + wt w (l.take i : Multiset V) ∈ parts w x (l : Multiset V) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (l.take i : Multiset V), (l.drop i : Multiset V), ?_, ?_, rfl⟩
    · rw [Multiset.coe_add, List.take_append_drop]
    · have := Finset.mem_range.mp hi
      simp only [ne_eq, Multiset.coe_eq_zero, List.drop_eq_nil_iff]
      omega
  have lt : ∀ i ∈ range l.length, ∀ j ∈ range l.length, i < j →
      w x + wt w (l.take i : Multiset V) ≠ w x + wt w (l.take j : Multiset V) := by
    intro i hi j hj hij e
    have hj := Finset.mem_range.mp hj
    -- the letters between i and j are balanced
    have s : (l.take j : List V) = l.take i ++ (l.drop i).take (j - i) := by
      rw [← List.take_add]
      congr 1
      omega
    rw [s, ← Multiset.coe_add, wt_add] at e
    refine h ((l.drop i).take (j-i) : Multiset V) (x ::ₘ (l.take i ++ l.drop j : List V)) ?_ ?_
      (by simp) (by simpa using e)
    · rw [Multiset.add_cons]
      congr 1
      rw [Multiset.coe_add]
      refine Multiset.coe_eq_coe.mpr ?_
      have : l = l.take i ++ ((l.drop i).take (j-i) ++ l.drop j) := by
        rw [← List.append_assoc, ← s, List.take_append_drop]
      conv_rhs => rw [this]
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    · simp only [ne_eq, Multiset.coe_eq_zero, List.take_eq_nil_iff, List.drop_eq_nil_iff]
      omega
  calc (Multiset.card (l : Multiset V)) = (range l.length).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn _ key (by
      intro i hi j hj e
      by_contra ne
      rcases lt_or_gt_of_ne ne with g | g
      · exact lt i hi j hj g e
      · exact lt j hj i hi g e.symm)

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- A product plus its mirror image. -/
def sym (y : V → R) (m : V → V) (M : Multiset V) : R := (M.map y).prod + ((M.map m).map y).prod

theorem all_sym (w : V → ZMod k) (y : V → R) (m : V → V) (hm : ∀ v, m (m v) = v)
    (hw : ∀ v, w (m v) = -w v) (fixed : ∀ v, w v = 0 → m v = v) (S : Subalgebra ℂ R)
    (small : ∀ M : Multiset V, wt w M = 0 → M.card ≤ k → sym y m M ∈ S) :
    ∀ (n : ℕ) (M : Multiset V), M.card = n → wt w M = 0 → sym y m M ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hM bal
  by_cases hk : M.card ≤ k
  · exact small M bal hk
  push Not at hk
  have mw (A : Multiset V) : wt w (A.map m) = - wt w A := by
    simp only [wt, Multiset.map_map, Function.comp_def, hw]
    exact Multiset.sum_map_neg
  have mm (A : Multiset V) : (A.map m).map m = A := by
    simp [Multiset.map_map, hm]
  let ev (A : Multiset V) : R := (A.map y).prod
  have symdef (A : Multiset V) : sym y m A = ev A + ev (A.map m) := rfl
  have evadd (A B : Multiset V) : ev (A + B) = ev A * ev B := by simp [ev]
  have half {r : R} (h : 2 * r ∈ S) : r ∈ S := by
    have := S.smul_mem h (2⁻¹ : ℂ)
    rwa [← smul_mul_assoc, show ((2⁻¹ : ℂ) • (2 : R)) = 1 by
      rw [show (2:R) = (2:ℂ) • (1:R) by rw [ofNat_smul_eq_nsmul]; simp, smul_smul]; norm_num,
      one_mul] at this
  have pos {A : Multiset V} (h : A ≠ 0) : 0 < A.card := Multiset.card_pos.mpr h
  -- three balanced parts, or two balanced parts with parts of equal weight
  have four (a b c d : Multiset V) (e : a + b + (c + d) = M) (hab : wt w (a + b) = 0)
      (hac : wt w a = wt w c) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
      sym y m M ∈ S := by
    have hcd : wt w (c + d) = 0 := by rw [← e, wt_add, hab, zero_add] at bal; exact bal
    have cards : a.card + b.card + (c.card + d.card) = n := by rw [← hM, ← e]; simp
    have := pos ha; have := pos hb; have := pos hc; have := pos hd
    rw [wt_add] at hab hcd
    have S1 (A B : Multiset V) (hA : wt w A = 0) (hB : wt w B = 0) (cA : A.card < n)
        (cB : B.card < n) : sym y m A * sym y m B ∈ S :=
      S.mul_mem (ih _ cA A rfl hA) (ih _ cB B rfl hB)
    have h1 := S1 (a + b) (c + d) (by simpa using hab) (by simpa using hcd)
      (by simp; omega) (by simp; omega)
    have h2 := S1 (a + c.map m) (b + d.map m) (by simp [mw, hac])
      (by rw [wt_add, mw]; linear_combination hab - hcd - hac) (by simp; omega) (by simp; omega)
    have h3 := S1 (a + d) (b + c) (by rw [wt_add, hac, hcd]) (by rw [wt_add, ← hac, add_comm, hab])
      (by simp; omega) (by simp; omega)
    apply half
    have := S.add_mem (S.sub_mem h1 h2) h3
    convert this using 1
    simp only [symdef, evadd, Multiset.map_add, mm, ← e]
    ring
  have three (a b c : Multiset V) (e : a + b + c = M) (ha : wt w a = 0) (hb : wt w b = 0)
      (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) : sym y m M ∈ S := by
    have hc : wt w c = 0 := by rw [← e, wt_add, wt_add, ha, hb, zero_add, zero_add] at bal; exact bal
    have cards : a.card + b.card + c.card = n := by rw [← hM, ← e]; simp
    have := pos a0; have := pos b0; have := pos c0
    have S1 (A B : Multiset V) (hA : wt w A = 0) (hB : wt w B = 0) (cA : A.card < n)
        (cB : B.card < n) : sym y m A * sym y m B ∈ S :=
      S.mul_mem (ih _ cA A rfl hA) (ih _ cB B rfl hB)
    have h1 := S1 (a + b) c (by simp [ha, hb]) hc (by simp; omega) (by omega)
    have h2 := S1 (a + c.map m) b (by simp [ha, mw, hc]) hb (by simp; omega) (by omega)
    have h3 := S1 a (b + c) ha (by simp [hb, hc]) (by omega) (by simp; omega)
    apply half
    have := S.add_mem (S.sub_mem h1 h2) h3
    convert this using 1
    simp only [symdef, evadd, Multiset.map_add, mm, ← e]
    ring
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  -- proper parts have fewer than k weights
  have bound {x : V} {N : Multiset V} (h : minimal w (x ::ₘ N)) (b : wt w (x ::ₘ N) = 0) :
      0 ∉ parts w x N := by
    intro h0
    obtain ⟨A, B, e, hB, h0⟩ := (Finset.mem_filter.mp h0).2
    exact h (x ::ₘ A) B (by rw [Multiset.cons_add, e]) (by simp) hB (by rw [wt_cons, ← h0])
  have card_nz : (univ.erase (0 : ZMod k)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have small_minimal {N : Multiset V} (h : minimal w N) (b : wt w N = 0) : N.card ≤ k := by
    rcases Multiset.empty_or_exists_mem N with rfl | ⟨x, hx⟩
    · simp
    obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hx
    have h1 := card_parts h
    have h2 : (parts w x N).card ≤ k - 1 := by
      rw [← card_nz]
      refine Finset.card_le_card fun s hs => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact bound h b hs
    rw [Multiset.card_cons]
    omega
  have split {N : Multiset V} (h : ¬ minimal w N) :
      ∃ A B, A + B = N ∧ A ≠ 0 ∧ B ≠ 0 ∧ wt w A = 0 := by
    unfold minimal at h
    push Not at h
    exact h
  obtain ⟨X, Y, e, hX, hY, bX⟩ := split fun h => (small_minimal h bal).not_gt hk
  have bY : wt w Y = 0 := by rw [← e, wt_add, bX, zero_add] at bal; exact bal
  by_cases mX : minimal w X
  swap
  · obtain ⟨A, B, e', hA, hB, bA⟩ := split mX
    have bB : wt w B = 0 := by rw [← e', wt_add, bA, zero_add] at bX; exact bX
    exact three A B Y (by rw [e', e]) bA bB hA hB hY
  by_cases mY : minimal w Y
  swap
  · obtain ⟨A, B, e', hA, hB, bA⟩ := split mY
    exact three X A B (by rw [add_assoc, e', e]) bX bA hX hA hB
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hX
  obtain ⟨X, rfl⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hY
  obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem hz
  by_cases dis : Disjoint (parts w x X) (parts w z Y)
  swap
  · obtain ⟨s, hs, ht⟩ := Finset.not_disjoint_iff.mp dis
    obtain ⟨A, B, e1, hB, sA⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨C, D, e2, hD, sC⟩ := (Finset.mem_filter.mp ht).2
    refine four (x ::ₘ A) B (z ::ₘ C) D ?_ ?_ ?_ (by simp) hB (by simp) hD
    · rw [← e1, ← e2, Multiset.cons_add] at e
      rw [← e]
      simp only [Multiset.cons_add]
    · rw [Multiset.cons_add, e1, bX]
    · rw [wt_cons, wt_cons, ← sA, sC]
  have cX := card_parts mX
  have cY := card_parts mY
  have cards : X.card + 1 + (Y.card + 1) = n := by
    rw [← hM, ← e, Multiset.card_add, Multiset.card_cons, Multiset.card_cons]
  -- the two sets of weights together are all nonzero weights
  have all : parts w x X ∪ parts w z Y = univ.erase 0 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro s hs
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.mp hs with h | h
      · exact bound mX bX h
      · exact bound mY bY h
    · rw [card_nz, Finset.card_union_of_disjoint dis]
      omega
  rw [wt_cons] at bX bY
  -- a variable of weight zero
  have zero {v : V} {N : Multiset V} (h : v ::ₘ N = M) (hv : w v = 0) (hN : N ≠ 0) : sym y m M ∈ S := by
    have hNb : wt w N = 0 := by rw [← h, wt_cons, hv, zero_add] at bal; exact bal
    have := pos hN
    have cN : N.card + 1 = n := by rw [← hM, ← h]; simp
    have hs := S.mul_mem (ih 1 (by omega) {v} (by simp) (by simp [wt, hv])) (ih _ (by omega) N rfl hNb)
    apply half
    convert hs using 1
    rw [symdef, symdef, symdef, ← h]
    simp only [ev, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
      Multiset.prod_singleton, fixed v hv]
    ring
  by_cases hgx : w x = 0
  · exact zero (N := X + (z ::ₘ Y)) (by rw [← e, Multiset.cons_add]) hgx (by simp)
  by_cases hgz : w z = 0
  · exact zero (N := (x ::ₘ X) + Y) (by rw [← e, Multiset.add_cons]) hgz (by simp)
  have X0 : X ≠ 0 := by
    rintro rfl
    exact hgx (by simpa using bX)
  have Y0 : Y ≠ 0 := by
    rintro rfl
    exact hgz (by simpa using bY)
  have sg (v : V) (N : Multiset V) : v ::ₘ N = {v} + N := rfl
  by_cases hs : w x + w z = 0
  · refine four X {x} {z} Y ?_ ?_ ?_ X0 (by simp) (by simp) Y0
    · rw [← e, sg, sg, add_comm X]
    · rw [add_comm, ← sg, wt_cons, bX]
    · rw [show wt w {z} = w z by simp [wt]]
      linear_combination bX - hs
  have hs' : w x + w z ∈ parts w x X ∪ parts w z Y := by
    rw [all]
    exact Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩
  rcases Finset.mem_union.mp hs' with h | h
  · obtain ⟨A, B, e1, hB, sA⟩ := (Finset.mem_filter.mp h).2
    have sA := add_left_cancel sA
    refine four A (x ::ₘ B) {z} Y ?_ ?_ ?_ ?_ (by simp) (by simp) Y0
    · rw [Multiset.add_cons, e1, ← sg, e]
    · rw [Multiset.add_cons, e1, wt_cons, bX]
    · rw [show wt w {z} = w z by simp [wt], sA]
    · rintro rfl
      exact hgz (by simpa using sA)
  · obtain ⟨C, D, e1, hD, sC⟩ := (Finset.mem_filter.mp h).2
    rw [add_comm] at sC
    have sC := add_left_cancel sC
    refine four {x} X C (z ::ₘ D) ?_ ?_ ?_ (by simp) X0 ?_ (by simp)
    · rw [Multiset.add_cons, e1, ← sg, e]
    · rw [← sg, wt_cons, bX]
    · rw [show wt w {x} = w x by simp [wt], sC]
    · rintro rfl
      exact hgx (by simpa using sC)

end LostTypes.Words
