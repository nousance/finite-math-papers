module

public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Fillings with prescribed counts -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ]

/-- How often each letter occurs in a filling. -/
def occ {P : Type} [Fintype P] (φ : P → κ) (a : κ) : ℕ := (univ.filter fun e => φ e = a).card

theorem occ_sum {P : Type} [Fintype P] (φ : P → κ) : ∑ a, occ φ a = Fintype.card P := by
  unfold occ
  rw [← card_univ, card_eq_sum_card_fiberwise (f := φ) (t := univ) (fun _ _ => mem_univ _)]

theorem exists_fill {P : Type} [Fintype P] (q : κ → ℕ) (h : ∑ a, q a = Fintype.card P) : ∃ φ : P → κ, ∀ a, occ φ a = q a := by
  have e : Fintype.card P = Fintype.card (Σ a, Fin (q a)) := by simp [h]
  let ψ := Fintype.equivOfCardEq e
  refine ⟨fun x => (ψ x).1, fun a => ?_⟩
  unfold occ
  rw [← Fintype.card_subtype]
  have : Fintype.card (Fin (q a)) = q a := Fintype.card_fin _
  rw [← this]
  refine Fintype.card_congr ?_
  refine (ψ.subtypeEquiv (q := fun s => s.1 = a) fun x => Iff.rfl).trans ?_
  exact Equiv.sigmaSubtype a

/-- A filling with counts below given bounds. -/
theorem exists_fill_le {P : Type} [Fintype P] (q : κ → ℕ) (h : Fintype.card P ≤ ∑ a, q a) : ∃ φ : P → κ, ∀ a, occ φ a ≤ q a := by
  have : ∃ q' : κ → ℕ, (∀ a, q' a ≤ q a) ∧ ∑ a, q' a = Fintype.card P := by
    generalize Fintype.card P = c at h
    induction c with
    | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
    | succ c ih =>
      obtain ⟨q', h1, h2⟩ := ih (by omega)
      have : ∃ a, q' a < q a := by
        by_contra hc
        push Not at hc
        have := sum_le_sum fun a (_ : a ∈ (univ : Finset κ)) => hc a
        omega
      obtain ⟨a, ha⟩ := this
      refine ⟨Function.update q' a (q' a + 1), fun b => ?_, ?_⟩
      · by_cases hb : b = a
        · subst hb; simpa using ha
        · simpa [hb] using h1 b
      · rw [sum_update_of_mem (mem_univ a), ← h2, ← Finset.sum_sdiff (subset_univ {a})]
        simp; ring
  obtain ⟨q', h1, h2⟩ := this
  obtain ⟨φ, hφ⟩ := exists_fill q' h2
  exact ⟨φ, fun a => (hφ a).trans_le (h1 a)⟩

/-- Fillings with prescribed counts are counted by the multinomial coefficient. -/
theorem card_fill {P : Type} [Fintype P] (q : κ → ℕ) (h : ∑ a, q a = Fintype.card P) :
    (univ.filter fun φ : P → κ => ∀ a, occ φ a = q a).card = Nat.multinomial univ q := by
  obtain ⟨φ₀, h0⟩ := exists_fill q h
  have hmem : ∀ φ : P → κ, (∀ a, occ φ a = q a) ↔ ∃ g : Equiv.Perm P, φ₀ ∘ g = φ := by
    intro φ
    constructor
    · intro hφ
      have : ∀ a, Nonempty ({x // φ x = a} ≃ {x // φ₀ x = a}) := fun a => by
        refine ⟨Fintype.equivOfCardEq ?_⟩
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact (hφ a).trans (h0 a).symm
      let e : ∀ a, {x // φ x = a} ≃ {x // φ₀ x = a} := fun a => (this a).some
      refine ⟨(Equiv.sigmaFiberEquiv φ).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv φ₀)), ?_⟩
      funext x
      exact (e (φ x) ⟨x, rfl⟩).2
    · rintro ⟨g, rfl⟩ a
      rw [← h0 a]
      unfold occ
      refine card_bij (fun x _ => g x) (fun x hx => by simpa using hx) (fun _ _ _ _ h => g.injective h) fun y hy => ⟨g.symm y, by simpa using hy, by simp⟩
  have fib : ∀ φ ∈ (univ.filter fun φ : P → κ => ∀ a, occ φ a = q a),
      ((univ : Finset (Equiv.Perm P)).filter fun g : Equiv.Perm P => φ₀ ∘ ⇑g = φ).card = ∏ a, (q a).factorial := by
    intro φ hφ
    obtain ⟨g₀, rfl⟩ := (hmem φ).1 (mem_filter.1 hφ).2
    have h1 : ((univ : Finset (Equiv.Perm P)).filter fun g : Equiv.Perm P => φ₀ ∘ ⇑g = φ₀ ∘ ⇑g₀).card =
        Fintype.card {g : Equiv.Perm P // φ₀ ∘ g = φ₀} := by
      rw [Fintype.card_subtype]
      refine card_bij (fun g _ => g * g₀⁻¹) (fun g hg => ?_) (fun _ _ _ _ h => mul_right_cancel h) fun g hg => ⟨g * g₀, ?_, by simp⟩
      · have := (mem_filter.1 hg).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        funext x
        have := congrFun this (g₀⁻¹ x)
        simpa using this
      · have := (mem_filter.1 hg).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        funext x
        exact congrFun this (g₀ x)
    rw [h1, DomMulAct.stabilizer_card]
    refine prod_congr rfl fun a _ => ?_
    rw [Fintype.card_subtype, ← h0 a, occ]
  have tot : (univ : Finset (Equiv.Perm P)).card = ∑ φ ∈ (univ.filter fun φ : P → κ => ∀ a, occ φ a = q a),
      ((univ : Finset (Equiv.Perm P)).filter fun g : Equiv.Perm P => φ₀ ∘ ⇑g = φ).card :=
    card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm P => φ₀ ∘ g) fun g _ => by
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      exact (hmem _).2 ⟨g, rfl⟩
  rw [sum_congr rfl fib, sum_const, card_univ, Fintype.card_perm, smul_eq_mul, ← h] at tot
  have sp := Nat.multinomial_spec (univ : Finset κ) q
  have p0 : 0 < ∏ a, (q a).factorial := prod_pos fun a _ => Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left p0 ?_
  rw [sp, tot, mul_comm]

theorem fill_set {P : Type} [Fintype P] (q : κ → ℕ) (h : ∑ a, q a = Fintype.card P) :
    ∃ F : Finset (P → κ), F.card = Nat.multinomial univ q ∧ ∀ φ, φ ∈ F ↔ ∀ a, occ φ a = q a :=
  ⟨_, card_fill q h, fun φ => by simp⟩

/-- Items of size at most `S` are assigned to letters, leaving at least `D` in every quota. -/
theorem greedy {I : Type} (s : Finset I) (w : I → ℕ) (S D : ℕ) (hS : ∀ i ∈ s, w i ≤ S) (R : κ → ℕ)
    (h0 : ∀ a, D ≤ R a) (h : ∑ i ∈ s, w i + Fintype.card κ * (D + S) ≤ ∑ a, R a) (hk : 0 < Fintype.card κ) :
    ∃ φ : I → κ, ∀ a, ∑ i ∈ s with φ i = a, w i + D ≤ R a := by
  induction s using Finset.induction_on with
  | empty =>
    haveI : Nonempty κ := Fintype.card_pos_iff.1 hk
    exact ⟨fun _ => Classical.arbitrary κ, fun a => by simpa using h0 a⟩
  | insert i s hi ih =>
    rw [sum_insert hi] at h
    obtain ⟨φ, hφ⟩ := ih (fun j hj => hS j (mem_insert_of_mem hj)) (by omega)
    have tot : ∑ a, ∑ j ∈ s with φ j = a, w j = ∑ j ∈ s, w j := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    have : ∃ a, ∑ j ∈ s with φ j = a, w j + D + w i ≤ R a := by
      by_contra hc
      push Not at hc
      haveI : Nonempty κ := Fintype.card_pos_iff.1 hk
      have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := κ)) fun a _ => hc a
      rw [sum_add_distrib, sum_add_distrib, tot, sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul] at h1
      have h2 : Fintype.card κ * w i ≤ Fintype.card κ * S := Nat.mul_le_mul_left _ (hS i (mem_insert_self _ _))
      rw [mul_add] at h
      omega
    obtain ⟨a, ha⟩ := this
    refine ⟨Function.update φ i a, fun b => ?_⟩
    have e : ∑ j ∈ s with Function.update φ i a j = b, w j = ∑ j ∈ s with φ j = b, w j := by
      refine sum_congr (filter_congr fun j hj => ?_) fun _ _ => rfl
      rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
    rw [filter_insert, Function.update_self]
    by_cases hb : a = b
    · subst hb
      rw [ite_eq_left rfl, sum_insert (by simp [hi]), e]; omega
    · rw [ite_eq_right hb, e]; exact hφ b

end FiniteMath.SymmTypes
