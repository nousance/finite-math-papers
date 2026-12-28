module

public import Review.MarginGoodProof.Dyadic
public import Review.MarginGoodProof.Frame
public import Review.MarginGoodProof.OddRing
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! # Relations between the rows

Lemma 4.1 of the paper. The short relations are chosen modulo two, and the
others are written in coordinates that vanish on their pivots. -/

noncomputable section
namespace MarginGood
open Finset Matrix Module
open scoped Classical

variable {m n k : ℕ}

/-- The coefficient at one row, as a functional on the relations modulo two. -/
def reader (a : Fin m → Fin k → ZMod 2) (i : Fin m) : Dual (ZMod 2) (Fin k → ZMod 2) :=
  ∑ b, a i b • LinearMap.proj b

lemma reader_apply (a : Fin m → Fin k → ZMod 2) (i : Fin m) (z : Fin k → ZMod 2) :
    reader a i z = ∑ b, a i b * z b := by
  simp [reader]

/-- The support of a relation outside a set. -/
def supp {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (l : Fin m → Dual (ZMod 2) E) (U : Finset (Fin m))
    (z : E) : Finset (Fin m) := {i | i ∉ U ∧ l i z ≠ 0}

lemma last_step {P : ℕ → Prop} (P0 : P 0) {N : ℕ} (h : ∀ d, P d → d ≤ N) : ∃ d, P d ∧ ¬ P (d + 1) := by
  by_contra hc
  push Not at hc
  have : ∀ d, P d := fun d => by
    induction d with
    | zero => exact P0
    | succ d ih => exact hc d ih
  have := h (N + 1) (this _)
  omega

section Short
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]

/-- Few rows contain all short relations. -/
theorem short_first (l : Fin m → Dual (ZMod 2) E) (W : ℕ) :
    ∃ (S : Submodule (ZMod 2) E) (U : Finset (Fin m)), #U ≤ finrank (ZMod 2) S * W ∧
      (∀ z ∈ S, ∀ i ∉ U, l i z = 0) ∧ ∀ z ∉ S, W < #(supp l U z) := by
  let P : ℕ → Prop := fun d => ∃ (S : Submodule (ZMod 2) E) (U : Finset (Fin m)), finrank (ZMod 2) S = d ∧
    #U ≤ d * W ∧ ∀ z ∈ S, ∀ i ∉ U, l i z = 0
  have P0 : P 0 := ⟨⊥, ∅, by simp, by simp, by
    intro z hz i _; rw [(Submodule.mem_bot _).1 hz, map_zero]⟩
  obtain ⟨d, ⟨S, U, dS, cU, van⟩, stop⟩ := last_step P0 (N := finrank (ZMod 2) E) (by
    rintro d ⟨S, U, h, -⟩; rw [← h]; exact Submodule.finrank_le _)
  refine ⟨S, U, by rw [dS]; exact cU, van, fun z hz => ?_⟩
  by_contra hw
  push Not at hw
  have big : finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {z}) = d + 1 := by
    have lt : S < S ⊔ Submodule.span (ZMod 2) {z} := by
      refine lt_of_le_of_ne le_sup_left fun h => hz ?_
      rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
    have h1 := Submodule.finrank_lt_finrank_of_lt lt
    have h2 := Submodule.finrank_add_le_finrank_add_finrank S (Submodule.span (ZMod 2) {z})
    have h3 := finrank_span_singleton (K := ZMod 2) (v := z) fun h => hz (h ▸ S.zero_mem)
    omega
  apply stop
  · refine ⟨_, U ∪ supp l U z, big, ?_, ?_⟩
    · refine (card_union_le _ _).trans ?_
      rw [add_mul, one_mul]; exact add_le_add cU hw
    · intro x hx i hi
      rw [mem_union, not_or] at hi
      obtain ⟨y, hy, w, hw', rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
      have : l i z = 0 := by
        by_contra h; exact hi.2 (mem_filter.2 ⟨mem_univ _, hi.1, h⟩)
      rw [map_add, map_smul, van y hy i hi.1, this]; simp

/-- A maximal list of short relations independent modulo the constants. -/
theorem short_second (l : Fin m → Dual (ZMod 2) E) (one : E) (h1 : one ≠ 0) (W : ℕ) :
    ∃ (d : ℕ) (s : Fin d → E), (∀ a, #(supp l ∅ (s a)) ≤ W) ∧ LinearIndependent (ZMod 2) s ∧
      one ∉ Submodule.span (ZMod 2) (Set.range s) ∧
      ∀ z, z ∉ Submodule.span (ZMod 2) (Set.range s) → z + one ∉ Submodule.span (ZMod 2) (Set.range s) →
        W < #(supp l ∅ z) := by
  let P : ℕ → Prop := fun d => ∃ s : Fin d → E, (∀ a, #(supp l ∅ (s a)) ≤ W) ∧ LinearIndependent (ZMod 2) s ∧
      one ∉ Submodule.span (ZMod 2) (Set.range s)
  have P0 : P 0 := ⟨Fin.elim0, fun a => a.elim0, linearIndependent_empty_type, by simpa using h1⟩
  obtain ⟨d, ⟨s, sW, li, no⟩, stop⟩ := last_step P0 (N := finrank (ZMod 2) E) (by
    rintro d ⟨s, -, h, -⟩; simpa using h.fintype_card_le_finrank)
  refine ⟨d, s, sW, li, no, fun z hz hz1 => ?_⟩
  by_contra hw
  push Not at hw
  have li' : LinearIndependent (ZMod 2) (Fin.cons z s : Fin (d + 1) → E) := li.finCons hz
  apply stop
  · refine ⟨Fin.cons z s, ?_, li', ?_⟩
    · intro a; cases a using Fin.cases <;> simp [hw, sW]
    · rw [Fin.range_cons, Submodule.mem_span_insert]
      rintro ⟨c, x, hx, e⟩
      have c01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases c01 c with rfl | rfl
      · rw [zero_smul, zero_add] at e; exact no (e ▸ hx)
      · rw [one_smul] at e
        apply hz1
        have two : z + z = 0 := by
          rw [← two_smul (ZMod 2) z, show (2 : ZMod 2) = 0 from rfl, zero_smul]
        rw [e, ← add_assoc, two, zero_add]; exact hx

end Short

/-- The matrix form of the coordinates. -/
lemma dyadic_matrix {c : ℕ} (hc : 0 < c) (X : Fin m → Fin (n + 1) → Bool)
    (col : ∀ j, #{i | X i j = true} = c) (hk : k ≤ m) (hr : (tab ℝ X).rank ≤ m - k) :
    ∃ (I : Fin (k + 1) → Fin m) (A : Fin m → Fin (k + 1) → OddQ),
      (∀ a b, A (I a) b = if b = a then 1 else 0) ∧ (∀ i, ∑ b, A i b = 1) ∧
      ∀ b j, ∑ i, tab OddQ X i j * A i b = ∑ i, tab OddQ X i 0 * A i b := by
  obtain ⟨I, V, h1, h2, h3⟩ := dyadic (R := OddQ) odd_int_unit hc X col hk hr
  refine ⟨I, fun i b => V (Pi.single b 1) i, ?_, ?_, fun b j => h3 _ j⟩
  · intro a b
    simp only [h1, Pi.single_apply, eq_comm]
  · intro i
    have e : ∑ b, (Pi.single b 1 : Fin (k + 1) → OddQ) = fun _ => 1 := by
      funext x; simp [Finset.sum_apply, Pi.single_apply]
    have e' := congrArg (fun v => V v i) e
    simp only [map_sum, Finset.sum_apply] at e'
    exact e'.trans (congrFun h2 i)

/-- Changing to other pivots. -/
theorem change_pivots (A : Fin m → Fin k → OddQ) (e : Fin k → Fin m)
    (sep : ∀ z, (∀ a, reader (fun i b => par (A i b)) (e a) z = 0) → z = 0) :
    ∃ A' : Fin m → Fin k → OddQ, (∀ a b, A' (e a) b = if b = a then 1 else 0) ∧
      (∀ b, ∃ q : Fin k → OddQ, ∀ i, A' i b = ∑ c, A i c * q c) ∧
      ∀ y : Fin k → ZMod 2, ∃ z, ∀ i, ∑ c, par (A' i c) * y c = reader (fun i b => par (A i b)) i z := by
  let M : Matrix (Fin m) (Fin k) OddQ := Matrix.of A
  let B : Matrix (Fin k) (Fin k) OddQ := M.submatrix e id
  have dB : IsUnit B.det := by
    apply unit_of_par
    rw [RingHom.map_det]
    intro h0
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply v0
    apply sep
    intro a
    rw [reader_apply]
    exact congrFun hv a
  have BB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ dB
  refine ⟨fun i b => ∑ c, A i c * B⁻¹ c b, ?_, ?_, ?_⟩
  · intro a b
    have : ∑ c, A (e a) c * B⁻¹ c b = (B * B⁻¹) a b := by rw [Matrix.mul_apply]; rfl
    refine this.trans ?_
    rw [BB, Matrix.one_apply]
    simp only [eq_comm]
  · intro b
    exact ⟨fun c => B⁻¹ c b, fun i => rfl⟩
  · intro y
    refine ⟨fun c => ∑ d, par (B⁻¹ c d) * y d, fun i => ?_⟩
    rw [reader_apply]
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro d _
    ring

end MarginGood
