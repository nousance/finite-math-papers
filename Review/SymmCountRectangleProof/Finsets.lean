module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.NumberTheory.Padics.RingHoms
public import Review.SymmCountSamplingProof.Closure

@[expose] public section

/-! # The sampling fact on products of finite sets -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The number of marked entries in a product. -/
def marks (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) : ℕ :=
  (E.filter fun q => q.1 ∈ S ∧ q.2 ∈ T).card

/-- The product has marked density at least `a`. -/
def Dense (E : Finset (X × Y)) (a : ℝ) (S : Finset X) (T : Finset Y) : Prop :=
  a * (S.card * T.card) ≤ marks E S T

theorem Dense.mono {E : Finset (X × Y)} {a b : ℝ} {S : Finset X} {T : Finset Y}
    (h : Dense E a S T) (hb : b ≤ a) : Dense E b S T :=
  le_trans (by gcongr) h

theorem marks_sub (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) (S₁ : Finset S) (T₁ : Finset T) :
    ((univ.filter fun q : S × T => (q.1.1, q.2.1) ∈ E).filter fun q => q.1 ∈ S₁ ∧ q.2 ∈ T₁).card =
      marks E (S₁.map (Function.Embedding.subtype _)) (T₁.map (Function.Embedding.subtype _)) := by
  unfold marks
  refine card_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    refine mem_filter.2 ⟨hq.1, mem_map.2 ⟨_, hq.2.1, rfl⟩, mem_map.2 ⟨_, hq.2.2, rfl⟩⟩
  · intro a _ b _ h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  · rintro ⟨x, y⟩ hq
    obtain ⟨h, hx, hy⟩ := mem_filter.1 hq
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    exact ⟨(x, y), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, hx', hy'⟩, rfl⟩

theorem marks_top (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) :
    (univ.filter fun q : S × T => (q.1.1, q.2.1) ∈ E).card = marks E S T := by
  have := marks_sub E S T univ univ
  simp only [mem_univ, and_self, filter_true] at this
  rw [this]
  congr 1 <;> ext <;> simp

/-- Back from the subtypes to finite sets. -/
theorem transfer (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) (Z : X → Y → Prop) (u v a : ℝ)
    (h : ∃ (S₁ : Finset S) (T₁ : Finset T), u * Fintype.card S ≤ S₁.card ∧
      v * Fintype.card T ≤ T₁.card ∧ (∀ x ∈ S₁, ∀ y ∈ T₁, Z x.1 y.1) ∧
      a * (S₁.card * T₁.card) ≤ (((univ.filter fun q : S × T => (q.1.1, q.2.1) ∈ E).filter
        fun q => q.1 ∈ S₁ ∧ q.2 ∈ T₁).card : ℝ)) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, u * S.card ≤ S'.card ∧ v * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', Z x y) ∧ Dense E a S' T' := by
  obtain ⟨S₁, T₁, h1, h2, h3, h4⟩ := h
  refine ⟨S₁.map (Function.Embedding.subtype _), ?_, T₁.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · rw [Fintype.card_coe] at h1 h2
    rw [marks_sub] at h4
    refine ⟨by rwa [card_map], by rwa [card_map], ?_, by unfold Dense; rwa [card_map, card_map]⟩
    intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    exact h3 x hx' y hy'

theorem row_sample_type {K : Type} [Field K] (B : X → Y → K) (W : Submodule K (Y → K)) (d : ℕ)
    (hd : Module.finrank K W ≤ d) (E : Finset (X × Y)) (hB : ∀ x, B x ∈ W)
    (hE : ∀ q ∈ E, B q.1 q.2 = 0) (a ε : ℝ) (hε : 0 < ε) (ha : ε < a/3)
    (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (h : a * (Fintype.card X * Fintype.card Y) ≤ E.card) :
    ∃ (S' : Finset X) (T' : Finset Y), ε * (a-ε)^⌈2*d/ε⌉₊ / 2 * Fintype.card X ≤ S'.card ∧
      (a-2*ε) * Fintype.card Y ≤ T'.card ∧ (∀ x ∈ S', ∀ y ∈ T', B x y = 0) ∧
      (a-2*ε) * (S'.card * T'.card) ≤ ((E.filter fun p => p.1 ∈ S' ∧ p.2 ∈ T').card : ℝ) := by
  have hd' : Module.finrank K (Module.Dual K W) ≤ d := by rwa [Subspace.dual_finrank_eq]
  let w : Y → Module.Dual K W := fun y => (LinearMap.proj y).comp W.subtype
  let φ : X → Module.Dual K W →ₗ[K] K := fun x => Module.Dual.eval K W ⟨B x, hB x⟩
  have e : ∀ x y, φ x (w y) = B x y := fun x y => rfl
  obtain ⟨S', T', h1, h2, h3, h4⟩ := linear_sample w φ d hd' E
    (fun q hq => (e _ _).trans (hE q hq)) a ε hε ha hX hY h
  exact ⟨S', T', h1, h2, fun x hx y hy => (e x y).symm.trans (h3 x hx y hy), by convert h4⟩

/-- Rows in a space of functions of dimension at most `d`. -/
theorem row_sample {K : Type} [Field K] (B : X → Y → K) (W : Submodule K (Y → K)) (d : ℕ)
    (hd : Module.finrank K W ≤ d) (E : Finset (X × Y)) (S : Finset X) (T : Finset Y)
    (hB : ∀ x ∈ S, ∃ g ∈ W, ∀ y ∈ T, B x y = g y)
    (hE : ∀ q ∈ E, q.1 ∈ S → q.2 ∈ T → B q.1 q.2 = 0) (a ε : ℝ)
    (hε : 0 < ε) (ha : ε < a/3) (hS : S.Nonempty) (hT : T.Nonempty) (h : Dense E a S T) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, ε * (a-ε)^⌈2*d/ε⌉₊ / 2 * S.card ≤ S'.card ∧ (a-2*ε) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', B x y = 0) ∧ Dense E (a-2*ε) S' T' := by
  let R : (Y → K) →ₗ[K] (T → K) := LinearMap.funLeft K K Subtype.val
  have a1 : ∀ x : S, (fun y : T => B x.1 y.1) ∈ W.map R := by
    intro x
    obtain ⟨g, hg, h⟩ := hB x.1 x.2
    exact ⟨g, hg, funext fun y => (h y.1 y.2).symm⟩
  have a2 : ∀ q ∈ (univ.filter fun q : S × T => (q.1.1, q.2.1) ∈ E), B q.1.1 q.2.1 = 0 :=
    fun q hq => hE _ (mem_filter.1 hq).2 q.1.2 q.2.2
  have a3 : a * (Fintype.card S * Fintype.card T) ≤
      (univ.filter fun q : S × T => (q.1.1, q.2.1) ∈ E).card := by
    rw [Fintype.card_coe, Fintype.card_coe, marks_top]; exact h
  obtain ⟨S₁, T₁, h1, h2, h3, h4⟩ := row_sample_type (fun (x : S) (y : T) => B x.1 y.1) (W.map R) d
    ((Submodule.finrank_map_le _ _).trans hd) _ a1 a2 a ε hε ha
    (by rw [Fintype.card_coe]; exact hS.card_pos) (by rw [Fintype.card_coe]; exact hT.card_pos) a3
  exact transfer E S T (fun x y => B x y = 0) _ _ _ ⟨S₁, T₁, h1, h2, h3, by convert h4⟩

theorem residue_sample_type {p : ℕ} [Fact p.Prime] (N n : ℕ) (u : X → Fin n → ZMod (p^N))
    (w : Y → Fin n → ZMod (p^N)) (E : Finset (X × Y))
    (hE : ∀ q ∈ E, ∑ i, u q.1 i * w q.2 i = 0) (a ε : ℝ)
    (hε : 0 < ε) (ha : ε < a/3) (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (h : a * (Fintype.card X * Fintype.card Y) ≤ E.card) :
    ∃ (S' : Finset X) (T' : Finset Y), ε * (a-ε)^⌈2*n/ε⌉₊ / 2 * Fintype.card X ≤ S'.card ∧
      (a-2*ε) * Fintype.card Y ≤ T'.card ∧ (∀ x ∈ S', ∀ y ∈ T', ∑ i, u x i * w y i = 0) ∧
      (a-2*ε) * (S'.card * T'.card) ≤ ((E.filter fun p => p.1 ∈ S' ∧ p.2 ∈ T').card : ℝ) := by
  haveI : NeZero (p^N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let φ : X → (Fin n → ZMod (p^N)) →+ ZMod (p^N) :=
    fun x => ∑ i, (AddMonoidHom.mulLeft (u x i)).comp (Pi.evalAddMonoidHom _ i)
  have e : ∀ x y, φ x (w y) = ∑ i, u x i * w y i := fun x y => by simp [φ]
  have hk : ∀ x : Fin n → ZMod (p^N), p^N • x = 0 := by
    intro x; ext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
  let s : Finset (Fin n → ZMod (p^N)) := univ.image fun i => Pi.single i 1
  have hs : AddSubgroup.closure (s : Set (Fin n → ZMod (p^N))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : x = ∑ i, (x i).val • (Pi.single i 1 : Fin n → ZMod (p^N)) := by
      ext j
      rw [Finset.sum_apply, sum_eq_single j]
      · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · intro i _ hij; rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
      · intro h; exact absurd (mem_univ j) h
    rw [this]
    refine sum_mem fun i _ => AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure ?_) _
    exact mem_coe.2 (mem_image_of_mem _ (mem_univ i))
  obtain ⟨S', T', h1, h2, h3, h4⟩ := group_sample (p := p) N hk s hs n
    (card_image_le.trans (by simp)) w φ E (fun q hq => (e _ _).trans (hE q hq)) a ε hε ha hX hY h
  exact ⟨S', T', h1, h2, fun x hx y hy => (e x y).symm.trans (h3 x hx y hy), by convert h4⟩

/-- Tests of `n` residues modulo `p^N`. -/
theorem residue_sample {p : ℕ} [Fact p.Prime] (N n : ℕ) (u : X → Fin n → ZMod (p^N))
    (w : Y → Fin n → ZMod (p^N)) (E : Finset (X × Y)) (S : Finset X) (T : Finset Y)
    (hE : ∀ q ∈ E, q.1 ∈ S → q.2 ∈ T → ∑ i, u q.1 i * w q.2 i = 0) (a ε : ℝ)
    (hε : 0 < ε) (ha : ε < a/3) (hS : S.Nonempty) (hT : T.Nonempty) (h : Dense E a S T) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, ε * (a-ε)^⌈2*n/ε⌉₊ / 2 * S.card ≤ S'.card ∧ (a-2*ε) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', ∑ i, u x i * w y i = 0) ∧ Dense E (a-2*ε) S' T' := by
  have a2 : ∀ q ∈ (univ.filter fun q : S × T => (q.1.1, q.2.1) ∈ E),
      ∑ i, u q.1.1 i * w q.2.1 i = 0 :=
    fun q hq => hE _ (mem_filter.1 hq).2 q.1.2 q.2.2
  have a3 : a * (Fintype.card S * Fintype.card T) ≤
      (univ.filter fun q : S × T => (q.1.1, q.2.1) ∈ E).card := by
    rw [Fintype.card_coe, Fintype.card_coe, marks_top]; exact h
  obtain ⟨S₁, T₁, h1, h2, h3, h4⟩ := residue_sample_type N n (fun x : S => u x.1)
    (fun y : T => w y.1) _ a2 a ε hε ha
    (by rw [Fintype.card_coe]; exact hS.card_pos) (by rw [Fintype.card_coe]; exact hT.card_pos) a3
  exact transfer E S T (fun x y => ∑ i, u x i * w y i = 0) _ _ _ ⟨S₁, T₁, h1, h2, h3, by convert h4⟩

end FiniteMath.SymmCount
