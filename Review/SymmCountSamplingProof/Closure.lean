module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Review.SymmCountSamplingProof.Exchange

@[expose] public section

/-! # Spans and generated subgroups have small rank -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem range_removeNth_image {V : Type} (w : Y → V) {n : ℕ} (t : Fin (n+1) → Y) (i : Fin (n+1)) :
    w '' Set.range (i.removeNth t) = (w ∘ t) '' {j | j ≠ i} := by
  ext v; constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨i.succAbove j, Fin.succAbove_ne i j, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨_, ⟨l, rfl⟩, rfl⟩

theorem span_smallRank {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (w : Y → V) (r : ℕ) (hr : Module.finrank K V ≤ r) :
    SmallRank (fun S : Set Y => {y | w y ∈ Submodule.span K (w '' S)}) r := by
  intro n t
  set I := univ.filter fun i => t i ∉ {y | w y ∈ Submodule.span K (w '' Set.range (i.removeNth t))}
  have li : LinearIndependent K (fun i : I => w (t i)) := by
    rw [linearIndependent_iff_notMem_span]
    intro i hi
    refine (mem_filter.1 i.2).2 ?_
    change w (t i) ∈ Submodule.span K (w '' Set.range (i.1.removeNth t))
    rw [range_removeNth_image]
    refine Submodule.span_mono ?_ hi
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j.1, fun h => hj.2 (Subtype.ext h), rfl⟩
  have := li.fintype_card_le_finrank
  rw [Fintype.card_coe] at this
  exact this.trans hr

/-- The sampling fact for linear tests in dimension at most `r`. -/
theorem linear_sample {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (w : Y → V) (φ : X → V →ₗ[K] K) (r : ℕ) (hr : Module.finrank K V ≤ r)
    (E : Finset (X × Y)) (hE : ∀ p ∈ E, φ p.1 (w p.2) = 0) (a ε : ℝ) (hε : 0 < ε) (ha : ε < a/3)
    (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (hd : a * (Fintype.card X * Fintype.card Y) ≤ E.card) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      ε * (a-ε)^⌈2*r/ε⌉₊ / 2 * Fintype.card X ≤ X'.card ∧ (a-2*ε) * Fintype.card Y ≤ Y'.card ∧
      (∀ x ∈ X', ∀ y ∈ Y', φ x (w y) = 0) ∧
      (a-2*ε) * (X'.card * Y'.card) ≤ ((E.filter fun p => p.1 ∈ X' ∧ p.2 ∈ Y').card : ℝ) := by
  refine marked_sample _ r (span_smallRank w r hr) (fun x => {y | φ x (w y) = 0}) ?_ E hE a ε hε
    (by linarith) hX hY hd _ ?_
  · intro x S hS y hy
    have : Submodule.span K (w '' S) ≤ LinearMap.ker (φ x) := by
      rw [Submodule.span_le]; rintro _ ⟨z, hz, rfl⟩; exact hS hz
    exact this hy
  · have := Nat.le_ceil (2*r/ε)
    rw [div_le_iff₀ hε] at this; nlinarith

variable {p : ℕ} [Fact p.Prime]

/-- `|H / p H| = |H[p]|`. -/
theorem index_multiples (H : Type) [AddCommGroup H] [Finite H] :
    (nsmulAddMonoidHom p : H →+ H).range.index = Nat.card (nsmulAddMonoidHom p : H →+ H).ker := by
  have h1 := AddSubgroup.card_mul_index (nsmulAddMonoidHom p : H →+ H).range
  have h2 := AddSubgroup.card_mul_index (nsmulAddMonoidHom p : H →+ H).ker
  rw [AddSubgroup.index_ker, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)

/-- A generating set of `H` spans any realisation of `H / p H` as a vector space. -/
theorem finrank_le_generators {H W : Type} [AddCommGroup H] [AddCommGroup W] [Module (ZMod p) W]
    (q : H →+ W) (hq : Function.Surjective q) (s : Finset H)
    (hs : AddSubgroup.closure (s : Set H) = ⊤) : Module.finrank (ZMod p) W ≤ s.card := by
  have sp : Submodule.span (ZMod p) ((s.image q : Finset W) : Set W) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨x, rfl⟩ := hq x
    have : x ∈ AddSubgroup.closure (s : Set H) := by rw [hs]; trivial
    have le : AddSubgroup.closure (s : Set H) ≤
        (Submodule.span (ZMod p) ((s.image q : Finset W) : Set W)).toAddSubgroup.comap q := by
      rw [AddSubgroup.closure_le]
      intro z hz
      exact Submodule.subset_span (mem_coe.2 (mem_image_of_mem q hz))
    exact le this
  have h1 : Module.finrank (ZMod p) W =
      Module.finrank (ZMod p) (Submodule.span (ZMod p) ((s.image q : Finset W) : Set W)) := by
    rw [sp, finrank_top]
  rw [h1]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- If `H = H₀ + p H` and `p^k` kills `H`, then `H = H₀`. -/
theorem eq_top_of_sup {H : Type} [AddCommGroup H] (k : ℕ) (hk : ∀ x : H, p^k • x = 0)
    (H₀ : AddSubgroup H) (h : ∀ x : H, ∃ y ∈ H₀, ∃ z : H, x = y + p • z) (x : H) : x ∈ H₀ := by
  have : ∀ m : ℕ, ∀ x : H, ∃ y ∈ H₀, ∃ z : H, x = y + p^m • z := by
    intro m
    induction m with
    | zero => exact fun x => ⟨0, H₀.zero_mem, x, by simp⟩
    | succ m ih =>
      intro x
      obtain ⟨y, hy, z, rfl⟩ := ih x
      obtain ⟨y', hy', z', rfl⟩ := h z
      exact ⟨y + p^m • y', H₀.add_mem hy (H₀.nsmul_mem hy' _), z', by
        rw [smul_add, smul_smul, ← pow_succ, add_assoc]⟩
  obtain ⟨y, hy, z, rfl⟩ := this k x
  rw [hk, add_zero]; exact hy

/-- Indispensable members of a generating list stay independent modulo `p`. -/
theorem indispensable_le {H W : Type} [AddCommGroup H] [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W] (q : H →+ W) (hker : ∀ x, q x = 0 → ∃ z, x = p • z)
    (k : ℕ) (hk : ∀ x : H, p^k • x = 0) {n : ℕ} (u : Fin (n+1) → H)
    (hu : AddSubgroup.closure (Set.range u) = ⊤) :
    (univ.filter fun i => u i ∉ AddSubgroup.closure (u '' {j | j ≠ i})).card ≤
      Module.finrank (ZMod p) W := by
  set I := univ.filter fun i => u i ∉ AddSubgroup.closure (u '' {j | j ≠ i})
  have li : LinearIndependent (ZMod p) (fun i : I => q (u i)) := by
    rw [linearIndependent_iff_notMem_span]
    intro i hi
    refine (mem_filter.1 i.2).2 ?_
    set H₀ := AddSubgroup.closure (u '' {j | j ≠ i.1})
    have sub : ∀ w ∈ Submodule.span (ZMod p) ((fun i : I => q (u i)) '' (Set.univ \ {i})),
        ∃ y ∈ H₀, q y = w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, hj, rfl⟩ := hw
        exact ⟨u j, AddSubgroup.subset_closure ⟨j.1, fun h => hj.2 (Subtype.ext h), rfl⟩, rfl⟩
      | zero => exact ⟨0, H₀.zero_mem, map_zero q⟩
      | add a b _ _ ha hb =>
        obtain ⟨y, hy, rfl⟩ := ha
        obtain ⟨z, hz, rfl⟩ := hb
        exact ⟨y + z, H₀.add_mem hy hz, map_add q y z⟩
      | smul c a _ ha =>
        obtain ⟨y, hy, rfl⟩ := ha
        refine ⟨c.val • y, H₀.nsmul_mem hy _, ?_⟩
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    obtain ⟨y, hy, hyq⟩ := sub _ hi
    obtain ⟨z, hz⟩ := hker (u i - y) (by rw [map_sub, hyq, sub_self])
    refine eq_top_of_sup (p := p) k hk H₀ (fun x => ?_) (u i)
    have hx : x ∈ AddSubgroup.closure (Set.range u) := by rw [hu]; trivial
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      by_cases hj : j = i.1
      · subst hj; exact ⟨y, hy, z, by rw [← hz]; abel⟩
      · exact ⟨u j, AddSubgroup.subset_closure ⟨j, hj, rfl⟩, 0, by simp⟩
    | zero => exact ⟨0, H₀.zero_mem, 0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨y1, h1, z1, rfl⟩ := ha
      obtain ⟨y2, h2, z2, rfl⟩ := hb
      exact ⟨y1 + y2, H₀.add_mem h1 h2, z1 + z2, by rw [smul_add]; abel⟩
    | neg a _ ha =>
      obtain ⟨y1, h1, z1, rfl⟩ := ha
      exact ⟨-y1, H₀.neg_mem h1, -z1, by rw [smul_neg]; abel⟩
  have := li.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

theorem quotient_zero (H : Type) [AddCommGroup H] :
    ∀ x : H ⧸ (nsmulAddMonoidHom p : H →+ H).range, p • x = 0 := by
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩

/-- A realisation of `H / p H` as a vector space, of the size of the `p`-torsion. -/
theorem exists_model (H : Type) [AddCommGroup H] [Finite H] :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod p) W) (_ : Finite W) (q : H →+ W),
      Function.Surjective q ∧ (∀ x, q x = 0 → ∃ z, x = p • z) ∧
      Nat.card W = Nat.card (nsmulAddMonoidHom p : H →+ H).ker :=
  ⟨H ⧸ (nsmulAddMonoidHom p : H →+ H).range, inferInstance,
    AddCommGroup.zmodModule (quotient_zero H), inferInstance, QuotientAddGroup.mk' _,
    QuotientAddGroup.mk'_surjective _, fun x hx => by
      obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff x).1 hx
      exact ⟨z, hz.symm⟩, index_multiples H⟩

theorem card_model (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Finite W] :
    Nat.card W = p ^ Module.finrank (ZMod p) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

/-- The `p`-torsion of a group with `r` generators has at most `p^r` elements. -/
theorem torsion_le (V : Type) [AddCommGroup V] [Finite V] (s : Finset V)
    (hs : AddSubgroup.closure (s : Set V) = ⊤) :
    Nat.card (nsmulAddMonoidHom p : V →+ V).ker ≤ p^s.card := by
  obtain ⟨W, _, _, _, q, h1, -, h3⟩ := exists_model (p := p) V
  rw [← h3, card_model (p := p) W]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (finrank_le_generators q h1 s hs)

theorem group_smallRank {V : Type} [AddCommGroup V] [Finite V] (k : ℕ) (hk : ∀ x : V, p^k • x = 0)
    (s : Finset V) (hs : AddSubgroup.closure (s : Set V) = ⊤) (r : ℕ) (hr : s.card ≤ r) (w : Y → V) :
    SmallRank (fun S : Set Y => {y | w y ∈ AddSubgroup.closure (w '' S)}) r := by
  intro n t
  let H := AddSubgroup.closure (Set.range (w ∘ t))
  let u : Fin (n+1) → H := fun i => ⟨w (t i), AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have hu : AddSubgroup.closure (Set.range u) = ⊤ := by
    have := AddSubgroup.closure_closure_coe_preimage (k := Set.range (w ∘ t))
    refine (congrArg AddSubgroup.closure ?_).trans this
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  obtain ⟨W, _, _, _, q, -, q2, q3⟩ := exists_model (p := p) H
  have h := indispensable_le (p := p) q q2 k (fun x => Subtype.ext (hk x.1)) u hu
  have dim : Module.finrank (ZMod p) W ≤ r := by
    have e1 : Nat.card W ≤ p^s.card := by
      refine le_trans (le_of_eq q3) (le_trans ?_ (torsion_le (p := p) V s hs))
      refine Nat.card_le_card_of_injective
        (fun x : (nsmulAddMonoidHom p : H →+ H).ker =>
          (⟨x.1.1, congrArg Subtype.val x.2⟩ : (nsmulAddMonoidHom p : V →+ V).ker)) ?_
      intro a b hab
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
    rw [card_model (p := p) W] at e1
    exact ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 e1).trans hr
  refine le_trans (card_le_card fun i hi => ?_) (h.trans dim)
  refine mem_filter.2 ⟨mem_univ _, fun hcon => (mem_filter.1 hi).2 ?_⟩
  change w (t i) ∈ AddSubgroup.closure (w '' Set.range (i.removeNth t))
  rw [range_removeNth_image]
  have hm := AddSubgroup.mem_map_of_mem H.subtype hcon
  rw [AddMonoidHom.map_closure] at hm
  refine (AddSubgroup.closure_mono ?_) hm
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  exact ⟨j, hj, rfl⟩

/-- The sampling fact for homomorphisms on a finite abelian `p`-group with `r` generators. -/
theorem group_sample {V A : Type} [AddCommGroup V] [Finite V] [AddCommGroup A]
    (k : ℕ) (hk : ∀ x : V, p^k • x = 0) (s : Finset V) (hs : AddSubgroup.closure (s : Set V) = ⊤)
    (r : ℕ) (hr : s.card ≤ r) (w : Y → V) (φ : X → V →+ A)
    (E : Finset (X × Y)) (hE : ∀ q ∈ E, φ q.1 (w q.2) = 0) (a ε : ℝ) (hε : 0 < ε) (ha : ε < a/3)
    (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (hd : a * (Fintype.card X * Fintype.card Y) ≤ E.card) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      ε * (a-ε)^⌈2*r/ε⌉₊ / 2 * Fintype.card X ≤ X'.card ∧ (a-2*ε) * Fintype.card Y ≤ Y'.card ∧
      (∀ x ∈ X', ∀ y ∈ Y', φ x (w y) = 0) ∧
      (a-2*ε) * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) := by
  refine marked_sample _ r (group_smallRank (p := p) k hk s hs r hr w)
    (fun x => {y | φ x (w y) = 0}) ?_ E hE a ε hε (by linarith) hX hY hd _ ?_
  · intro x S hS y hy
    have : AddSubgroup.closure (w '' S) ≤ (φ x).ker := by
      rw [AddSubgroup.closure_le]; rintro _ ⟨z, hz, rfl⟩; exact hS hz
    exact this hy
  · have := Nat.le_ceil (2*r/ε)
    rw [div_le_iff₀ hε] at this; nlinarith

end FiniteMath.SymmCount
