module

public import Review.CubeSectionRateProof.Core

@[expose] public section
/-! # Spanning points and spanning functions -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical Pointwise

/-- A set of dimension at most `N` is spanned by `N` of its members, or zeros. -/
lemma gens {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (S : Set V) {N : ℕ}
    (hN : finrank ℚ (Submodule.span ℚ S) ≤ N) :
    ∃ g : Fin N → V, (∀ i, g i ∈ insert 0 S) ∧ S ⊆ Submodule.span ℚ (Set.range g) := by
  obtain ⟨B, hB, hsp, hli⟩ := exists_linearIndependent ℚ S
  have : Finite B := hli.finite
  let _ := Fintype.ofFinite B
  have hc : Fintype.card B ≤ N := by
    have := finrank_span_eq_card hli
    rw [Subtype.range_coe, hsp] at this
    rw [← Nat.card_eq_fintype_card] at this ⊢
    exact this.symm.le.trans hN
  obtain ⟨f⟩ : Nonempty (B ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  refine ⟨fun i => if h : ∃ b, f b = i then ((Classical.choose h : B) : V) else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact Set.mem_insert_of_mem _ (hB (Classical.choose h).2)
    · exact Set.mem_insert _ _
  · intro x hx
    have h1 : x ∈ Submodule.span ℚ B := by rw [hsp]; exact Submodule.subset_span hx
    refine Submodule.span_mono ?_ h1
    intro b hb
    refine ⟨f ⟨b, hb⟩, ?_⟩
    have h : ∃ b', f b' = f ⟨b, hb⟩ := ⟨_, rfl⟩
    dsimp only
    rw [dite_eq_left h, f.injective (Classical.choose_spec h)]

/-- List a small finite set, padding with zeros. -/
lemma list_set {V : Type*} [Zero V] {E : Set V} (hE : E.Finite) {N : ℕ} (hN : E.ncard ≤ N) :
    ∃ g : Fin N → V, (∀ i, g i ∈ insert 0 E) ∧ E ⊆ Set.range g := by
  have := hE.to_subtype
  let _ := Fintype.ofFinite E
  obtain ⟨f⟩ : Nonempty (E ↪ Fin N) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hN
  refine ⟨fun i => if h : ∃ b, f b = i then ((Classical.choose h : E) : V) else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact Set.mem_insert_of_mem _ (Classical.choose h).2
    · exact Set.mem_insert _ _
  · intro b hb
    refine ⟨f ⟨b, hb⟩, ?_⟩
    have h : ∃ b', f b' = f ⟨b, hb⟩ := ⟨_, rfl⟩
    dsimp only
    rw [dite_eq_left h, f.injective (Classical.choose_spec h)]

variable {X : Type*} [Fintype X]

/-- Points of `S` at which the functions of `W` are determined. -/
lemma exists_points (W : Submodule ℚ (X → ℚ)) (S : Finset X) (hS : S.Nonempty) {N : ℕ}
    (hN : finrank ℚ W ≤ N) :
    ∃ p : Fin N → X, (∀ i, p i ∈ S) ∧ ∀ f ∈ W, (∀ i, f (p i) = 0) → ∀ x ∈ S, f x = 0 := by
  let ev : S → (W →ₗ[ℚ] ℚ) := fun x => (LinearMap.proj (x : X)).comp W.subtype
  obtain ⟨κ, g, hg, hsp, hli⟩ := exists_linearIndependent' ℚ ev
  have : Finite κ := Finite.of_injective g hg
  let _ := Fintype.ofFinite κ
  have hc : Fintype.card κ ≤ N := by
    have h1 := finrank_span_eq_card hli
    have h2 := Submodule.finrank_le (Submodule.span ℚ (Set.range (ev ∘ g)))
    have h3 : finrank ℚ (W →ₗ[ℚ] ℚ) = finrank ℚ W := Subspace.dual_finrank_eq
    omega
  obtain ⟨f⟩ : Nonempty (κ ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  obtain ⟨s0, hs0⟩ := hS
  refine ⟨fun i => if h : ∃ b, f b = i then ((g (Classical.choose h) : S) : X) else s0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact (g _).2
    · exact hs0
  · intro φ hφ h0 x hx
    have h1 : ev ⟨x, hx⟩ ∈ Submodule.span ℚ (Set.range (ev ∘ g)) := by
      rw [hsp]; exact Submodule.subset_span ⟨_, rfl⟩
    have h2 : Submodule.span ℚ (Set.range (ev ∘ g)) ≤
        LinearMap.ker (Dual.eval ℚ W ⟨φ, hφ⟩) := by
      rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      have h : ∃ b', f b' = f b := ⟨_, rfl⟩
      have h3 := h0 (f b)
      dsimp only at h3
      rw [dite_eq_left h, f.injective (Classical.choose_spec h)] at h3
      exact h3
    exact h2 h1

/-- A fixed choice of such points. -/
def pts [Nonempty X] (W : Submodule ℚ (X → ℚ)) (S : Finset X) (N : ℕ) : Fin N → X :=
  if h : S.Nonempty ∧ finrank ℚ W ≤ N then Classical.choose (exists_points W S h.1 h.2)
  else fun _ => Classical.arbitrary X

lemma pts_mem [Nonempty X] {W : Submodule ℚ (X → ℚ)} {S : Finset X} {N : ℕ} (hS : S.Nonempty)
    (hN : finrank ℚ W ≤ N) (i : Fin N) : pts W S N i ∈ S := by
  unfold pts
  rw [dite_eq_left ⟨hS, hN⟩]
  exact (Classical.choose_spec (exists_points W S hS hN)).1 i

lemma pts_det [Nonempty X] {W : Submodule ℚ (X → ℚ)} {S : Finset X} {N : ℕ} (hS : S.Nonempty)
    (hN : finrank ℚ W ≤ N) {f g : X → ℚ} (hf : f ∈ W) (hg : g ∈ W)
    (h : ∀ i, f (pts W S N i) = g (pts W S N i)) : ∀ x ∈ S, f x = g x := by
  intro x hx
  unfold pts at h
  rw [dite_eq_left ⟨hS, hN⟩] at h
  have := (Classical.choose_spec (exists_points W S hS hN)).2 (f - g) (sub_mem hf hg)
    (fun i => by rw [Pi.sub_apply, h i, sub_self]) x hx
  simpa [sub_eq_zero] using this

/-- Three values. -/
def tri (z : ℚ) : Fin 3 := if z = 0 then 0 else if z = 1 then 1 else 2

/-- `z` is `0`, `1` or `-1`. -/
def Tri (z : ℚ) : Prop := z = 0 ∨ z = 1 ∨ z = -1

lemma tri_inj {y z : ℚ} (hy : Tri y) (hz : Tri z) (h : tri y = tri z) : y = z := by
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert h; unfold tri; norm_num)

lemma finrank_W1 (h : ℕ) : finrank ℚ (W1 h) ≤ h + 1 := by
  refine (finrank_range_le_card _).trans ?_
  simp

lemma finrank_W3 (h : ℕ) :
    finrank ℚ (W1 h * W1 h * W1 h : Submodule ℚ (Fn h)) ≤ (h+1)^3 := by
  unfold W1
  rw [Submodule.span_mul_span, Submodule.span_mul_span]
  set b : Option (Fin h) → Fn h := fun o x => match o with
    | none => (1:ℚ)
    | some i => if i ∈ x then 1 else 0
  have h1 : Set.range b * Set.range b * Set.range b ⊆
      Set.range fun p : (Option (Fin h) × Option (Fin h)) × Option (Fin h) => b p.1.1 * b p.1.2 * b p.2 := by
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact ⟨((i, j), k), rfl⟩
  refine (Submodule.finrank_mono (Submodule.span_mono h1)).trans ((finrank_range_le_card _).trans ?_)
  simp [pow_succ]

end CubeRate
