module

public import Review.CubeSectionRateProof.Anatomy
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
/-! # What determines the retained count -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

variable {s h r n : ℕ}

/-- Cut a function off to `F`. -/
def cutL {X : Type*} (F : Finset X) : (X → ℚ) →ₗ[ℚ] (X → ℚ) where
  toFun f x := if x ∈ F then f x else 0
  map_add' f g := by funext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext x; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma cutL_apply {X : Type*} {F : Finset X} (f : X → ℚ) {x : X} (hx : x ∈ F) :
    cutL F f x = f x := by simp [cutL, hx]

namespace Core

def Wc (D : Core s h r n) : Submodule ℚ (Fn h) := D.Wu.map (cutL D.F)

lemma finrank_Wc (D : Core s h r n) : finrank ℚ D.Wc ≤ r + 1 :=
  (Submodule.finrank_map_le _ _).trans D.finrank_Wu

lemma Wc_eq {D D' : Core s h r n} (hF : D.F = D'.F) (hu : ∀ j, ∀ x ∈ D.F, D.u j x = D'.u j x) :
    D.Wc = D'.Wc := by
  unfold Wc Wu
  rw [Submodule.map_span, Submodule.map_span, Set.image_insert_eq, Set.image_insert_eq,
    ← Set.range_comp, ← Set.range_comp, hF]
  congr 3
  funext j
  funext x
  simp only [Function.comp, cutL, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hx
  · exact hu j x (hF ▸ hx)
  · rfl

/-- The points at which affine functions of the shifts are read. -/
def rd (D : Core s h r n) : Fin (r+1) → Finset (Fin h) := pts D.Wc D.F (r+1)

lemma agree {D D' : Core s h r n} (hne : D.F.Nonempty) (hF : D.F = D'.F) (hW : D.Wc = D'.Wc)
    {f f' : Fn h} (hf : f ∈ D.Wu) (hf' : f' ∈ D'.Wu) (h1 : ∀ x ∈ D.F, Tri (f x))
    (h2 : ∀ x ∈ D'.F, Tri (f' x)) (h3 : ∀ k, tri (f (D.rd k)) = tri (f' (D'.rd k))) :
    ∀ x ∈ D.F, f x = f' x := by
  have hrd : D.rd = D'.rd := by unfold rd; rw [hF, hW]
  have h4 : ∀ x ∈ D.F, cutL D.F f x = cutL D.F f' x := by
    refine pts_det hne D.finrank_Wc (Submodule.mem_map_of_mem hf)
      (by rw [hW, hF]; exact Submodule.mem_map_of_mem hf') fun k => ?_
    have hk : D.rd k ∈ D.F := pts_mem hne D.finrank_Wc k
    change cutL D.F f (D.rd k) = cutL D.F f' (D.rd k)
    rw [cutL_apply _ hk, cutL_apply _ hk]
    refine tri_inj (h1 _ hk) (h2 _ (hF ▸ hk)) ?_
    rw [h3 k, hrd]
  intro x hx
  have := h4 x hx
  rwa [cutL_apply _ hx, cutL_apply _ hx] at this

/-- The state of an exterior bit: free, forced to zero, forced to one. -/
def st (D : Core s h r n) (e : Fin n) (x : Finset (Fin h)) : Fin 3 :=
  if ∃ f ∈ D.Sh e, f x = 1 then 1 else if ∃ f ∈ D.Sh e, f x = -1 then 2 else 0

lemma st_iff (D : Core s h r n) (x : Finset (Fin h)) (hx : x ∈ D.F) (e : Fin n) :
    (D.st e x = 1 ↔ ∃ f ∈ D.Sh e, f x = 1) ∧ (D.st e x = 2 ↔ ∃ f ∈ D.Sh e, f x = -1) := by
  unfold st
  by_cases h1 : ∃ f ∈ D.Sh e, f x = 1
  · rw [ite_eq_left h1]
    refine ⟨iff_of_true rfl h1, iff_of_false (by decide) ?_⟩
    rintro ⟨g, hg, hgx⟩
    obtain ⟨f, hf, hfx⟩ := h1
    exact D.hSh2 e f hf g hg x hx hfx hgx
  · rw [ite_eq_right h1]
    by_cases h2 : ∃ f ∈ D.Sh e, f x = -1
    · rw [ite_eq_left h2]
      exact ⟨iff_of_false (by decide) h1, iff_of_true rfl h2⟩
    · rw [ite_eq_right h2]
      exact ⟨iff_of_false (by decide) h1, iff_of_false (by decide) h2⟩

lemma mem_fibre (D : Core s h r n) {x : Finset (Fin h)} (hx : x ∈ D.F) (y : Finset (Fin n)) :
    y ∈ D.fibre x ↔ (∀ e, (D.st e x = 1 → e ∉ y) ∧ (D.st e x = 2 → e ∈ y)) ∧
      D.c₀ + ∑ i ∈ x, D.c i + ∑ e ∈ y, D.w e = 0 := by
  simp only [fibre, mem_filter, mem_univ, true_and]
  refine and_congr_left fun _ => forall_congr' fun e => ?_
  rw [(D.st_iff x hx e).1, (D.st_iff x hx e).2]
  constructor
  · intro H
    exact ⟨fun ⟨f, hf, hfx⟩ => (H f hf).1 hfx, fun ⟨f, hf, hfx⟩ => (H f hf).2 hfx⟩
  · intro H f hf
    exact ⟨fun hfx => H.1 ⟨f, hf, hfx⟩, fun hfx => H.2 ⟨f, hf, hfx⟩⟩

/-- Spanning shifts of one bit give its state. -/
lemma st_gens (D : Core s h r n) (e : Fin n) :
    ∃ b : Fin (r+1) → Fn h, (∀ i, b i ∈ D.Wu ∧ ∀ x ∈ D.F, Tri (b i x)) ∧
      ∀ x ∈ D.F, (D.st e x = 1 ↔ ∃ i, b i x = 1) ∧ (D.st e x = 2 ↔ ∃ i, b i x = -1) := by
  have hsub : D.Sh e ⊆ D.Wu := fun f hf => D.hSh e f hf
  obtain ⟨b, hb, hsp⟩ := gens (D.Sh e) (N := r+1)
    ((Submodule.finrank_mono (Submodule.span_le.mpr hsub)).trans D.finrank_Wu)
  refine ⟨b, fun i => ?_, fun x hx => ?_⟩
  · rcases hb i with h0 | h0
    · rw [h0]; exact ⟨zero_mem _, fun x _ => Or.inl rfl⟩
    · exact ⟨hsub h0, fun x hx => D.hSh1 e _ h0 x hx⟩
  · have hmem : ∀ i, b i x ≠ 0 → b i ∈ D.Sh e := by
      intro i hi
      rcases hb i with h0 | h0
      · rw [h0] at hi; exact absurd rfl hi
      · exact h0
    have hnz : ∀ f ∈ D.Sh e, f x ≠ 0 → ∃ i, b i x ≠ 0 := by
      intro f hf hfx
      by_contra hno
      push Not at hno
      apply hfx
      have h1 : Submodule.span ℚ (Set.range b) ≤ LinearMap.ker (LinearMap.proj x : (Fn h) →ₗ[ℚ] ℚ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hno i
      exact h1 (hsp hf)
    rw [(D.st_iff x hx e).1, (D.st_iff x hx e).2]
    constructor
    · constructor
      · rintro ⟨f, hf, hfx⟩
        obtain ⟨i, hi⟩ := hnz f hf (by rw [hfx]; norm_num)
        rcases D.hSh1 e _ (hmem i hi) x hx with h1 | h1 | h1
        · exact absurd h1 hi
        · exact ⟨i, h1⟩
        · exact absurd h1 (D.hSh2 e f hf _ (hmem i hi) x hx hfx)
      · rintro ⟨i, hi⟩
        exact ⟨b i, hmem i (by rw [hi]; norm_num), hi⟩
    · constructor
      · rintro ⟨f, hf, hfx⟩
        obtain ⟨i, hi⟩ := hnz f hf (by rw [hfx]; norm_num)
        rcases D.hSh1 e _ (hmem i hi) x hx with h1 | h1 | h1
        · exact absurd h1 hi
        · exact absurd hfx (D.hSh2 e _ (hmem i hi) f hf x hx h1)
        · exact ⟨i, h1⟩
      · rintro ⟨i, hi⟩
        exact ⟨b i, hmem i (by rw [hi]; norm_num), hi⟩

end Core

/-- Two states of three are determined by the first two tests. -/
lemma fin3_ext {a b : Fin 3} (h1 : a = 1 ↔ b = 1) (h2 : a = 2 ↔ b = 2) : a = b := by
  revert a b; decide

/-- Equal joint counts give a permutation. -/
lemma exists_perm {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β)
    (h : ∀ b, #(univ.filter fun a => f a = b) = #(univ.filter fun a => g a = b)) :
    ∃ π : Equiv.Perm α, ∀ a, g (π a) = f a := by
  have e : ∀ b, Nonempty ({a // f a = b} ≃ {a // g a = b}) := by
    intro b
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, h b]
  exact ⟨Equiv.ofFiberEquiv fun b => (e b).some, fun a => Equiv.ofFiberEquiv_map _ a⟩

end CubeRate
