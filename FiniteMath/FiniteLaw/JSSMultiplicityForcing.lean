module

public import FiniteMath.FiniteLaw.JSSMultiplicityEvents
public import FiniteMath.FiniteLaw.JSSExtremizerSubspace
public import FiniteMath.FiniteLaw.JSSMultiplierLift

@[expose] public section

/-!
# Terminal exceptional subspaces force full-matrix dominant events

The first bridge works in the residue field. The second uses reflection of
zero and multiplicative incidences to force the actual original-field event.
No sparse-to-dense probability estimate is assumed or proved in this file.
-/

namespace JSS.Multiplicity

open Finset Matrix
open scoped Classical
noncomputable section

variable {F : Type*} [Field F] {n k : ℕ}

theorem zeroRows_of_subtype (X : Matrix (Fin n) (Fin n) F) (R : Finset (Fin n))
    (p : R → Prop) (hc : Fintype.card {i : R // p i} = k)
    (hz : ∀ i : {i : R // p i}, ∀ j, X i.val.val j = 0) : zeroRows k X := by
  let e : {i : R // p i} ↪ Fin n :=
    ⟨fun i => i.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
  refine ⟨univ.map e, by simp [hc], ?_⟩
  intro i hi
  obtain ⟨x, _, rfl⟩ := mem_map.mp hi
  exact hz x

theorem proportionalRows_of_subtype (G : Set F) (X : Matrix (Fin n) (Fin n) F)
    (R : Finset (Fin n)) (p : R → Prop) (hc : Fintype.card {i : R // p i} = k)
    (s : {i : R // ¬p i}) (c : {i : R // p i} → F)
    (h1 : (1 : F) ∈ G) (hc0 : ∀ i, c i ≠ 0) (hcG : ∀ i, c i ∈ G)
    (hrel : ∀ i : {i : R // p i}, ∀ j, X i.val.val j = c i * X s.val.val j) :
    proportionalRows G k X := by
  let e : {i : R // p i} ↪ Fin n :=
    ⟨fun i => i.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
  let T := univ.map e
  have hnr : ¬∃ i, e i = s.val.val := by
    rintro ⟨i, hi⟩
    have he : i.val = s.val := Subtype.ext hi
    exact s.property (he ▸ i.property)
  have hnot : s.val.val ∉ T := by
    intro hs
    obtain ⟨i, _, hi⟩ := mem_map.mp hs
    exact hnr ⟨i, hi⟩
  let g : Fin n → F := Function.extend e c (fun _ => 1)
  have hgr : g s.val.val = 1 := Function.extend_apply' c (fun _ => 1) _ hnr
  have hge (i : {i : R // p i}) : g (e i) = c i := e.injective.extend_apply c _ i
  refine ⟨insert s.val.val T, by simp [hnot, T, hc], s.val.val, by simp, g, hgr, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [hgr]
      exact ⟨one_ne_zero, h1⟩
    · obtain ⟨x, _, rfl⟩ := mem_map.mp hi
      rw [hge]
      exact ⟨hc0 x, hcG x⟩
  · intro i hi j
    rcases mem_insert.mp hi with rfl | hi
    · rw [hgr, one_mul]
    · obtain ⟨x, _, rfl⟩ := mem_map.mp hi
      rw [hge]
      exact hrel x j

variable {q : ℕ} [Fact q.Prime]

/-- The finite-field preserving nonzero scalar set. -/
def lawScalars (μ : ZMod q → ℝ) : Set (ZMod q) :=
  {c | ∃ u : (ZMod q)ˣ, (u : ZMod q) = c ∧
    JSS.Extremizer.Preserves μ (JSS.Extremizer.affine u 0)}

theorem one_mem_lawScalars (μ : ZMod q → ℝ) : (1 : ZMod q) ∈ lawScalars μ := by
  refine ⟨1, rfl, ?_⟩
  intro x
  simp [JSS.Extremizer.affine_apply]

theorem exceptional_subspace_forces_residue {ι : Type} (b : ι → ZMod q)
    (μ : ZMod q → ℝ) (R : Finset (Fin n))
    (S : Submodule (ZMod q) (R → ZMod q)) (X : Matrix (Fin n) (Fin n) ι)
    (hgood : JSS.Extremizer.HasZeroBlock S k ∨ JSS.Extremizer.HasCopyBlock μ S k)
    (hcols : ∀ j, (fun i : R => b (X i.val j)) ∈ S) :
    dominant (lawScalars μ) k (X.map b) := by
  rcases hgood with ⟨p, hc, hz⟩ | ⟨p, hc, s, hcopy⟩
  · apply dominant_of_zeroRows
    exact zeroRows_of_subtype (X.map b) R p hc (fun i j => hz _ (hcols j) i)
  · choose u hu hrel using hcopy
    apply dominant_of_proportionalRows
    apply proportionalRows_of_subtype (lawScalars μ) (X.map b) R p hc s
      (fun i => (u i : ZMod q)) (one_mem_lawScalars μ)
      (fun i => (u i).ne_zero) (fun i => ⟨u i, rfl, hu i⟩)
    exact fun i j => hrel i _ (hcols j)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem one_isLawMultiplier (w : ι → ℝ) (a : ι → F) :
    JSS.Multipliers.IsLawMultiplier w a 1 := by
  refine ⟨one_ne_zero, Equiv.refl _, fun _ => rfl, ?_⟩
  intro i
  simp

/-- The exact terminal forcing input for the original alphabet, including
the lift from residue symmetries. -/
theorem exceptional_subspace_forces_original
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (a : ι → F) (ha : Function.Injective a)
    (b : ι → ZMod q) (hb : Function.Injective b)
    (hz : ∀ i, b i = 0 ↔ a i = 0)
    (hprod : ∀ i j l m, b i * b j = b l * b m → a i * a j = a l * a m)
    (hnz : ∃ i, a i ≠ 0)
    (R : Finset (Fin n)) (S : Submodule (ZMod q) (R → ZMod q))
    (X : Matrix (Fin n) (Fin n) ι)
    (hgood : JSS.Extremizer.HasZeroBlock S k ∨
      JSS.Extremizer.HasCopyBlock (JSS.symbolMass w b) S k)
    (hcols : ∀ j, (fun i : R => b (X i.val j)) ∈ S) :
    dominant {t | JSS.Multipliers.IsLawMultiplier w a t} k (X.map a) := by
  rcases hgood with ⟨p, hc, hzero⟩ | ⟨p, hc, s, hcopy⟩
  · apply dominant_of_zeroRows
    apply zeroRows_of_subtype (X.map a) R p hc
    intro i j
    exact (hz _).mp (hzero _ (hcols j) i)
  · choose u hu hrel using hcopy
    have hlift (i : {i : R // p i}) :=
      JSS.Multipliers.lift_multiplier w hw a ha b hb hz hprod hnz (u i) (hu i)
    choose c hcLaw hcPair using hlift
    apply dominant_of_proportionalRows
    apply proportionalRows_of_subtype {t | JSS.Multipliers.IsLawMultiplier w a t}
      (X.map a) R p hc s c (one_isLawMultiplier w a)
      (fun i => (hcLaw i).1) hcLaw
    intro i j
    exact (hcPair i (X s.val.val j) (X i.val.val j)).mp (hrel i _ (hcols j))

end
end JSS.Multiplicity
