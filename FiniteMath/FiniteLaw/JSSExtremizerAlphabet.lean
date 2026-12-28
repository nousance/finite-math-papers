module

public import FiniteMath.FiniteLaw.JSSExtremizerSubspace

@[expose] public section

/-!
# The extremizer gap for an injectively encoded alphabet

The field law is the pushforward `symbolMass w a`; unused residues have
mass zero. All probability and collision-moment identities are exact.
The exceptional copy predicate still refers to symmetries of this residue
law; identifying these with symmetries of an original characteristic-zero
alphabet is a separate specialization statement.
-/

noncomputable section
namespace JSS.Extremizer
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]
variable {w : ι → ℝ} {a : ι → ZMod q}

theorem symbolMass_sum (hs : ∑ i, w i = 1) :
    (∑ z, JSS.symbolMass w a z) = 1 := by
  unfold JSS.symbolMass
  rw [sum_comm]
  simpa using hs

omit [Fact q.Prime] in
theorem symbolMass_nonuniform (ha : Function.Injective a)
    (hw : ∀ i, 0 < w i) (hn : ∃ i j, w i ≠ w j) :
    ∃ x y, 0 < JSS.symbolMass w a x ∧ 0 < JSS.symbolMass w a y ∧
      JSS.symbolMass w a x ≠ JSS.symbolMass w a y := by
  obtain ⟨i, j, hij⟩ := hn
  refine ⟨a i, a j, ?_, ?_, ?_⟩ <;>
    simp only [JSS.symbolMass_letter ha]
  · exact hw i
  · exact hw j
  · exact hij

theorem symbolMass_collision (ha : Function.Injective a) (d : ℕ) :
    collision (JSS.symbolMass w a) d = ∑ i, w i ^ (d + 1) :=
  JSS.symbolMass_power_sum ha w d

theorem symbolMass_zero :
    JSS.symbolMass w a 0 = ∑ i, if a i = 0 then w i else 0 := rfl

theorem symbolMass_subspace_mass {J : Type} [Fintype J] [DecidableEq J]
    (w : ι → ℝ) (a : ι → ZMod q)
    (S : Submodule (ZMod q) (J → ZMod q)) :
    (∑ x : J → ι, if a ∘ x ∈ S then JSS.maskMass w x else 0) =
      ∑ y : J → ZMod q, if y ∈ S then JSS.maskMass (JSS.symbolMass w a) y else 0 := by
  let : DecidableEq (ZMod q) := Classical.decEq _
  have he := mask_pushforward w a (fun y : J → ZMod q => if y ∈ S then (1 : ℝ) else 0)
  calc
    _ = ∑ y : J → ZMod q, if y ∈ S then
        JSS.maskMass (fun b => ∑ i, if a i = b then w i else 0) y else 0 := by
      simpa only [mul_ite, mul_one, mul_zero] using he.symm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      split
      · unfold JSS.maskMass
        apply prod_congr rfl
        intro j _
        unfold JSS.symbolMass
        apply sum_congr rfl
        intro i _
        by_cases h : a i = y j <;> simp [h]
      · rfl

/-- The ambient-dimension-independent subspace gap in the alphabet
notation used by the sparse-relation and random-matrix modules. -/
theorem alphabet_subspace_uniform_gap (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (ha : Function.Injective a)
    (hn : ∃ i j, w i ≠ w j) (d : ℕ) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ (J : Type) [Fintype J] [DecidableEq J]
      (S : Submodule (ZMod q) (J → ZMod q)),
      d ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) →
      ¬ HasZeroBlock S d → ¬ HasCopyBlock (JSS.symbolMass w a) S d →
      (∑ x : J → ι, if a ∘ x ∈ S then ∏ j, w (x j) else 0) ≤
        max ((∑ i, if a i = 0 then w i else 0) ^ d) (∑ i, w i ^ (d + 1)) - η := by
  obtain ⟨η, hη, hgap⟩ := subspace_uniform_gap (JSS.symbolMass w a)
    (JSS.symbolMass_nonneg (fun i => (hw i).le)) (symbolMass_sum hs)
    (symbolMass_nonuniform ha hw hn) d hd
  refine ⟨η, hη, ?_⟩
  intro J _ _ S hcod hz hb
  have he := symbolMass_subspace_mass w a S
  have h := hgap J S hcod hz hb
  rw [← he, symbolMass_collision ha d, symbolMass_zero] at h
  exact h

end JSS.Extremizer
