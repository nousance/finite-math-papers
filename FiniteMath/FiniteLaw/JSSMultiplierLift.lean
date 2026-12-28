module

public import FiniteMath.FiniteLaw.JSSExtremizerAffine
public import FiniteMath.FiniteLaw.JSSMassMoments
public import FiniteMath.FiniteLaw.JSSSpecializeMultiplicative

@[expose] public section

/-!
# Lifting residue-law multipliers to the original alphabet

Reflection of product incidences prevents spurious symmetries after
specialization. The conclusion also reflects each individual proportional
letter pair, which is what is needed for full-matrix dominant events.
-/

noncomputable section
namespace JSS.Multipliers
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def IsLawMultiplier {K : Type*} [Field K] (w : ι → ℝ) (a : ι → K) (t : K) : Prop :=
  t ≠ 0 ∧ ∃ σ : ι ≃ ι, (∀ i, w (σ i) = w i) ∧ ∀ i, a (σ i) = t * a i

theorem residue_permutation (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (b : ι → ZMod q) (hb : Function.Injective b) (u : (ZMod q)ˣ)
    (hp : JSS.Extremizer.Preserves (JSS.symbolMass w b) (JSS.Extremizer.affine u 0)) :
    ∃ σ : ι ≃ ι, (∀ i, w (σ i) = w i) ∧ ∀ i, b (σ i) = (u : ZMod q) * b i := by
  have hpres (z : ZMod q) : JSS.symbolMass w b ((u : ZMod q) * z) = JSS.symbolMass w b z := by
    simpa only [JSS.Extremizer.affine_apply, add_zero] using hp z
  have hex (i : ι) : ∃ j, b j = (u : ZMod q) * b i := by
    by_contra! hn
    have hz : JSS.symbolMass w b ((u : ZMod q) * b i) = 0 := by
      simp [JSS.symbolMass, hn]
    have he := hpres (b i)
    rw [hz, JSS.symbolMass_letter hb w i] at he
    exact (hw i).ne' he.symm
  choose f hf using hex
  have hfi : Function.Injective f := by
    intro i j hij
    apply hb
    apply mul_left_cancel₀ u.ne_zero
    rw [← hf i, ← hf j, hij]
  let σ : ι ≃ ι := Equiv.ofBijective f ⟨hfi, Finite.surjective_of_injective hfi⟩
  have hσ (i : ι) : b (σ i) = (u : ZMod q) * b i := hf i
  refine ⟨σ, ?_, hσ⟩
  intro i
  calc
    w (σ i) = JSS.symbolMass w b (b (σ i)) := (JSS.symbolMass_letter hb w _).symm
    _ = JSS.symbolMass w b ((u : ZMod q) * b i) := by rw [hσ]
    _ = JSS.symbolMass w b (b i) := hpres _
    _ = w i := JSS.symbolMass_letter hb w i

/-- Every preserving residue multiplier has an original preserving
multiplier with exactly the same proportional-letter incidences. -/
theorem lift_multiplier {K : Type*} [Field K]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (a : ι → K) (ha : Function.Injective a)
    (b : ι → ZMod q) (hb : Function.Injective b)
    (hz : ∀ i, b i = 0 ↔ a i = 0)
    (hprod : ∀ i j l m, b i * b j = b l * b m → a i * a j = a l * a m)
    (hnz : ∃ i, a i ≠ 0) (u : (ZMod q)ˣ)
    (hp : JSS.Extremizer.Preserves (JSS.symbolMass w b) (JSS.Extremizer.affine u 0)) :
    ∃ t : K, IsLawMultiplier w a t ∧
      ∀ i j, b j = (u : ZMod q) * b i ↔ a j = t * a i := by
  obtain ⟨σ, hσw, hσ⟩ := residue_permutation w hw b hb u hp
  obtain ⟨i₀, hi₀⟩ := hnz
  have hbi₀ : b i₀ ≠ 0 := fun h => hi₀ ((hz i₀).mp h)
  have hσi₀ : a (σ i₀) ≠ 0 := by
    intro h
    have he := (hz (σ i₀)).mpr h
    rw [hσ] at he
    exact (mul_ne_zero u.ne_zero hbi₀) he
  let t := a (σ i₀) / a i₀
  have ht : t ≠ 0 := div_ne_zero hσi₀ hi₀
  have he (i : ι) : a (σ i) = t * a i := by
    have hm : a (σ i) * a i₀ = a (σ i₀) * a i :=
      hprod (σ i) i₀ (σ i₀) i (by rw [hσ, hσ]; ring)
    dsimp [t]
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hi₀).mpr hm
  refine ⟨t, ⟨ht, σ, hσw, he⟩, ?_⟩
  intro i j
  constructor
  · intro h
    have hj : j = σ i := hb (h.trans (hσ i).symm)
    simpa only [hj] using he i
  · intro h
    have hj : j = σ i := ha (h.trans (he i).symm)
    simpa only [hj] using hσ i

end JSS.Multipliers
