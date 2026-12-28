module

public import FiniteMath.FiniteLaw.JSSMultiplierLift

@[expose] public section

/-!
# Reducing original law multipliers without identifying distinct labels

The forward direction complements multiplier lifting. A finite family of
original multipliers can be sent injectively to residue units, preserving
every proportional-letter event.
-/

noncomputable section
namespace JSS.Multipliers
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

theorem preserves_of_permutation (w : ι → ℝ) (b : ι → ZMod q)
    (u : (ZMod q)ˣ) (σ : ι ≃ ι)
    (hw : ∀ i, w (σ i) = w i) (hb : ∀ i, b (σ i) = (u : ZMod q) * b i) :
    JSS.Extremizer.Preserves (JSS.symbolMass w b) (JSS.Extremizer.affine u 0) := by
  intro z
  change JSS.symbolMass w b ((u : ZMod q) * z + 0) = JSS.symbolMass w b z
  rw [add_zero]
  unfold JSS.symbolMass
  calc
    (∑ i, if b i = (u : ZMod q) * z then w i else 0) =
        ∑ i, if b (σ i) = (u : ZMod q) * z then w (σ i) else 0 :=
      (σ.sum_comp (fun i => if b i = (u : ZMod q) * z then w i else 0)).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [hw, hb]
      have he : (u : ZMod q) * b i = (u : ZMod q) * z ↔ b i = z :=
        ⟨mul_left_cancel₀ u.ne_zero, fun h => congrArg (fun t => (u : ZMod q) * t) h⟩
      simp only [he]

theorem reduce_multiplier {K : Type*} [Field K]
    (w : ι → ℝ) (a : ι → K) (ha : Function.Injective a)
    (b : ι → ZMod q) (hb : Function.Injective b)
    (hz : ∀ i, b i = 0 ↔ a i = 0)
    (hprod : ∀ i j l m, a i * a j = a l * a m → b i * b j = b l * b m)
    (hnz : ∃ i, a i ≠ 0) {t : K} (ht : IsLawMultiplier w a t) :
    ∃ u : (ZMod q)ˣ,
      JSS.Extremizer.Preserves (JSS.symbolMass w b) (JSS.Extremizer.affine u 0) ∧
      ∀ i j, b j = (u : ZMod q) * b i ↔ a j = t * a i := by
  obtain ⟨ht0, σ, hσw, hσa⟩ := ht
  obtain ⟨i₀, hi₀⟩ := hnz
  have hbi₀ : b i₀ ≠ 0 := fun h => hi₀ ((hz i₀).mp h)
  have hbσ : b (σ i₀) ≠ 0 := by
    intro h
    have he := (hz (σ i₀)).mp h
    rw [hσa] at he
    exact (mul_ne_zero ht0 hi₀) he
  let u : (ZMod q)ˣ := Units.mk0 (b (σ i₀) / b i₀) (div_ne_zero hbσ hbi₀)
  have hσb (i : ι) : b (σ i) = (u : ZMod q) * b i := by
    have hm : b (σ i) * b i₀ = b (σ i₀) * b i :=
      hprod (σ i) i₀ (σ i₀) i (by rw [hσa, hσa]; ring)
    change b (σ i) = (b (σ i₀) / b i₀) * b i
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hbi₀).mpr hm
  refine ⟨u, preserves_of_permutation w b u σ hσw hσb, ?_⟩
  intro i j
  constructor
  · intro h
    have hj : j = σ i := hb (h.trans (hσb i).symm)
    simpa only [hj] using hσa i
  · intro h
    have hj : j = σ i := ha (h.trans (hσa i).symm)
    simpa only [hj] using hσb i

omit [Fintype ι] in
/-- Any assignment preserving the pair incidences is injective on distinct
original multipliers. A single nonzero atom detects the multiplier. -/
theorem reduction_injective {K G : Type*} [Field K]
    (w : ι → ℝ) (a : ι → K) (b : ι → ZMod q)
    (v : G → K) (hv : Function.Injective v)
    (hLaw : ∀ g, IsLawMultiplier w a (v g))
    (hnz : ∃ i, a i ≠ 0) (f : G → (ZMod q)ˣ)
    (he : ∀ g i j, b j = (f g : ZMod q) * b i ↔ a j = v g * a i) :
    Function.Injective f := by
  obtain ⟨i₀, hi₀⟩ := hnz
  intro g h hgh
  obtain ⟨_, σ, _, hσ⟩ := hLaw g
  have hpair := (he g i₀ (σ i₀)).mpr (hσ i₀)
  rw [hgh] at hpair
  have heq := (he h i₀ (σ i₀)).mp hpair
  exact hv (mul_right_cancel₀ hi₀ ((hσ i₀).symm.trans heq))

end JSS.Multipliers
