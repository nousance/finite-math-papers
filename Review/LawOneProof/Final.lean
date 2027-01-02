module

public import Review.LawOneProof.Balance
public import Review.LawProperProof.ExtraUniform

/-! Uniform balance and the corank-one conclusion conditional only on
the rectangular denominator estimate. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset Filter JSS.Sparse JSS.Moving NumberField
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {K : Type*} [Field K] [NumberField K]
  {a : ι → K} {η : ℝ}

def unbalanced (a : ι → K) (m : ℕ) (Y : Matrix (Fin m) (Fin (m+1)) ι) :=
  ¬Balanced a (((m+1 : ℕ):ℝ)^6) Y

theorem uniform_balance (ha : Function.Injective a) (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ v ∈ laws ι η,
      mass v (unbalanced a m) ≤ θ^(m+1) := by
  let K₀ := laws ι η
  apply (laws_isCompact ι η).induction_on (p := fun s => ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ᶠ m : ℕ in atTop, ∀ v ∈ s, mass v (unbalanced a m) ≤ θ^(m+1))
  · exact ⟨1/2,by norm_num,by norm_num,Eventually.of_forall (by simp)⟩
  · rintro s t h ⟨θ,hθ,hθ',ht⟩
    exact ⟨θ,hθ,hθ',ht.mono fun _ hn v hv => hn v (h hv)⟩
  · rintro s t ⟨θ,hθ,hθ',h⟩ ⟨δ,hδ,hδ',g⟩
    refine ⟨max θ δ,hθ.trans_le (le_max_left _ _),max_lt hθ' hδ',?_⟩
    filter_upwards [h,g] with n hn gn
    intro v hv
    rcases hv with hv | hv
    · exact (hn v hv).trans (pow_le_pow_left₀ hθ.le (le_max_left _ _) _)
    · exact (gn v hv).trans (pow_le_pow_left₀ hδ.le (le_max_right _ _) _)
  · intro w hw
    obtain ⟨θ,hθ,hθ',hg⟩ := balance_rate ha (laws_two hη hw)
    have he : ∀ᶠ p in moving w, mass p.1 (unbalanced a p.2) ≤ θ^(p.2+1) := by
      obtain ⟨N,hN⟩ := box (P := fun v n => ∀ m : ℕ, m+1 = n →
        mass v (unbalanced a m) ≤ θ^n) hg
      filter_upwards [tendsto_fst.eventually hN,tendsto_snd.eventually (eventually_ge_atTop N)] with p hp hn
      exact hp (p.2+1) (by omega) _ rfl
    obtain ⟨N,hN⟩ := law_box (P := fun v m => mass v (unbalanced a m) ≤ θ^(m+1))
      (fun m => isClosed_le (continuous_mass_event _) continuous_const) he
    refine ⟨K₀ ∩ {v | Law v → ∀ m ≥ N, mass v (unbalanced a m) ≤ θ^(m+1)},
      inter_mem_nhdsWithin K₀ hN,θ,hθ,hθ',?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    exact fun v hv => hv.2 hv.1.1 m hm

universe u

theorem uniform_denom {F : Type u} [Field F] [Algebra ℚ F] {a : ι → F}
    (ha : Function.Injective a) (hη : 0 < η)
    (hden : ∀ (K : Type u) [Field K] [NumberField K] (c : ι → K),
      Function.Injective c → (∀ i, IsIntegral ℤ (c i)) →
      ∀ w ∈ laws ι η, Flat w → Denominators c w) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ laws ι η,
      Both a v 1 n (2 * (Exact.base a v 1 ^ n * Real.exp (-γ * n))) :=
  uniform_one ha hη fun K _ _ c hc hi w hw hf =>
    rect_of_denom hc (laws_two hη hw) (hden K c hc hi w hw hf)

end JSS.Proper.SquareProof
