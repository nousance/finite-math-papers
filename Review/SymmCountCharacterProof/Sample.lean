module

public import Review.SymmCountCharacterProof.Character

@[expose] public section

/-! # The character bias with phases on the sample spaces -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

/-- The law of a label. -/
def labelLaw {I X : Type} [Fintype I] (a : I → X) (P : I → ℝ) (z : X) : ℝ :=
  ∑ i ∈ univ.filter (fun i => a i = z), P i

theorem labelLaw_isLaw {I X : Type} [Fintype I] [Fintype X] (a : I → X) (P : I → ℝ)
    (h0 : ∀ i, 0 ≤ P i) (h1 : ∑ i, P i = 1) : IsLaw (labelLaw a P) :=
  ⟨fun z => sum_nonneg fun i _ => h0 i, by
    rw [← h1]
    exact sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := a) (fun _ _ => mem_univ _) P⟩

theorem label_sum {I X : Type} [Fintype I] [Fintype X] (a : I → X) (F : I → ℂ) (g : X → ℂ) :
    ∑ z, (∑ i ∈ univ.filter (fun i => a i = z), F i) * g z = ∑ i, F i * g (a i) := by
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset I)) (t := (univ : Finset X)) (g := a)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem label_norm {I X : Type} [Fintype I] (a : I → X) (P : I → ℝ) (h0 : ∀ i, 0 ≤ P i)
    (f : I → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (z : X) :
    ‖∑ i ∈ univ.filter (fun i => a i = z), (P i : ℂ) * f i‖ ≤ labelLaw a P z := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i)]
  exact mul_le_of_le_one_right (h0 i) (hf i)

theorem character_bias_sample (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ c : ℕ, ∀ K : ℝ, 1 ≤ K → ∀ (k : ℕ) (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, p^k • x = 0) →
      ∀ (I J : Type) [Fintype I] [Fintype J] (P : I → ℝ) (Q : J → ℝ),
      (∀ i, 0 ≤ P i) → ∑ i, P i = 1 → (∀ j, 0 ≤ Q j) → ∑ j, Q j = 1 →
      ∀ (a : I → G) (b : J → AddChar G ℂ),
      SpreadMod p K (labelLaw a P) → SpreadMod p K (labelLaw b Q) →
      ∀ (f : I → ℂ) (g : J → ℂ), (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
      ∀ γ : ℝ, 0 < γ → γ ≤ ‖∑ i, ∑ j, (P i : ℂ) * Q j * (f i * g j * b j (a i))‖ →
      Real.logb 2 (Fintype.card G) ≤
        4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (1/γ) + k * (2*K)^c) := by
  obtain ⟨c, hc⟩ := character_bias p C hFR
  refine ⟨c, fun K hK k G _ _ hk I J _ _ P Q p0 p1 q0 q1 a b sa sb f g hf hg γ h0 hγ => ?_⟩
  refine hc K hK k G (labelLaw a P) (labelLaw b Q) hk (labelLaw_isLaw a P p0 p1)
    (labelLaw_isLaw b Q q0 q1) sa sb
    (fun z => ∑ i ∈ univ.filter (fun i => a i = z), (P i : ℂ) * f i)
    (fun z => ∑ j ∈ univ.filter (fun j => b j = z), (Q j : ℂ) * g j)
    (label_norm a P p0 f hf) (label_norm b Q q0 g hg) γ h0 (hγ.trans (le_of_eq ?_))
  congr 1
  rw [label_sum b (fun j => (Q j : ℂ) * g j)
    (fun χ => ∑ x, (∑ i ∈ univ.filter (fun i => a i = x), (P i : ℂ) * f i) * χ x), sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [label_sum a (fun i => (P i : ℂ) * f i) (fun x => b j x), mul_sum]
  exact sum_congr rfl fun i _ => by ring

end FiniteMath.SymmCount
