module

public import Review.SymmWeightProof.Lists

@[expose] public section

/-! # The dense pair behind a heavy set -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset FiniteMath.SymmCount
open scoped Classical

variable {Lab W : Type} [Fintype Lab] [Fintype W]

/-- A heavy set at one label that weighs more than one sees a dense test table at some label,
with a second set that is almost as heavy. -/
theorem heavy_dense {ω : Lab × W → ℝ} (w0 : ∀ x, 0 ≤ ω x) (r : Lab × W → Lab × W → Prop) (c : Lab)
    (η : ℝ) (h0 : 0 < η) (X : Finset (Lab × W))
    (hone : 1 < mass ω ((X ∩ univ.filter fun a => a.1 = c).filter
      fun a => η * mass ω X < mass ω (X.filter (r a)))) :
    ∃ (c' : Lab) (S T : Finset W), mass (fun x => ω (c, x)) S =
        mass ω ((X ∩ univ.filter fun a => a.1 = c).filter
          fun a => η * mass ω X < mass ω (X.filter (r a))) ∧
      η/(2*Fintype.card Lab) * mass (fun x => ω (c, x)) S ≤ mass (fun x => ω (c', x)) T ∧
      η/2 * (mass (fun x => ω (c, x)) S * mass (fun x => ω (c', x)) T) ≤
        ∑ q ∈ S ×ˢ T, when (r (c, q.1) (c', q.2)) (ω (c, q.1) * ω (c', q.2)) := by
  set H := (X ∩ univ.filter fun a => a.1 = c).filter
      fun a => η * mass ω X < mass ω (X.filter (r a)) with hH
  have H0 := mass_nonneg w0 H
  have H1 : ∀ a ∈ H, a.1 = c := fun a ha =>
    (mem_filter.1 (mem_inter.1 (mem_filter.1 ha).1).2).2
  have H2 : ∀ a ∈ H, η * mass ω X < mass ω (X.filter (r a)) := fun a ha => (mem_filter.1 ha).2
  have HX : H ⊆ X := fun a ha => (mem_inter.1 (mem_filter.1 ha).1).1
  have hHX := mass_mono w0 HX
  let S : Finset W := H.image Prod.snd
  let T : Lab → Finset W := fun c' => (X.filter fun a => a.1 = c').image Prod.snd
  have eH : H = S.image fun x => (c, x) := by
    ext ⟨a1, a2⟩
    simp only [S, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · intro h; exact ⟨a2, ⟨a1, a2, h, rfl⟩, (H1 _ h).symm, rfl⟩
    · rintro ⟨x, ⟨a, b, h, rfl⟩, rfl, rfl⟩
      have := H1 _ h
      simp only at this
      rw [← this]; exact h
  have eT : ∀ c', (X.filter fun a => a.1 = c') = (T c').image fun x => (c', x) := by
    intro c'
    ext ⟨a1, a2⟩
    simp only [T, mem_image, mem_filter, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨a2, ⟨a1, a2, ⟨h, rfl⟩, rfl⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨a, b, ⟨h, rfl⟩, rfl⟩, rfl, rfl⟩; exact ⟨h, rfl⟩
  have inj : ∀ c' : Lab, Function.Injective fun x : W => (c', x) := fun c' x y h => (Prod.mk.inj h).2
  have cS : mass (fun x => ω (c, x)) S = mass ω H := by
    unfold mass
    conv_rhs => rw [eH]
    rw [sum_image fun x _ y _ h => inj c h]
  have sT : ∀ g : Lab × W → ℝ, ∑ c', ∑ x ∈ T c', g (c', x) = ∑ a ∈ X, g a := by
    intro g
    rw [← sum_fiberwise_of_maps_to (s := X) (t := (univ : Finset Lab)) (g := Prod.fst)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun c' _ => ?_
    rw [eT c', sum_image fun x _ y _ h => inj c' h]
  let N : Lab → ℝ := fun c' => ∑ q ∈ S ×ˢ T c', when (r (c, q.1) (c', q.2)) (ω (c, q.1) * ω (c', q.2))
  have sN : ∑ a ∈ H, ω a * mass ω (X.filter (r a)) = ∑ c', N c' := by
    have e1 : ∀ x, ω (c, x) * mass ω (X.filter (r (c, x))) =
        ∑ c', ∑ y ∈ T c', when (r (c, x) (c', y)) (ω (c, x) * ω (c', y)) := by
      intro x
      rw [sT fun a => when (r (c, x) a) (ω (c, x) * ω a)]
      unfold mass when
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp
    conv_lhs => rw [eH]
    rw [sum_image fun x _ y _ h => inj c h]
    simp only [e1, N, sum_product]
    exact sum_comm
  have L0 : (0:ℝ) < Fintype.card Lab := by
    have : Nonempty Lab := ⟨c⟩
    exact_mod_cast Fintype.card_pos
  have sT' : ∑ c', mass (fun x => ω (c', x)) (T c') = mass ω X := sT ω
  have big : η * mass ω X * mass ω H ≤ ∑ c', N c' := by
    rw [← sN]
    calc η * mass ω X * mass ω H = ∑ a ∈ H, ω a * (η * mass ω X) := by
          unfold mass; rw [← sum_mul]; ring
      _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (H2 a ha).le (w0 a)
  have X0 : 0 < mass ω X := by linarith
  have T0 : ∀ c', 0 ≤ mass (fun x => ω (c', x)) (T c') := fun c' => mass_nonneg (fun x => w0 _) _
  obtain ⟨c', g1, g2⟩ : ∃ c', η/2 * (mass ω H * mass (fun x => ω (c', x)) (T c')) ≤ N c' ∧
      η * mass ω X * mass ω H / (2*Fintype.card Lab) ≤ N c' := by
    by_contra hcon
    push Not at hcon
    have : ∑ c', N c' < ∑ c' : Lab, (η/2 * (mass ω H * mass (fun x => ω (c', x)) (T c')) +
        η * mass ω X * mass ω H / (2*Fintype.card Lab)) := by
      refine sum_lt_sum_of_nonempty ⟨c, mem_univ _⟩ fun c' _ => ?_
      have p1 : 0 ≤ η/2 * (mass ω H * mass (fun x => ω (c', x)) (T c')) := by
        have := T0 c'; positivity
      have p2 : 0 < η * mass ω X * mass ω H / (2*Fintype.card Lab) := by positivity
      by_cases h : η/2 * (mass ω H * mass (fun x => ω (c', x)) (T c')) ≤ N c'
      · linarith [hcon c' h]
      · linarith [not_le.1 h]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sT', sum_const, card_univ, nsmul_eq_mul] at this
    have e : (Fintype.card Lab : ℝ) * (η * mass ω X * mass ω H / (2*Fintype.card Lab)) =
        η * mass ω X * mass ω H / 2 := by field_simp
    rw [e] at this
    linarith
  have Nle : N c' ≤ mass ω H * mass (fun x => ω (c', x)) (T c') := by
    rw [← cS]
    unfold mass
    rw [sum_mul_sum, ← sum_product']
    refine sum_le_sum fun q _ => ?_
    unfold when; split
    · exact le_rfl
    · exact mul_nonneg (w0 _) (w0 _)
  have g3 := g2.trans Nle
  rw [div_le_iff₀ (by positivity)] at g3
  refine ⟨c', S, T c', cS, ?_, by rw [cS]; exact g1⟩
  rw [cS, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 : (η * mass ω X) * mass ω H ≤ (mass (fun x => ω (c', x)) (T c') * (2*Fintype.card Lab)) *
      mass ω H := by linarith
  have h2 := le_of_mul_le_mul_right h1 (by linarith)
  nlinarith

end FiniteMath.SymmWeight
