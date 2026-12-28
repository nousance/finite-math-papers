module

public import FiniteMath.FiniteLaw.JSSMultiplicityUnion
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Bonferroni bounds indexed by canonical finite labels

Labels are distinct even when the corresponding events are null or happen
to coincide on the sample space. No injectivity of event predicates is
required. The quadratic pair bound is enough for exponential asymptotics.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset
open scoped Classical

variable {Ω L : Type*} [Fintype Ω] [Fintype L]

theorem finite_union_bonferroni (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (E : L → Ω → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ l m, l ≠ m → eventMass w (fun x => E l x ∧ E m x) ≤ B) :
    (∑ l, eventMass w (E l)) - (Fintype.card L : ℝ)^2 * B ≤
      eventMass w (fun x => ∃ l, E l x) ∧
    eventMass w (fun x => ∃ l, E l x) ≤ ∑ l, eventMass w (E l) := by
  let labels := (univ : Finset L).toList
  let es := labels.map E
  have hu : eventUnion es = fun x => ∃ l, E l x := by
    funext x
    simp [eventUnion, es, labels]
  have hf : firstMoment w es = ∑ l, eventMass w (E l) := by
    simp [firstMoment, es, labels, List.map_map, Function.comp_def]
  have hlen : es.length = Fintype.card L := by simp [es, labels]
  have hpair : es.Pairwise (fun A C => eventMass w (fun x => A x ∧ C x) ≤ B) := by
    apply List.pairwise_map.mpr
    apply (Finset.nodup_toList univ).pairwise_of_forall_ne
    intro l _ m _ hlm
    exact hp l m hlm
  have hcharge := pairCharge_le_of_pairwise es B hpair
  have hchoose : (es.length.choose 2 : ℝ) ≤ (Fintype.card L : ℝ)^2 := by
    rw [hlen]
    exact_mod_cast Nat.choose_le_pow (Fintype.card L) 2
  have hcharge' := hcharge.trans (mul_le_mul_of_nonneg_right hchoose hB)
  obtain ⟨hl, hr⟩ := union_bonferroni hw es
  rw [hu, hf] at hl hr
  exact ⟨by linarith, hr⟩

theorem eventMass_split_of_subset (w : Ω → ℝ) (E D : Ω → Prop)
    (hDE : ∀ x, D x → E x) :
    eventMass w E = eventMass w D + eventMass w (fun x => E x ∧ ¬ D x) := by
  simp only [eventMass, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hD : D x
  · simp [hD, hDE x hD]
  · by_cases hE : E x <;> simp [hD, hE]

/-- The error is bounded by the labelled pair charge and the actual
probability outside the entire labelled union. -/
theorem finite_tail_error (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (E : L → Ω → Prop) (tail : Ω → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ l m, l ≠ m → eventMass w (fun x => E l x ∧ E m x) ≤ B)
    (hc : ∀ l x, E l x → tail x) :
    |eventMass w tail - ∑ l, eventMass w (E l)| ≤
      (Fintype.card L : ℝ)^2 * B +
        eventMass w (fun x => tail x ∧ ¬∃ l, E l x) := by
  obtain ⟨hl, hu⟩ := finite_union_bonferroni w hw E hB hp
  have hs := eventMass_split_of_subset w tail (fun x => ∃ l, E l x)
    (fun x h => by obtain ⟨l, hl⟩ := h; exact hc l x hl)
  have hn := eventMass_nonneg hw (fun x => tail x ∧ ¬∃ l, E l x)
  have hp0 : 0 ≤ (Fintype.card L : ℝ)^2 * B := mul_nonneg (sq_nonneg _) hB
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end JSS.Multiplicity
