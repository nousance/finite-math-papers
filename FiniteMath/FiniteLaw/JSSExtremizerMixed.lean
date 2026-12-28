module

public import FiniteMath.FiniteLaw.JSSExtremizerAffine
public import FiniteMath.FiniteLaw.JSSRateGap

@[expose] public section

/-!
# Strict gaps for mixed zero-coordinate and collision constraints

Restricting a nonnegative finite law to its positive support lets the
strict Jensen inequalities apply without imposing positivity on unused
field elements. In particular the mixed mechanism loses at a tie between
the two pure mechanisms as well as on either side of the tie.
-/

noncomputable section
namespace JSS.Extremizer
open Finset
open scoped Classical

variable {A : Type*} [Fintype A]

theorem sum_positive_support (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ x : {x // 0 < μ x}, f (μ x)) = ∑ x, f (μ x) := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun x => 0 < μ x) (fun x => f (μ x))
  have hz : (∑ x : {x // ¬ 0 < μ x}, f (μ x)) = 0 := by
    apply sum_eq_zero
    intro x _
    have hx : μ x = 0 := le_antisymm (not_lt.mp x.property) (hμ x)
    rw [hx, hf]
  simpa only [hz, add_zero] using he

theorem collision_positive_support (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x) (j : ℕ) :
    (∑ x : {x // 0 < μ x}, μ x ^ (j + 1)) = collision μ j :=
  sum_positive_support μ hμ (fun t => t ^ (j + 1)) (by simp)

/-- A uniform statement allowing zero weights outside the positive support. -/
theorem mixed_zero_strict (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    {z : ℝ} (hz : 0 ≤ z) {d l : ℕ} (hl : 0 < l) (hld : l < d) :
    z ^ (d - l) * collision μ l < max (z ^ d) (collision μ d) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hn
  let : Nonempty {x // 0 < μ x} := ⟨⟨x, hx⟩⟩
  have hs' : (∑ x : {x // 0 < μ x}, μ x) = 1 :=
    (sum_positive_support μ hμ id rfl).trans hs
  have hn' : ∃ x y : {x // 0 < μ x}, μ x ≠ μ y := ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩
  have h := JSS.RateGap.mixed_zero_gap hz (fun x : {x // 0 < μ x} => x.property)
    hs' hn' hl hld
  simpa only [JSS.RateGap.base, JSS.RateGap.collision, collision_positive_support μ hμ] using h

/-- For fixed d, all genuine mixed cases share a positive loss. -/
theorem mixed_zero_uniform_gap (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    {z : ℝ} (hz : 0 ≤ z) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ l : ℕ, 0 < l → l < d →
      z ^ (d - l) * collision μ l ≤ max (z ^ d) (collision μ d) - η := by
  obtain ⟨η, hη, he⟩ := finite_strict_gap
    (fun l : Fin (d + 1) => z ^ (d - l.val) * collision μ l.val)
    (max (z ^ d) (collision μ d)) (fun l => ¬ (0 < l.val ∧ l.val < d)) (by
      intro l hl
      push Not at hl
      exact mixed_zero_strict μ hμ hs hn hz hl.1 hl.2)
  refine ⟨η, hη, ?_⟩
  intro l hl hld
  exact he ⟨l, by omega⟩ (not_not.mpr ⟨hl, hld⟩)

end JSS.Extremizer
