module

public import Review.ExpansionProof.StripsFinite
public import Review.ExpansionProof.ExpansionDefs
public import Review.ExpansionProof.CoreFair

@[expose] public section

/-! # Restricting a membership test to its active labels -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset
open scoped Classical

variable {m j : ℕ} {r p b : ℝ}

namespace Strips

def labels (I : Finset (Fin m)) : Fin I.card ↪ Fin m :=
  ⟨I.orderEmbOfFin rfl, (I.orderEmbOfFin rfl).injective⟩

theorem labels_mem (I : Finset (Fin m)) (j : Fin I.card) : labels I j ∈ I :=
  I.orderEmbOfFin_mem rfl j

/-- A word on the active labels suffices. Zero serves as an arbitrary extension
on the other labels, including when its probability under the law vanishes. -/
def activeTest (V : Core.Space m) (z : Word (active V).card) : Prop :=
  wordVec (Function.extend (labels (active V)) z (fun _ => 0)) ∈ V

theorem activeTest_iff (V : Core.Space m) (y : Word m) :
    activeTest V (y ∘ labels (active V)) ↔ wordVec y ∈ V := by
  refine mem_iff_of_active_eq ?_
  intro i hi
  have hmem : i ∈ Set.range (labels (active V)) := by
    change i ∈ Set.range ((active V).orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact hi
  obtain ⟨u, rfl⟩ := hmem
  unfold wordVec vector
  rw [(labels (active V)).injective.extend_apply]
  rfl

private theorem wordMass_restrict (h : r + p + b = 1)
    (s : Fin j ↪ Fin m) (P : Word j → Prop) :
    wordMass r p b (fun y : Word m => P (y ∘ s)) = wordMass r p b P := by
  have he : (∑ y : Word m, colMass r p b y * if P (y ∘ s) then 1 else 0) =
      ∑ z : Word j, colMass r p b z * if P z then 1 else 0 :=
    NearFair.Analytic.expect_piW_embedding (fun _ : Fin m => ![r, p, b])
      (fun _ => entryMass_sum h) s (fun z => if P z then 1 else 0)
  simpa only [wordMass, mul_ite, mul_one, mul_zero] using he

theorem actual_restrict (h : r + p + b = 1) (V : Core.Space m) :
    actual r p b V = wordMass r p b (activeTest V) := by
  rw [← wordMass_restrict h (labels (active V))]
  simp only [wordMass, actual, activeTest_iff]

theorem mass_nonneg (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (V : Core.Space m) :
    0 ≤ actual r p b V := by
  apply sum_nonneg
  intro y _
  split
  · exact colMass_nonneg hr hp hb y
  · exact le_rfl

end Strips

/-- A uniform strict gap below any positive cutoff for arbitrary ambient
dimension. Only the number of active coordinates is bounded. -/
theorem actual_gap (B : ℝ) (hB : 0 < B) (S : ℕ) :
    ∃ γ η : ℝ, 0 < γ ∧ γ < B ∧ 0 < η ∧
      ∀ {m : ℕ} (V : Core.Space m), (active V).card ≤ S → fair V < B →
        ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ η → |δ| ≤ η →
          actual ρ (pos ρ δ) (neg ρ δ) V ≤ γ := by
  obtain ⟨γ, η, hγ, hγB, hη, hg⟩ := Strips.finite_gap B hB S
  refine ⟨γ, η, hγ, hγB, hη, ?_⟩
  intro m V hV hfair ρ δ hρ hρη hδ
  rw [Strips.actual_restrict (pos_neg_sum ρ δ)]
  refine hg _ hV (Strips.activeTest V) ?_ ρ δ hρ hρη hδ
  rw [← Strips.actual_restrict (by norm_num : (0 : ℝ) + 1/2 + 1/2 = 1)]
  exact lt_of_eq_of_lt (Core.column_fair V) hfair

end FiniteMath.Boundary.Expansion
end
