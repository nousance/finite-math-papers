module

public import Review.ExpansionProof.LawBridge
public import Review.ExpansionProof.DeletionDefs

@[expose] public section

/-! # All-center atoms of left normals and independent column tests -/

noncomputable section
namespace FiniteMath.Boundary.Square

open FiniteMath.Review Finset Filter
open scoped Classical

variable {m l s : ℕ} {ρ δ α ν a : ℝ}

/-- The output of the all-center input on the transpose, so that its
normal vectors describe linear relations between the rows of x. -/
def oversized (ρ δ α ν a : ℝ) (x : Sample m l) : Prop :=
  ExpansionInput.exceptional ρ δ α ν (a-1/2) (optBlock l m (transpose x))

theorem oversized_prob (ρ δ α ν a : ℝ) (m l : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (oversized (m := m) (l := l) ρ δ α ν a) =
      ExpansionInput.exceptionProbability ρ δ α ν (a-1/2) l m := by
  unfold oversized
  rw [prob_transpose (fun y => ExpansionInput.exceptional ρ δ α ν (a-1/2) (optBlock l m y)),
    prob_exceptional]

/-- The same density window handles all three dimensions of retained block. -/
theorem oversized_bound (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν)
    (hν' : ν ≤ 1) (ha : 1/2 < a) (T : ℝ) (hT : 0 ≤ T) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1/2 → (n : ℝ) * δ^2 ≤ T →
      ∀ l : ℕ, l ≤ n → n ≤ l+2 →
        prob ρ (pos ρ δ) (neg ρ δ) (oversized (m := n) (l := l) ρ δ α ν a) ≤
          (1/4 : ℝ)^n := by
  obtain ⟨w, hw, hw', h⟩ :=
    ExpansionInput.kernel_atoms hα hα' hν hν' (sub_pos.mpr ha)
  obtain ⟨N, _, hN⟩ := h T hT 2 (1/4) (by norm_num)
  refine ⟨w, hw, hw', ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn ρ δ hρ hρ' hδ hδ' l hl hl'
  rw [oversized_prob]
  exact hN n l hn hl (by omega) ρ δ hρ hρ' hδ hδ'

theorem atom_le {x : Sample m l} (hx : ¬ oversized ρ δ α ν a x)
    {u : Fin m → ℝ} (hu : ExpansionProjection.incompressible α ν u) (hn : normal x u)
    (z : ℝ) : ExpansionInput.freshAtom ρ δ u z ≤ a^m := by
  by_contra! h
  refine hx ⟨u, hu, ?_, z, ?_⟩
  · intro j
    rw [Input_linear_row]
    exact hn j
  · rwa [show 1/2 + (a-1/2) = a by ring]

/-- E and the existence of an eligible relation are tested on x alone.
The new columns only need to satisfy every old relation. -/
def tested (α ν : ℝ) (E : Sample m l → Prop) (x : Sample m l) (y : Sample m s) : Prop :=
  E x ∧ (∃ u, ExpansionProjection.incompressible α ν u ∧ normal x u) ∧
    ∀ u, normal x u → normal y u

theorem prob_normal (ρ δ : ℝ) (u : Fin m → ℝ) (s : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun y : Sample m s => normal y u) =
      (ExpansionInput.freshAtom ρ δ u 0)^s := by
  rw [← Input_atom]
  exact prob_all_col s (fun z => (∑ i, (vector z i : ℝ) * u i) = 0)

/-- For an exposed block, choose one of its normals before looking at y.
Only the exceptional block can cost more than the product atom bound. -/
theorem conditional_tests (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (ha : 0 ≤ a) (α ν : ℝ) (E : Sample m l → Prop) (x : Sample m l) (s : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (tested (s := s) α ν E x) ≤
      (if oversized ρ δ α ν a x then 1 else 0) +
        (if E x then 1 else 0) * (a^m)^s := by
  have hp := pos_nonneg hρ' hδ
  have hb := neg_nonneg hρ' hδ
  by_cases he : oversized ρ δ α ν a x
  · rw [ite_eq_left he]
    exact (prob_le_one hρ hp hb (pos_neg_sum _ _) _).trans
      (le_add_of_nonneg_right (by split <;> positivity))
  rw [ite_eq_right he, zero_add]
  by_cases hE : E x
  · rw [ite_eq_left hE, one_mul]
    by_cases h : ∃ u, ExpansionProjection.incompressible α ν u ∧ normal x u
    · obtain ⟨u, hu, hn⟩ := h
      refine (prob_mono hρ hp hb (F := fun y => normal y u)
        (fun y hy => hy.2.2 u hn)).trans ?_
      rw [prob_normal]
      apply pow_le_pow_left₀ _ (atom_le he hu hn 0)
      rw [← Input_atom]
      exact sum_nonneg fun y _ => by split <;> [exact colMass_nonneg hρ hp hb y; exact le_rfl]
    · refine (prob_mono hρ hp hb (F := fun _ => False) (fun _ hy => h hy.2.1)).trans ?_
      rw [prob_false]
      positivity
  · refine (prob_mono hρ hp hb (F := fun _ => False) (fun _ hy => hE hy.1)).trans ?_
    simp [hE]

theorem sum_tests (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (ha : 0 ≤ a) (α ν : ℝ) (E : Sample m l → Prop) (s : ℕ) :
    (∑ x, weight ρ (pos ρ δ) (neg ρ δ) x *
      prob ρ (pos ρ δ) (neg ρ δ) (tested (s := s) α ν E x)) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (oversized (m := m) (l := l) ρ δ α ν a) +
      prob ρ (pos ρ δ) (neg ρ δ) E * (a^m)^s := by
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (conditional_tests hρ hρ' hδ ha α ν E x s)
    (weight_nonneg hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) x)).trans_eq ?_
  simp only [prob_eq_sum, mul_add, ← mul_assoc, sum_add_distrib, sum_mul]

end FiniteMath.Boundary.Square
end
