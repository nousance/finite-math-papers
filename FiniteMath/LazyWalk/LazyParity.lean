module

public import FiniteMath.LazyWalk.LazySplit

@[expose] public section

/-!
# Condition on the parity of a fair-bit sum

After fixing the last two blocks, at most one first-block word can
hit the prescribed parity. The second block translates this bounded
function uniformly over its bit space. This is the input to the
involution estimate.
-/

noncomputable section
namespace LazyWalk

open Finset
open scoped Classical BigOperators

variable {I E F R V : Type} [Fintype I] [Fintype E] [Fintype F] [Fintype R]
variable [AddCommGroup V] [Module Bit V]

def paritySum (c : I → V) (s : V) (z : I → ℂ) : ℂ :=
  ∑ x : I → Bit, if bitSum c x = s then phase z x else 0

private lemma first_phase_bound {c : E → V} (hc : LinearIndependent Bit c)
    {z : E → ℂ} (hz : ∀ i, ‖z i‖ = 1) (u s : V) :
    ‖∑ x : E → Bit, if bitSum c x + u = s then phase z x else 0‖ ≤ 1 := by
  by_cases h : ∃ x, bitSum c x + u = s
  · obtain ⟨x, hx⟩ := h
    rw [Fintype.sum_eq_single x, ite_eq_left hx, phase_norm hz]
    intro y hy
    exact ite_eq_right (fun h' => hy (bitSum_injective hc (add_right_cancel (h'.trans hx.symm))))
  · simp [not_exists.mp h]

omit [Module Bit V] in
lemma split_bitSum (e : E ⊕ F ⊕ R ≃ I) (c : I → V)
    (x : E → Bit) (y : F → Bit) (t : R → Bit) :
    bitSum c (assemble e (x, y, t)) =
      bitSum (left e c) x + (bitSum (middle e c) y + bitSum (right e c) t) := by
  rw [bitSum, ← e.sum_comp (fun i => (assemble e (x, y, t) i).val • c i)]
  simp only [Fintype.sum_sum_type, assemble_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

lemma split_phase (e : E ⊕ F ⊕ R ≃ I) (z : I → ℂ)
    (x : E → Bit) (y : F → Bit) (t : R → Bit) :
    phase z (assemble e (x, y, t)) =
      phase (left e z) x * (phase (middle e z) y * phase (right e z) t) := by
  rw [phase, ← e.prod_comp (fun i => z i ^ (assemble e (x, y, t) i).val)]
  simp only [Fintype.prod_sum_type, assemble_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

omit [Module Bit V] in
private lemma split_parity (e : E ⊕ F ⊕ R ≃ I) (c : I → V) (s : V) (z : I → ℂ) :
    paritySum c s z =
      ∑ y : F → Bit, ∑ t : R → Bit, ∑ x : E → Bit,
        if bitSum (left e c) x + (bitSum (middle e c) y + bitSum (right e c) t) = s then
          phase (left e z) x * (phase (middle e z) y * phase (right e z) t) else 0 := by
  rw [paritySum, ← (assemble e).sum_comp (fun x => if bitSum c x = s then phase z x else 0)]
  simp only [Fintype.sum_prod_type, split_bitSum, split_phase]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem parity_bound {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (e : E ⊕ F ⊕ R ≃ I) (c : I → V)
    (hE : LinearIndependent Bit (left e c)) (d : R → F → Bit)
    (hd : ∀ i, bitSum (middle e c) (d i) = right e c i)
    (s : V) {z : I → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖paritySum c s z‖ ≤ (Fintype.card (F → Bit) : ℝ) *
      ((Fintype.card (R → Bit) : ℝ) * ∏ i, kernel p (right e z i)) := by
  let L := Fintype.linearCombination Bit (middle e c)
  let g (u : F → Bit) : ℂ := ∑ x : E → Bit,
    if bitSum (left e c) x + L u = s then phase (left e z) x else 0
  have hg (u : F → Bit) : ‖g u‖ ≤ 1 :=
    first_phase_bound hE (z := left e z) (fun _ => hz _) _ _
  have hf (u : F → Bit) : ‖phase (middle e z) u‖ ≤ 1 :=
    (phase_norm (z := middle e z) (fun _ => hz _) u).le
  have he (y : F → Bit) (t : R → Bit) :
      L (y + bitSum d t) = bitSum (middle e c) y + bitSum (right e c) t := by
    rw [map_add, bitSum, map_sum]
    simp_rw [map_nsmul, show ∀ v, L v = bitSum (middle e c) v from
      fun v => (bitSum_linear _ _).symm, hd]
    rfl
  have ha (i : R) : d i + d i = 0 := funext fun j => bit_add_self _
  refine le_trans (le_of_eq (congrArg _ ?_)) (walk_bound hp hle d ha
    (z := right e z) (fun _ => hz _) hf hg)
  rw [split_parity e]
  refine sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_
  simp only [g, he, mul_sum]
  apply sum_congr rfl
  intro x _
  split <;> ring

end LazyWalk
