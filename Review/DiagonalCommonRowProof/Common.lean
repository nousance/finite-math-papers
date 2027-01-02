module

public import Review.DiagonalRepeatedProof.Size

@[expose] public section

/-! # The common row is uniform and independent of the rest -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRepeated
open Finset
open FiniteMath.Verification.DiagonalIdentities
open MarginMatch (words)
open scoped Classical

theorem common {s q : ℕ} (hs : 1 ≤ s) (h2 : 0 < s + s) (hF : 0 < pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s)))
    (A : (Fin (s + s + (q + q)) → Bool) → Prop) (Q : (Fin (q + q) → Fin (s + s + (q + q)) → Bool) → Prop) :
    pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q)
        (fun H => Repeated (s + s) H ∧ A (H (Fin.castAdd (q + q) ⟨0, h2⟩)) ∧ Q (fun i => H (Fin.natAdd (s + s) i))) /
      pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s)) =
    (#{u : Fin (s + s + (q + q)) → Bool | #{j | u j = true} = s + q ∧ A u} : ℝ) / (s + s + (q + q)).choose (s + q) *
      ((#{G : Fin (q + q) → Fin (s + s + (q + q)) → Bool | Regular (s + q) q G ∧ Q G} : ℝ) /
        #{G : Fin (q + q) → Fin (s + s + (q + q)) → Bool | Regular (s + q) q G}) := by
  have first : ∀ (u : Fin (s + s + (q + q)) → Bool) (G : Fin (q + q) → Fin (s + s + (q + q)) → Bool),
      build (s := s) u G (Fin.castAdd (q + q) ⟨0, h2⟩) = u := fun u G => b1 u G ⟨0, hs⟩
  have h1 := count_top_all (q := q) hs A Q (fun H => A (H (Fin.castAdd (q + q) ⟨0, h2⟩)) ∧ Q (fun i => H (Fin.natAdd (s + s) i)))
    (fun u G => by rw [first]; simp only [b3])
  rw [pr_repeated hs] at hF ⊢
  have b0 : (0 : ℝ) < (s + s + (q + q)).choose (s + q) := by exact_mod_cast Nat.choose_pos (by omega)
  have c2 : (cnt (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) : ℝ) ≠ 0 := by
    intro h; rw [h, div_zero] at hF; exact lt_irrefl _ hF
  have c1 : (cnt (q + q) (s + s + (q + q)) (s + q) q : ℝ) ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div] at hF; exact lt_irrefl _ hF
  have w : #{u : Fin (s + s + (q + q)) → Bool | u ∈ words (s + s + (q + q)) (s + q) ∧ A u} =
      #{u : Fin (s + s + (q + q)) → Bool | #{j | u j = true} = s + q ∧ A u} :=
    congrArg card (filter_congr fun u _ => by simp [words])
  rw [w] at h1
  have e1 : pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q)
        (fun H => Repeated (s + s) H ∧ A (H (Fin.castAdd (q + q) ⟨0, h2⟩)) ∧ Q (fun i => H (Fin.natAdd (s + s) i))) =
      ((#{u : Fin (s + s + (q + q)) → Bool | #{j | u j = true} = s + q ∧ A u} : ℝ) *
        #{G : Fin (q + q) → Fin (s + s + (q + q)) → Bool | Regular (s + q) q G ∧ Q G}) / cnt (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) := by
    unfold pr; congr 1
    rw [← Nat.cast_mul]; refine congrArg Nat.cast ?_; refine Eq.trans ?_ h1
    convert rfl
  rw [e1]
  show _ = _ * (_ / (cnt (q + q) (s + s + (q + q)) (s + q) q : ℝ))
  field_simp

end DiagonalRepeated
