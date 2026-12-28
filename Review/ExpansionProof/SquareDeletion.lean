module

public import Review.ExpansionProof.SquareAtoms
public import Review.ExpansionProof.SquareCompress
public import Review.ExpansionProof.DeletionHeight

@[expose] public section

/-! # One row at a largest coefficient or two redundant columns -/

noncomputable section
namespace FiniteMath.Boundary.Square

open FiniteMath.Review Finset
open scoped Classical

variable {m n : ℕ} {ρ δ α ν a r p b : ℝ}

/-- With the retained rows stored as columns, the event on that block
consists of the large-exponent test on its transpose. -/
def rowTest (α ν : ℝ) (i : Fin (m+1)) (x : Sample (m+1) (m+1)) : Prop :=
  tested α ν (fun y => largeExponent κ (mat (transpose y)))
    (transpose (dropRow i x)) (fun _ : Fin 1 => transpose x i)

/-- No arithmetic test is needed when two columns can be deleted. -/
def twoTests (α ν : ℝ) (j : Fin (m+2)) (k : Fin (m+1)) (x : Sample (m+2) (m+2)) : Prop :=
  tested α ν (fun _ => True) (dropCol k (dropCol j x)) ![x j, dropCol j x k]

private theorem one_column (E : Sample n 1 → Prop) :
    (∑ y, if E (fun _ => y) then colMass r p b y else 0) = prob r p b E := by
  let e : Word n ≃ Sample n 1 :=
    { toFun := fun y _ => y
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => funext fun i => congrArg x (Subsingleton.elim _ i) }
  unfold prob
  rw [← e.sum_comp]
  simp [e, weight]

/-- After summing over a fixed deleted row, the only arithmetic probability
remaining is the unconditional tail of the retained rectangle. -/
theorem rowTest_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (ha : 0 ≤ a) (α ν : ℝ) (i : Fin (m+1)) :
    prob ρ (pos ρ δ) (neg ρ δ) (rowTest α ν i) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (oversized (m := m+1) (l := m) ρ δ α ν a) +
      prob ρ (pos ρ δ) (neg ρ δ) (fun y : Sample m (m+1) => largeExponent κ (mat y)) *
        a^(m+1) := by
  let E (y : Sample (m+1) m) := largeExponent κ (mat (transpose y))
  have h := sum_tests hρ hρ' hδ ha α ν E 1
  rw [pow_one, show E = (fun y => largeExponent κ (mat (transpose y))) from rfl,
    prob_transpose (fun y => largeExponent κ (mat y))] at h
  unfold rowTest
  rw [prob_splitRow i (fun y z => tested α ν E (transpose y) (fun _ : Fin 1 => z))]
  simp_rw [one_column]
  rw [expect_transpose (fun y => prob ρ (pos ρ δ) (neg ρ δ) (tested (s := 1) α ν E y))]
  exact h

theorem twoTests_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (ha : 0 ≤ a) (α ν : ℝ) (j : Fin (m+2)) (k : Fin (m+1)) :
    prob ρ (pos ρ δ) (neg ρ δ) (twoTests α ν j k) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (oversized (m := m+2) (l := m) ρ δ α ν a) +
        (a^(m+2))^2 := by
  have h := sum_tests (m := m+2) (l := m) hρ hρ' hδ ha α ν (fun _ => True) 2
  rw [prob_true (pos_neg_sum _ _), one_mul] at h
  unfold twoTests
  rw [prob_splitCols j k (tested α ν (fun _ => True))]
  exact h

private theorem exists_incompressible {x : Sample n n} (hx : ¬ full (mat x))
    (hfree : pairFree x) (hc : ¬leftCompressed α ν x) :
    ∃ u, ExpansionProjection.incompressible α ν u ∧ normal x u := by
  obtain ⟨u, hu, hn⟩ := (not_full_iff_exists_normal x).mp hx
  refine ⟨u, ?_, hn⟩
  by_contra h
  apply hc
  refine ⟨hx, hfree, u, hu, h, ?_⟩
  have he : (fun j => ∑ i, (vector (x j) i : ℝ) * u i) = 0 := funext hn
  rw [he, WithLp.toLp_zero]
  exact Submodule.zero_mem _

/-- The pivot is chosen using the full square only here. The event for each
fixed index remembers neither its maximality nor the full-square atom test.
The other alternative requires two independent fresh columns to lie in the
retained column space. -/
theorem deletion_cover (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (α ν : ℝ) (x : Sample (m+2) (m+2))
    (hheight : ∀ h : ℕ, 1 ≤ (3/5 : ℝ)^(m+2) * (2 * ((m+2 : ℕ) : ℝ) * h + 1) →
      Real.exp (κ * (m+2 : ℕ)) ≤ (h : ℝ))
    (hx : ¬ full (mat x) ∧ pairFree x) :
    leftCompressed α ν x ∨ leftCompressed α ν (transpose x) ∨
      oversized ρ δ α ν (3/5) x ∨ (∃ i, rowTest α ν i x) ∨ (∃ j k, twoTests α ν j k x) := by
  by_cases hl : leftCompressed α ν x
  · exact Or.inl hl
  right
  by_cases hr : leftCompressed α ν (transpose x)
  · exact Or.inl hr
  right
  by_cases hb : oversized ρ δ α ν (3/5) x
  · exact Or.inl hb
  right
  obtain ⟨u, hu, hnu⟩ := exists_incompressible hx.1 hx.2 hl
  obtain ⟨i, hi, hd⟩ := exists_clearing_pivot x u hu.1 hnu ρ δ _ hρ hρ' hδ (atom_le hb hu hnu)
  rcases deletion_cases x u i hnu hi with ⟨hf, he⟩ | ⟨j, k, he⟩
  · have htx := mt (full_iff_full_transpose x).mpr hx.1
    obtain ⟨v, hv, hnv⟩ := exists_incompressible htx ⟨hx.2.2, hx.2.1⟩ hr
    refine Or.inl ⟨i, ⟨hf, ?_⟩, ⟨v, hv, fun r => hnv (i.succAbove r)⟩,
      fun w hw _ => he w hw i⟩
    intro h hp hclear
    refine le_trans ?_ (hheight h (hd h hp hclear))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_succ (m+1)) κ_pos.le)
  · refine Or.inr ⟨j, k, trivial, ⟨u, hu, fun r => hnu (j.succAbove (k.succAbove r))⟩, ?_⟩
    intro w hw r
    fin_cases r
    · exact he w hw j
    · exact he w hw (j.succAbove k)

end FiniteMath.Boundary.Square
end
