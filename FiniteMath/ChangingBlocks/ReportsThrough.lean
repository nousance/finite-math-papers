module

public import FiniteMath.ChangingBlocks.Reports

@[expose] public section

/-!
# Lost labels: the blocks through one slot show as much as all blocks

Let the slot a lie outside the block B, and let C be B with a added. For a polynomial f
that is symmetric in B, the sum of f(p∘(a j)) over j in C is symmetric in C. For j in B
its term is symmetric in the block C without j, which contains a. The remaining term,
for j = a, is f. So the integrals for the blocks that contain a give the integral of f.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

theorem symmetricIn.mono {B C : Finset ι} (h : B ⊆ C) {P : MvPolynomial ι ℝ}
    (hP : symmetricIn C P) : symmetricIn B P :=
  fun σ hσ => hP σ fun i hi => hσ i fun k => hi (h k)

/-- The polynomial with the slots a and j exchanged. -/
def exchanged (a j : ι) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.rename (Equiv.swap a j) P

theorem eval_exchanged (a j : ι) (P : MvPolynomial ι ℝ) (p : ι → ℝ) :
    MvPolynomial.eval p (exchanged a j P) =
      MvPolynomial.eval (fun i => p (Equiv.swap a j i)) P :=
  MvPolynomial.eval_rename _ _ _

/-- Exchanging a and j takes symmetry in B to symmetry in the block with a in place of j. -/
theorem exchanged_symmetric {B : Finset ι} {a j : ι} (ha : a ∉ B) (hj : j ∈ B)
    {P : MvPolynomial ι ℝ} (hP : symmetricIn B P) :
    symmetricIn ((insert a B).erase j) (exchanged a j P) := by
  intro σ hσ p
  rw [eval_exchanged, eval_exchanged]
  have aj : a ≠ j := fun e => ha (e ▸ hj)
  have fj : σ j = j := hσ j (by simp)
  have k := hP (Equiv.swap a j * σ * Equiv.swap a j) (fun i hi => ?_)
    (fun i => p (Equiv.swap a j i))
  · simpa using k
  · by_cases e : i = a
    · subst e
      simp [fj]
    · have ne : i ≠ j := fun e => hi (e ▸ hj)
      have : σ i = i := hσ i (by simp [e, hi])
      simp [Equiv.swap_apply_of_ne_of_ne e ne, this]

/-- The sum of all exchanges of a with a slot of C is symmetric in C. -/
theorem sum_symmetric {B : Finset ι} {a : ι} (ha : a ∉ B)
    {P : MvPolynomial ι ℝ} (hP : symmetricIn B P) :
    symmetricIn (insert a B) (∑ j ∈ insert a B, exchanged a j P) := by
  intro σ hσ p
  simp only [map_sum, eval_exchanged]
  have mem (j : ι) : σ j ∈ insert a B ↔ j ∈ insert a B := by
    constructor
    · intro h
      by_contra k
      exact k (by rwa [hσ j k] at h)
    · intro h
      by_contra k
      exact k (by rwa [σ.injective (hσ _ k)])
  refine Finset.sum_equiv σ (fun j => (mem j).symm) fun j hj => ?_
  -- the exchange with j followed by σ is the exchange with σ j up to a renaming inside B
  have k := hP (Equiv.swap a (σ j) * σ * Equiv.swap a j) (fun i hi => ?_)
    (fun i => p (Equiv.swap a (σ j) i))
  · simpa using k
  · by_cases e : i = a
    · subst e
      simp
    · have out : i ∉ insert a B := by simp [e, hi]
      have ne : i ≠ j := fun e => out (e ▸ hj)
      have ne' : i ≠ σ j := fun e => out (e ▸ (mem j).mpr hj)
      simp [Equiv.swap_apply_of_ne_of_ne e ne, hσ i out, Equiv.swap_apply_of_ne_of_ne e ne']

/-- With labels lost, the blocks of b slots that contain a determine the integrals of the
polynomials that are symmetric in any block of b slots. -/
theorem agree_through {a : ι} {b : ℕ} (hb : 0 < b) {n : ℕ} {μ ν : Measure (ι → ℝ)}
    (hμ : isLaw μ) (hν : isLaw ν) (h : ∀ B ∈ blocksThrough a b, agreeSymmetric n B μ ν)
    {B : Finset ι} (hB : B.card = b) : agreeSymmetric n B μ ν := by
  by_cases ha : a ∈ B
  · exact h B ⟨hB, ha⟩
  intro P hP sym
  have deg (j : ι) : (exchanged a j P).totalDegree ≤ n :=
    (MvPolynomial.totalDegree_rename_le _ _).trans hP
  have block {j : ι} (hj : j ∈ B) : (insert a B).erase j ∈ blocksThrough a b := by
    refine ⟨?_, Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hj), Finset.mem_insert_self a B⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hj), Finset.card_insert_of_notMem ha,
      hB, Nat.add_sub_cancel]
  obtain ⟨j, hj⟩ : B.Nonempty := Finset.card_pos.mp (hB ▸ hb)
  have whole := h _ (block hj) (∑ j ∈ insert a B, exchanged a j P)
    (MvPolynomial.totalDegree_finsetSum_le fun j _ => deg j)
    ((sum_symmetric ha sym).mono (Finset.erase_subset _ _))
  have split {ρ : Measure (ι → ℝ)} (hρ : isLaw ρ) :
      ∫ p, MvPolynomial.eval p (∑ j ∈ insert a B, exchanged a j P) ∂ρ =
        ∫ p, MvPolynomial.eval p P ∂ρ + ∑ j ∈ B, ∫ p, MvPolynomial.eval p (exchanged a j P) ∂ρ := by
    simp only [map_sum]
    rw [integral_finsetSum _ fun j _ => eval_integrable hρ _,
      Finset.sum_insert ha]
    simp only [eval_exchanged, Equiv.swap_self, Equiv.refl_apply]
  rw [split hμ, split hν, Finset.sum_congr rfl fun j hj =>
    h _ (block hj) _ (deg j) (exchanged_symmetric ha hj sym)] at whole
  exact add_right_cancel whole

end ChangingBlocks
