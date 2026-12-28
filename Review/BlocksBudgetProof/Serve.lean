module

public import Review.BlocksBudgetProof.Places
public import Review.BlocksBudgetProof.Fitted

set_option linter.unusedSectionVars false
@[expose] public section

/-! # An estimator for balanced blocks serves random blocks with enough long groups -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

/-- Only the coordinates in the range of g matter, with different sizes. -/
theorem sub_marginal_dep {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {X : J → Type*} [∀ j, Fintype (X j)] {P : ∀ j, X j → ℝ≥0∞} (P1 : ∀ j, ∑ x, P j x = 1)
    {g : I → J} (hg : Function.Injective g) (G : (∀ i, X (g i)) → ℝ≥0∞) :
    ∑ y : ∀ j, X j, (∏ j, P j (y j)) * G (fun i => y (g i)) =
      ∑ z : ∀ i, X (g i), (∏ i, P (g i) (z i)) * G z := by
  let E : I ⊕ {j // j ∉ Set.range g} ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range g))
  let F : ((∀ i, X (g i)) × (∀ u : {j // j ∉ Set.range g}, X u.1)) ≃ ∀ j, X j :=
    (Equiv.sumPiEquivProdPi fun a => X (E a)).symm.trans (Equiv.piCongrLeft X E)
  have F1 (z) (i : I) : F z (g i) = z.1 i := by
    have := Equiv.piCongrLeft_apply_apply X E ((Equiv.sumPiEquivProdPi fun a => X (E a)).symm z) (.inl i)
    exact this
  have F2 (z) (u : {j // j ∉ Set.range g}) : F z u.1 = z.2 u := by
    have := Equiv.piCongrLeft_apply_apply X E ((Equiv.sumPiEquivProdPi fun a => X (E a)).symm z) (.inr u)
    exact this
  have total : ∑ v : ∀ u : {j // j ∉ Set.range g}, X u.1, ∏ u, P u.1 (v u) = 1 := by
    have := Finset.prod_univ_sum (fun u : {j // j ∉ Set.range g} => (univ : Finset (X u.1)))
      fun u x => P u.1 x
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    exact Finset.prod_eq_one fun u _ => P1 u.1
  rw [← Equiv.sum_comp F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e (v) : (∏ j, P j (F (z, v) j)) * G (fun i => F (z, v) (g i)) =
      ((∏ i, P (g i) (z i)) * G z) * ∏ u, P u.1 (v u) := by
    have e1 : (fun i => F (z, v) (g i)) = z := funext fun i => F1 (z, v) i
    rw [e1, ← Equiv.prod_comp E, Fintype.prod_sum_type]
    have a : ∏ i, P (E (.inl i)) (F (z, v) (E (.inl i))) = ∏ i, P (g i) (z i) :=
      Finset.prod_congr rfl fun i _ => congrArg (P (g i)) (F1 (z, v) i)
    have c : ∏ u, P (E (.inr u)) (F (z, v) (E (.inr u))) = ∏ u, P u.1 (v u) :=
      Finset.prod_congr rfl fun u _ => congrArg (P u.1) (F2 (z, v) u)
    rw [a, c]; ring
  rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.mul_sum, total, mul_one]

variable {ι : Type*} [Fintype ι] {b : ℕ}

theorem one_shorten' {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {n n' : ℕ} (h : n ≤ n')
    (σ : Equiv.Perm (Fin n')) (z : Fin n → ι) :
    ∑ x : Fin n' → ι with shorten h σ x = z, one μ x = one μ z := by
  have := one_shorten hμ h σ fun y => if y = z then (1:ℝ) else 0
  simpa [Finset.sum_filter] using this

/-- Groups with the sizes n and the blocks β contain, for every block, one group for every size
of the list l. Then an estimator for the list l gives one for these groups. -/
theorem serve {R : Kind ι} (hR : R = lost ∨ R = pooled) {k : ℕ} {l : Fin k → ℕ}
    {S : DataList ι b l → Measure (ι → ℝ)} (hS : estimatorList R S) {J : Type*} [Fintype J] [DecidableEq J]
    {n : J → ℕ} {β : J → Blk ι b} {g : Blk ι b × Fin k → J} (hg : Function.Injective g)
    (gβ : ∀ B i, β (g (B, i)) = B) (gn : ∀ B i, l i ≤ n (g (B, i))) :
    ∃ U : (∀ j, Fin (n j) → ι) → Measure (ι → ℝ), (∀ y, isLaw (U y)) ∧
      (∀ y y', (∀ j, R (β j).1 (n j) (y j) (y' j)) → U y = U y') ∧
      ∀ μ, isLaw μ → listError U μ ≤ errorList S μ := by
  let Q := ∀ j, Equiv.Perm (Fin (n j))
  let c : ℝ := (Fintype.card Q : ℝ)⁻¹
  have Q0 : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have c0 : 0 ≤ c := by positivity
  have c1 : ∑ _π : Q, c = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_inv_cancel₀ Q0.ne']
  have cc : ∑ _π : Q, ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => c0, c1, ENNReal.ofReal_one]
  let D (π : Q) (y : ∀ j, Fin (n j) → ι) : DataList ι b l :=
    fun B i => shorten (gn B i) (π (g (B, i))) (y (g (B, i)))
  let U (y : ∀ j, Fin (n j) → ι) : Measure (ι → ℝ) := ∑ π : Q, ENNReal.ofReal c • S (D π y)
  refine ⟨U, fun y => ?_, fun y y' h => ?_, fun μ lμ => ?_⟩
  · exact (wasserstein_mean (fun _ => c0) c1 (fun π => hS.1 (D π y)) (hS.1 (D 1 y))).1
  · choose τ hτ using fun j => shorten_alike hR (h j)
    refine (Equiv.sum_comp (Equiv.mulLeft (show Q from τ)) fun π => ENNReal.ofReal c • S (D π y)).symm.trans ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 1
    refine hS.2 _ _ fun B i => ?_
    have := hτ (g (B, i)) (gn B i) (π (g (B, i)))
    rw [gβ] at this
    exact this
  · have each (π : Q) : ∑ y : ∀ j, Fin (n j) → ι,
        ENNReal.ofReal (∏ j, one μ (y j)) * wasserstein (S (D π y)) μ = errorList S μ := by
      have w (y : ∀ j, Fin (n j) → ι) : ENNReal.ofReal (∏ j, one μ (y j)) = ∏ j, ENNReal.ofReal (one μ (y j)) :=
        ENNReal.ofReal_prod_of_nonneg fun j _ => one_nonneg lμ _
      simp only [w]
      have m := sub_marginal_dep (X := fun j => Fin (n j) → ι) (P := fun j x => ENNReal.ofReal (one μ x))
        (fun j => by
          rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => one_nonneg lμ x, one_total lμ, ENNReal.ofReal_one])
        hg fun z => wasserstein (S fun B i => shorten (gn B i) (π (g (B, i))) (z (B, i))) μ
      refine m.trans ?_
      have w' (z : ∀ x : Blk ι b × Fin k, Fin (n (g x)) → ι) :
          ∏ x, ENNReal.ofReal (one μ (z x)) = ENNReal.ofReal (∏ x, one μ (z x)) :=
        (ENNReal.ofReal_prod_of_nonneg fun j _ => one_nonneg lμ _).symm
      simp only [w']
      have f := fiber_list (J := Blk ι b × Fin k)
        (fun x (z : Fin (n (g x)) → ι) => shorten (n := l x.2) (gn x.1 x.2) (π (g x)) z)
        (fun x => one_nonneg lμ) fun d => wasserstein (S ((pairs l).symm d)) μ
      refine f.trans ?_
      rw [← listError_pairs S μ, listError]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 2
      exact Finset.prod_congr rfl fun x _ => by
        refine Eq.trans ?_ (one_shorten' lμ (gn x.1 x.2) (π (g x)) (d x))
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    calc listError U μ ≤ ∑ y : ∀ j, Fin (n j) → ι, ENNReal.ofReal (∏ j, one μ (y j)) *
          ∑ π : Q, ENNReal.ofReal c * wasserstein (S (D π y)) μ :=
          Finset.sum_le_sum fun y _ => mul_le_mul_right
            (wasserstein_mean (fun _ => c0) c1 (fun π => hS.1 (D π y)) lμ).2 _
      _ = ∑ π : Q, ENNReal.ofReal c * ∑ y : ∀ j, Fin (n j) → ι,
          ENNReal.ofReal (∏ j, one μ (y j)) * wasserstein (S (D π y)) μ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun y _ => by ring
      _ = errorList S μ := by
          rw [Finset.sum_congr rfl fun π _ => by rw [each π], ← Finset.sum_mul, cc, one_mul]

end Budget
end ChangingBlocks
