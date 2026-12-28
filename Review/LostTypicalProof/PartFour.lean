module

public import Review.LostTypicalProof.Jets
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Part 4 of Theorem 6.1
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

variable {r h : ℕ}

theorem hasDerivAt_eval (Q : MvPolynomial (Fin r) ℝ) (x : Fin r → ℝ) (i : Fin r) (s : ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (Function.update x i s) Q)
      (MvPolynomial.eval (Function.update x i s) (MvPolynomial.pderiv i Q)) s := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s : ℝ => Function.update x i s j)
        (MvPolynomial.eval (Function.update x i s) (MvPolynomial.pderiv i (MvPolynomial.X j))) s := by
      by_cases k : j = i
      · subst k
        simpa using hasDerivAt_id' s
      · rw [MvPolynomial.pderiv_X_of_ne k]
        simpa [Function.update_of_ne k] using hasDerivAt_const s (x j)
    have := hp.fun_mul hj
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval_add]
    convert this using 1

/-- Some type has other coordinates than finitely many given ones. -/
theorem exists_other (hr : 1 ≤ r) (x : Fin h → Fin r → ℝ) :
    ∃ z : Simplex (Fin (r+1)), ∀ i, place z.1 ≠ x i := by
  let o : Fin r := ⟨0, hr⟩
  let y₀ := place (ladder r).1
  let y (t : ℝ) : Fin r → ℝ := Function.update y₀ o t
  have cy : Continuous y := by
    refine continuous_pi fun i => ?_
    by_cases k : i = o
    · subst k; simp only [y, Function.update_self]; fun_prop
    · simp only [y, Function.update_of_ne k]; fun_prop
  have y0 : y (y₀ o) = y₀ := by simp [y]
  have near : ∀ᶠ t in 𝓝 (y₀ o), ∃ q : Simplex (Fin (r+1)), place q.1 = y t :=
    (cy.tendsto _).eventually (by rw [y0]; exact place_nearby _ (ladder_inj r) (ladder_pos r))
  have av : ∀ᶠ t in 𝓝[≠] (y₀ o), ∀ i, t ≠ x i o := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases k : y₀ o = x i o
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rwa [← k]
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds k)
  obtain ⟨t, ⟨z, hz⟩, ht⟩ := ((near.filter_mono nhdsWithin_le_nhds).and av).exists
  refine ⟨z, fun i k => ht i ?_⟩
  rw [← k, hz]
  simp [y]

/-- Interior types that are rigid for weight n need more than n trials. -/
theorem rigid_lower (hr : 1 ≤ r) {n : ℕ} (p : Fin h → Simplex (Fin (r+1))) {w : Fin h → ℝ}
    (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
    (int : ∀ j, Function.Injective (p j).1 ∧ ∀ i, 0 < (p j).1 i)
    (H : rigid n fun j => place (p j).1) : ¬ identifies ⊤ n (blend ⊤ p w) := by
  obtain ⟨z, hz⟩ := exists_other hr fun j => place (p j).1
  refine lower p hw tw Set.univ (fun _ => trivial) ?_ (z := z) trivial hz
  rintro g ⟨Q, hQ, eQ⟩ h1 h2 q _
  have : Q = 0 := by
    refine H Q hQ (fun j => by rw [← eQ]; exact h2 j) fun j i => ?_
    let x := place (p j).1
    have d := hasDerivAt_eval Q x i (x i)
    rw [Function.update_eq_self] at d
    refine IsLocalMin.hasDerivAt_eq_zero ?_ d
    have c : Continuous fun s : ℝ => Function.update x i s := continuous_const.update i continuous_id
    have near := c.tendsto (x i)
    rw [Function.update_eq_self] at near
    filter_upwards [near.eventually (place_nearby (p j) (int j).1 (int j).2)] with s ⟨q, hq⟩
    rw [Function.update_eq_self, ← eQ, ← eQ, h2 j, ← hq]
    exact h1 q trivial
  rw [eQ, this, map_zero]

/-- In a space of functions of dimension at most h some h points detect every function. -/
theorem detect {X : Type*} [Nonempty X] (h : ℕ) : ∀ (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V],
    Module.finrank ℝ V ≤ h → ∃ x : Fin h → X, ∀ f ∈ V, (∀ j, f (x j) = 0) → f = 0 := by
  induction h with
  | zero =>
    intro V _ hV
    have := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hV)
    exact ⟨Fin.elim0, fun f hf _ => by rw [this] at hf; exact (Submodule.mem_bot ℝ).mp hf⟩
  | succ h ih =>
    intro V _ hV
    by_cases k : V = ⊥
    · exact ⟨fun _ => Classical.arbitrary X, fun f hf _ => by
        rw [k] at hf; exact (Submodule.mem_bot ℝ).mp hf⟩
    · obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
      obtain ⟨a, ha⟩ := Function.ne_iff.mp f0
      let W : Submodule ℝ (X → ℝ) := V ⊓ LinearMap.ker (LinearMap.proj a : (X → ℝ) →ₗ[ℝ] ℝ)
      have lt : W < V := lt_of_le_of_ne inf_le_left fun e => by
        rw [← e] at hf
        exact ha (LinearMap.mem_ker.mp hf.2)
      have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le inf_le_left
      obtain ⟨x, hx⟩ := ih W (by have := Submodule.finrank_lt_finrank_of_lt lt; omega)
      refine ⟨Fin.cons a x, fun g hg h0 => hx g ⟨hg, ?_⟩ fun j => ?_⟩
      · exact LinearMap.mem_ker.mpr (by simpa using h0 0)
      · simpa using h0 j.succ

/-- The number of monomials of weight at most n in e₂, ..., e_b. -/
def monomials (r n : ℕ) : ℕ := Nat.card {k : Fin r → ℕ // ∑ i : Fin r, ((i:ℕ)+2) * k i ≤ n}

theorem words_card (r n : ℕ) : Fintype.card (Words r n) = monomials r n := by
  rw [monomials, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Finsupp.equivFunOnFinite).subtypeEquiv fun m => ?_)
  simp [mul_comm]

theorem low_range (r n : ℕ) : low r n = LinearMap.range
    (Fintype.linearCombination ℝ fun m : Words r n => fun e : Fin r → ℝ =>
      MvPolynomial.eval e (MvPolynomial.monomial m.1 (1:ℝ))) := by
  ext f
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨Q, hQ, eQ⟩
    refine ⟨fun m => Q.coeff m.1, funext fun e => ?_⟩
    rw [eQ, Fintype.linearCombination_apply, Finset.sum_apply]
    conv_rhs => rw [word_sum (n := n) hQ, map_sum]
    exact Finset.sum_congr rfl fun m _ => (MvPolynomial.smul_eval _ _ _).symm
  · rintro ⟨c, rfl⟩
    rw [Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ⟨MvPolynomial.monomial m.1 1,
      fun m' hm' => ?_, fun e => rfl⟩
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')]
    exact m.2

theorem low_finrank (r n : ℕ) : FiniteDimensional ℝ (low r n) ∧
    Module.finrank ℝ (low r n) ≤ monomials r n := by
  rw [low_range]
  refine ⟨inferInstance, ?_⟩
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [Module.finrank_fintype_fun_eq_card, words_card]

theorem pderiv_low {n : ℕ} {Q : MvPolynomial (Fin r) ℝ} (hQ : weighs n Q) (i : Fin r) :
    (fun e => MvPolynomial.eval e (MvPolynomial.pderiv i Q)) ∈ low r (n-2) := by
  refine ⟨MvPolynomial.pderiv i Q, fun m hm => ?_, fun e => rfl⟩
  have c : (MvPolynomial.pderiv i Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at c
  have := hQ _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul c))
  have e : ∑ j : Fin r, (m + Finsupp.single i 1 : Fin r →₀ ℕ) j * ((j:ℕ)+2) = mass m + ((i:ℕ)+2) := by
    simp [mass, add_mul, Finset.sum_add_distrib, Finsupp.single_apply]
  omega

/-- The count of conditions gives a rigid choice of points. -/
theorem count_rigid (hh : 1 ≤ h) {n : ℕ} (hn : monomials r (n-2) ≤ h) :
    ∃ z : Fin h → Fin r → ℝ, rigid n z := by
  have := (low_finrank r (n-2)).1
  obtain ⟨z, hz⟩ := detect h (low r (n-2)) ((low_finrank r (n-2)).2.trans hn)
  refine ⟨z, fun Q hQ h1 h2 => ?_⟩
  have d (i : Fin r) : MvPolynomial.pderiv i Q = 0 := by
    have := hz _ (pderiv_low hQ i) fun j => h2 j i
    exact MvPolynomial.funext fun e => by rw [map_zero]; exact congrFun this e
  have c : Q = MvPolynomial.C (Q.coeff 0) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with k
    · rw [k]
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! H
        exact k (Finsupp.ext fun i => H i)
      have := congrArg (fun P => P.coeff (m - Finsupp.single i 1)) (d i)
      simp only [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
        Pi.zero_apply] at this
      rw [tsub_add_cancel_of_le (by
        rw [Finsupp.single_le_iff]; omega)] at this
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (by positivity)
  have := h1 ⟨0, hh⟩
  rw [c, MvPolynomial.eval_C] at this
  rw [c, this, map_zero]

end FiniteMath.LostTypical
