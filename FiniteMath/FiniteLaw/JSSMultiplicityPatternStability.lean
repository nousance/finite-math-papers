module

public import FiniteMath.FiniteLaw.JSSMultiplicityLawStability

@[expose] public section

/-!
# Explicit pattern-resolved nearby-law formula

The canonical first moment is evaluated using the perturbed law for
every individual scalar pattern of the reference law. This avoids a
discontinuous replacement of near-symmetries by exact-symmetry counts.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset Filter Matrix
open scoped Classical

/-- Arbitrary weights give a product for every permutation pattern; no
weight-preserving assumption is imposed on the permutations. -/
theorem permutationPattern_mass_general
    {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I]
    (i₀ : I) (γ : I → Equiv.Perm ι) (v : ι → ℝ) :
    eventMass (fun z : I → ι => ∏ i, v (z i)) (permutationPattern γ) =
      ∑ x, ∏ i, v (γ i x) := by
  let e : ι → I → ι := fun x i => γ i x
  have he : Function.Injective e := by
    intro x y h
    exact (γ i₀).injective (congrFun h i₀)
  unfold eventMass
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro z hz
    apply ite_eq_right
    rintro ⟨x, hx⟩
    exact hz ⟨x, funext fun i => (hx i).symm⟩
  · intro x
    rw [ite_eq_left (show permutationPattern γ (e x) from ⟨x, fun _ => rfl⟩)]

variable {ι : Type} [Fintype ι]
variable {F : Type*} [Field F]

/-- The exact mass of a single proportional block under arbitrary positive
normalized weights, retaining the specified scalar permutations. -/
theorem propLabel_mass_general {G : Finset F} {n k : ℕ}
    (a : ι → F) (ha : Function.Injective a) (v : ι → ℝ)
    (hv : ∀ i, 0 < v i) (hvs : ∑ i, v i = 1)
    (σ : G → Equiv.Perm ι) (hσ : ∀ t x, a (σ t x) = (t:F) * a x)
    (P : PropLabel G n k) :
    JSS.Sparse.mass v (fun X : Matrix (Fin n) (Fin n) ι => rowEvent (.inr P) (X.map a)) =
      (∑ x, v x * ∏ i : P.1.val.erase (anchor P.1), v (σ (P.2 i) x))^n := by
  let γ (i : Fin n) : Equiv.Perm ι :=
    if hi : i ∈ P.1.val.erase (anchor P.1) then σ (P.2 ⟨i, hi⟩) else Equiv.refl ι
  have hγ (i : Fin n) (x : ι) : a (γ i x) = propMultiplier P i * a x := by
    by_cases hi : i ∈ P.1.val.erase (anchor P.1)
    · simpa only [γ, dite_eq_left hi, propMultiplier] using hσ (P.2 ⟨i, hi⟩) x
    · simp only [γ, propMultiplier, dite_eq_right hi, Equiv.refl_apply, one_mul]
  let e : P.1.val ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let f := Function.Embedding.refl (Fin n)
  let B (Y : Matrix P.1.val (Fin n) ι) :=
    ∀ j, permutationPattern (fun i : P.1.val => γ i) (Y.col j)
  have he (X : Matrix (Fin n) (Fin n) ι) :
      rowEvent (.inr P) (X.map a) ↔ B (X.submatrix e f) := by
    change (∀ j, (fun i => a (X i j)) ∈ propSpace P) ↔
      ∀ j, permutationPattern (fun i : P.1.val => γ i) (fun i : P.1.val => X i.val j)
    exact forall_congr' (fun j => Shannon.Counting.prop_column_pattern ha P
      (fun i : P.1.val => γ i) (fun i x => hγ i x) (X.col j))
  have hprod (x : ι) :
      (∏ i : P.1.val, v (γ i x)) =
        v x * ∏ i : P.1.val.erase (anchor P.1), v (σ (P.2 i) x) := by
    rw [← Finset.prod_subtype P.1.val (fun _ => Iff.rfl) (fun i => v (γ i x))]
    rw [← Finset.prod_erase_mul P.1.val (fun i => v (γ i x)) (anchor_mem P.1)]
    have hanchor : γ (anchor P.1) x = x := by simp [γ]
    rw [hanchor, mul_comm]
    congr 1
    rw [Finset.prod_subtype (P.1.val.erase (anchor P.1)) (fun _ => Iff.rfl)
      (fun i => v (γ i x))]
    apply Finset.prod_congr rfl
    intro i _
    simp only [γ, dite_eq_left i.property]
  calc
    _ = JSS.Sparse.mass v (fun X : Matrix (Fin n) (Fin n) ι => B (X.submatrix e f)) := by
      congr 1
      funext X
      exact propext (he X)
    _ = JSS.Sparse.mass v B := JSS.Sparse.mass_submatrix e f hv hvs B
    _ = _ := by
      rw [JSS.Sparse.mass_columns (E := permutationPattern (fun i : P.1.val => γ i))]
      have hcol := permutationPattern_mass_general ⟨anchor P.1, anchor_mem P.1⟩
        (fun i : P.1.val => γ i) v
      simp_rw [hprod] at hcol
      simp only [eventMass] at hcol
      exact congrArg (fun t : ℝ => t^n) hcol

/-- The support set contributes only its cardinality to the sum over all
reference multiplier assignments. -/
theorem pattern_sum_reindex {G : Type*} [Fintype G]
    {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (hI : Fintype.card I = k)
    (v : ι → ℝ) (σ : G → Equiv.Perm ι) (n : ℕ) :
    (∑ g : I → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n) =
      ∑ g : Fin k → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n := by
  let e : I ≃ Fin k := (Fintype.equivFin I).trans (finCongr hI)
  let E := Equiv.arrowCongr e (Equiv.refl G)
  apply Fintype.sum_equiv E
  intro g
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp [E, Equiv.arrowCongr, Function.comp_def]

set_option maxHeartbeats 1000000 in
/-- Every coefficient and every individual pattern mass is explicit. -/
theorem label_first_moment_general {G : Finset F} {n k : ℕ}
    (a : ι → F) (ha : Function.Injective a) (v : ι → ℝ)
    (hv : ∀ i, 0 < v i) (hvs : ∑ i, v i = 1)
    (σ : G → Equiv.Perm ι) (hσ : ∀ t x, a (σ t x) = (t:F) * a x) :
    (∑ l : Label G n k, JSS.Sparse.mass v
      (fun X : Matrix (Fin n) (Fin n) ι => labelEvent l (X.map a))) =
      2 * (n.choose k : ℝ) * (∑ i, if a i = 0 then v i else 0)^(k*n) +
        2 * (n.choose (k+1) : ℝ) *
          ∑ g : Fin k → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n := by
  simp_rw [Shannon.Counting.label_mass_eq_row]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [Fintype.sum_sum_type]
  simp_rw [Shannon.Counting.zeroLabel_mass hv hvs]
  have hprop : (∑ P : PropLabel G n k, JSS.Sparse.mass v
      (fun X : Matrix (Fin n) (Fin n) ι => rowEvent (.inr P) (X.map a))) =
      (n.choose (k+1) : ℝ) *
        ∑ g : Fin k → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n := by
    simp_rw [propLabel_mass_general a ha v hv hvs σ hσ]
    rw [Fintype.sum_sigma]
    have hs (S : PropSupport n k) :
        (∑ g : S.val.erase (anchor S) → G,
          (∑ x, v x * ∏ i, v (σ (g i) x))^n) =
        ∑ g : Fin k → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n :=
      pattern_sum_reindex (I := S.val.erase (anchor S)) k
        (by simp only [Fintype.card_coe, card_erase_anchor]) v σ n
    simp_rw [hs]
    simp only [sum_const, card_univ, card_propSupport, nsmul_eq_mul]
  rw [hprop]
  simp only [sum_const, card_univ, card_zeroLabel, nsmul_eq_mul]
  ring

variable [Nontrivial ι]

/-- The unique permutation implementing a reference scalar symmetry on
the injectively labelled finite alphabet. -/
def reference_permutation (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ)
    (t : Shannon.Counting.lawScalars w a (injective_alphabet_has_nonzero a ha)) :
    Equiv.Perm ι :=
  Classical.choose ((Shannon.Counting.mem_lawScalars
    (injective_alphabet_has_nonzero a ha) t).mp t.property).2

theorem reference_permutation_spec (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ)
    (t : Shannon.Counting.lawScalars w a (injective_alphabet_has_nonzero a ha)) (x : ι) :
    a (reference_permutation a ha w t x) = (t:F) * a x :=
  (Classical.choose_spec ((Shannon.Counting.mem_lawScalars
    (injective_alphabet_has_nonzero a ha) t).mp t.property).2).2 x

/-- An explicit sum of zero-block and all reference proportional-pattern
masses, with both binomial coefficients written out. -/
def reference_pattern_term (a : ι → F) (ha : Function.Injective a)
    (w v : ι → ℝ) (k n : ℕ) : ℝ :=
  2 * (n.choose k : ℝ) * (∑ i, if a i = 0 then v i else 0)^(k*n) +
    2 * (n.choose (k+1) : ℝ) *
      ∑ g : Fin k → Shannon.Counting.lawScalars w a (injective_alphabet_has_nonzero a ha),
        (∑ x, v x * ∏ i, v (reference_permutation a ha w (g i) x))^n

/-- The reference-label first moment has the displayed pattern-resolved
formula even when the new law breaks every nontrivial reference symmetry. -/
theorem reference_first_moment_eq_pattern_term
    (a : ι → F) (ha : Function.Injective a) (w v : ι → ℝ)
    (hv : ∀ i, 0 < v i) (hvs : ∑ i, v i = 1) (k n : ℕ) :
    reference_first_moment a ha w v k n = reference_pattern_term a ha w v k n := by
  change (∑ l : Label (Shannon.Counting.lawScalars w a
      (injective_alphabet_has_nonzero a ha)) n k,
    JSS.Sparse.mass v (fun X : Matrix (Fin n) (Fin n) ι => labelEvent l (X.map a))) = _
  exact label_first_moment_general a ha v hv hvs
    (reference_permutation a ha w) (reference_permutation_spec a ha w)

/-- Within the same symmetry class, the pattern formula collapses exactly
to the original h^k collision term. -/
theorem reference_pattern_term_eq_mainTerm
    (a : ι → F) (ha : Function.Injective a) (w v : ι → ℝ)
    (hv : ∀ i, 0 < v i) (hvs : ∑ i, v i = 1)
    (hsym : ∀ t, Multipliers.IsLawMultiplier w a t ↔ Multipliers.IsLawMultiplier v a t)
    (k n : ℕ) :
    reference_pattern_term a ha w v k n =
      mainTerm n k (symmetryCount v a)
        (∑ i, if a i = 0 then v i else 0) (∑ i, v i^(k+1)) := by
  rw [← reference_first_moment_eq_pattern_term a ha w v hv hvs k n]
  exact reference_first_moment_eq_mainTerm a ha w v hv hvs hsym k n

variable [Algebra ℚ F]

/-- Fully explicit nearby-law asymptotics, allowing broken reference
symmetries. The leading terms are evaluated for the new law, pattern by
pattern. One exponent and threshold work throughout the 1/n neighborhood. -/
theorem multiplicative_local_pattern_stability
    (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → (∑ i, v i = 1) →
        ∀ (d : ℝ), 0 ≤ d → d ≤ γ/(4*n) →
        (∀ i, v i ≤ Real.exp d * w i) →
        (∀ i, w i ≤ Real.exp d * v i) →
        |Exact.tail a v k n - reference_pattern_term a ha w v k n| ≤
          (Exact.base a v k)^n * Real.exp (-(γ/2)*n) ∧
        |Exact.mass a v k n - reference_pattern_term a ha w v k n| ≤
          (Exact.base a v k)^n * Real.exp (-(γ/2)*n) := by
  obtain ⟨γ, hγ, hbound⟩ := multiplicative_local_law_stability a ha w hpos hsum hnu k hk
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hbound] with n hn
  intro v hv hvs d hd hsmall hvw hwv
  have h := hn v hv d hd hsmall hvw hwv
  rwa [reference_first_moment_eq_pattern_term a ha w v hv hvs k n] at h

/-- A version with the reference group and its alphabet permutations
provided explicitly. The target contains only the displayed finite sums. -/
theorem multiplicative_local_explicit_patterns
    (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j)
    (G : Finset F) (hG : ∀ t, t ∈ G ↔ Multipliers.IsLawMultiplier w a t)
    (σ : G → Equiv.Perm ι) (hσ : ∀ t x, a (σ t x) = (t:F) * a x)
    (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → (∑ i, v i = 1) →
        ∀ (d : ℝ), 0 ≤ d → d ≤ γ/(4*n) →
        (∀ i, v i ≤ Real.exp d * w i) →
        (∀ i, w i ≤ Real.exp d * v i) →
        |Exact.tail a v k n -
          (2 * (n.choose k : ℝ) * (∑ i, if a i = 0 then v i else 0)^(k*n) +
            2 * (n.choose (k+1) : ℝ) *
              ∑ g : Fin k → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n)| ≤
          (Exact.base a v k)^n * Real.exp (-(γ/2)*n) ∧
        |Exact.mass a v k n -
          (2 * (n.choose k : ℝ) * (∑ i, if a i = 0 then v i else 0)^(k*n) +
            2 * (n.choose (k+1) : ℝ) *
              ∑ g : Fin k → G, (∑ x, v x * ∏ i, v (σ (g i) x))^n)| ≤
          (Exact.base a v k)^n * Real.exp (-(γ/2)*n) := by
  have hGeq : G = Shannon.Counting.lawScalars w a (injective_alphabet_has_nonzero a ha) := by
    ext t
    exact (hG t).trans (Shannon.Counting.mem_lawScalars
      (injective_alphabet_has_nonzero a ha) t).symm
  subst G
  have hσeq (t : Shannon.Counting.lawScalars w a (injective_alphabet_has_nonzero a ha))
      (x : ι) : σ t x = reference_permutation a ha w t x :=
    ha ((hσ t x).trans (reference_permutation_spec a ha w t x).symm)
  obtain ⟨γ, hγ, hbound⟩ := multiplicative_local_pattern_stability a ha w hpos hsum hnu k hk
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hbound] with n hn
  intro v hv hvs d hd hsmall hvw hwv
  have h := hn v hv hvs d hd hsmall hvw hwv
  simpa only [reference_pattern_term, hσeq] using h

end JSS.Multiplicity
