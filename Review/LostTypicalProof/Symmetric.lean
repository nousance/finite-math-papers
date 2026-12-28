module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Vieta
public import Review.LostTypesProof.Jacobian
public import Review.LostTypesProof.Reports
public import Review.LostTypesProof.Cycle
public import Mathlib.Tactic

@[expose] public section

/-!
# The elementary symmetric functions as coordinates of the types of one block
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace FiniteMath.LostTypical
open LostTypes

variable {b : ℕ}

/-- The values e₁(p), ..., e_b(p). -/
def coords (p : Fin b → ℝ) (i : Fin b) : ℝ :=
  MvPolynomial.eval p (MvPolynomial.esymm (Fin b) ℝ (i+1))

/-- The weight of a monomial in e₁, ..., e_b. -/
def weight (m : Fin b →₀ ℕ) : ℕ := ∑ i, m i * ((i:ℕ)+1)

theorem esymm_homogeneous (k : ℕ) : (MvPolynomial.esymm (Fin b) ℝ k).IsHomogeneous k := by
  unfold MvPolynomial.esymm
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have := MvPolynomial.IsHomogeneous.prod s (fun i => (MvPolynomial.X i : MvPolynomial (Fin b) ℝ))
    (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℝ i
  simpa [(Finset.mem_powersetCard.mp hs).2] using this

theorem word_homogeneous (m : Fin b →₀ ℕ) :
    (∏ i : Fin b, MvPolynomial.esymm (Fin b) ℝ (i+1) ^ m i).IsHomogeneous (weight m) := by
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_
  rw [mul_comm]
  exact (esymm_homogeneous _).pow (m i)

/-- A symmetric polynomial of degree at most n is a polynomial of weight at most n in the
elementary symmetric functions. -/
theorem weighted {P : MvPolynomial (Fin b) ℝ} (sym : P.IsSymmetric) {n : ℕ}
    (hn : P.totalDegree ≤ n) : ∃ Q : MvPolynomial (Fin b) ℝ,
      (∀ m ∈ Q.support, weight m ≤ n) ∧ ∀ p, MvPolynomial.eval p P = MvPolynomial.eval (coords p) Q := by
  obtain ⟨Q, hQ⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℝ b).2 ⟨P, sym⟩
  have hQ' : P = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) *
      ∏ i : Fin b, MvPolynomial.esymm (Fin b) ℝ (i+1) ^ m i := by
    have := congrArg Subtype.val hQ
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at this
    exact this.symm
  let Q' : MvPolynomial (Fin b) ℝ :=
    ∑ m ∈ Q.support with weight m ≤ n, MvPolynomial.monomial m (Q.coeff m)
  have eP : P = ∑ m ∈ Q.support with weight m ≤ n, MvPolynomial.C (Q.coeff m) *
      ∏ i : Fin b, MvPolynomial.esymm (Fin b) ℝ (i+1) ^ m i := by
    have comp (m : Fin b →₀ ℕ) (k : ℕ) : MvPolynomial.homogeneousComponent k
        (MvPolynomial.C (Q.coeff m) * ∏ i : Fin b, MvPolynomial.esymm (Fin b) ℝ (i+1) ^ m i) =
        if weight m = k then MvPolynomial.C (Q.coeff m) *
          ∏ i : Fin b, MvPolynomial.esymm (Fin b) ℝ (i+1) ^ m i else 0 := by
      rw [MvPolynomial.homogeneousComponent_C_mul,
        MvPolynomial.homogeneousComponent_of_mem (word_homogeneous m)]
      by_cases h : weight m = k
      · simp [h]
      · simp [h, Ne.symm h]
    have s : P = ∑ k ∈ range (n+1), MvPolynomial.homogeneousComponent k P := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa using hk)
    rw [s]
    have (k : ℕ) : MvPolynomial.homogeneousComponent k P = ∑ m ∈ Q.support,
        if weight m = k then MvPolynomial.C (Q.coeff m) *
          ∏ i : Fin b, MvPolynomial.esymm (Fin b) ℝ (i+1) ^ m i else 0 := by
      conv_lhs => rw [hQ', map_sum]
      exact Finset.sum_congr rfl fun m _ => comp m k
    simp only [this]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_iff]
  refine ⟨Q', fun m hm => ?_, fun p => ?_⟩
  · have := MvPolynomial.support_sum hm
    simp only [Finset.mem_biUnion, Finset.mem_filter] at this
    obtain ⟨m', ⟨_, h⟩, hm'⟩ := this
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
    rwa [this]
  · conv_lhs => rw [eP]
    simp only [Q', map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl

theorem mem_top (σ : Equiv.Perm (Fin b)) : σ ∈ (⊤ : Subgroup (Equiv.Perm (Fin b))) := trivial

/-- What reports of size n show is a polynomial of weight at most n in the coordinates. -/
theorem shown_coords {n : ℕ} {f : C(Types (⊤ : Subgroup (Equiv.Perm (Fin b))), ℝ)}
    (hf : f ∈ shown ⊤ n) : ∃ Q : MvPolynomial (Fin b) ℝ, (∀ m ∈ Q.support, weight m ≤ n) ∧
      ∀ p, f (typeOf ⊤ p) = MvPolynomial.eval (coords p.1) Q := by
  obtain ⟨P, dP, iP, eP⟩ := hf
  obtain ⟨Q, hQ, e⟩ := weighted (P := P) (fun σ => iP σ trivial) dP
  exact ⟨Q, hQ, fun p => by rw [eP, e]⟩

/-- Polynomials of weight at most n in the coordinates are shown. -/
theorem coords_shown {n : ℕ} (Q : MvPolynomial (Fin b) ℝ) (hQ : ∀ m ∈ Q.support, weight m ≤ n) :
    ∃ f ∈ shown (⊤ : Subgroup (Equiv.Perm (Fin b))) n,
      ∀ p, f (typeOf ⊤ p) = MvPolynomial.eval (coords p.1) Q := by
  let P : MvPolynomial (Fin b) ℝ := MvPolynomial.aeval
    (fun i : Fin b => MvPolynomial.esymm (Fin b) ℝ (i+1)) Q
  have dP : P.totalDegree ≤ n := by
    simp only [P, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
    exact (word_homogeneous m).totalDegree_le.trans (hQ m hm)
  have inv : ∀ σ ∈ (⊤ : Subgroup (Equiv.Perm (Fin b))), MvPolynomial.rename σ P = P := by
    intro σ _
    simp only [P]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext i
    exact MvPolynomial.esymm_isSymmetric (Fin b) ℝ _ σ
  obtain ⟨f, hf, ef⟩ := poly_shown ⊤ P inv
  refine ⟨f, (shown_report ⊤).mono dP hf, fun p => ?_⟩
  rw [ef]
  simp only [P]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

/-- The product of T + p_i in terms of the coordinates. -/
theorem product (p : Fin b → ℝ) (T : ℝ) :
    ∏ i, (T + p i) = T ^ b + ∑ i : Fin b, coords p i * T ^ (b - (i+1)) := by
  have h := congrArg (fun q => (Polynomial.map (MvPolynomial.eval p) q).eval T)
    (MvPolynomial.prod_C_add_X_eq_sum_esymm ℝ (Fin b))
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    MvPolynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Fintype.card_fin, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow] at h
  rw [h, Finset.sum_range_succ', Finset.sum_range]
  simp [coords, MvPolynomial.esymm_zero, add_comm]

/-- The coordinates determine the type. -/
theorem coords_inj {p q : Simplex (Fin b)} (h : coords p.1 = coords q.1) :
    typeOf ⊤ p = typeOf ⊤ q := by
  by_contra ne
  obtain ⟨P, iP, nP⟩ := invariant_separates ⊤ p.1 q.1
    fun ⟨σ, hσ, h⟩ => ne (Quotient.sound ⟨σ, hσ, h⟩)
  obtain ⟨Q, _, e⟩ := weighted (P := P) (fun σ => iP σ trivial) le_rfl
  exact nP (by rw [e, e, h])

end FiniteMath.LostTypical
