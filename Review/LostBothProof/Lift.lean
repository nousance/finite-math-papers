module

public import Review.LostFoldProof.Fold

@[expose] public section

/-!
# Lifting values and first derivatives through the folding map
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostFold

variable {r k : ℕ} {L : Fin r → List (MvPolynomial (Fin r) ℝ)}

abbrev full (L : Fin r → List (MvPolynomial (Fin r) ℝ)) (i : Fin r) : MvPolynomial (Fin r) ℝ := (L i).prod

theorem comp_eval (Q : MvPolynomial (Fin r) ℝ) (x : Fin r → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval (full L) Q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (full L i)) Q := by
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem full_degree (H : Good L k) (i : Fin r) : (full L i).totalDegree ≤ k := by
  have : ∀ (l : List (MvPolynomial (Fin r) ℝ)), (∀ x ∈ l, x.totalDegree ≤ 1) →
      l.prod.totalDegree ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      have h1 := MvPolynomial.totalDegree_mul x l.prod
      have h2 := h x (by simp)
      have h3 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.prod_cons, List.length_cons]
      omega
  exact (this _ (H.lin i)).trans (H.len i).le

theorem comp_degree (H : Good L k) (Q : MvPolynomial (Fin r) ℝ) :
    (MvPolynomial.aeval (full L) Q).totalDegree ≤ k * Q.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (algebraMap ℝ (MvPolynomial (Fin r) ℝ) (Q.coeff m)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left (m i) (full_degree H i))).trans ?_
  rw [← Finset.sum_mul, mul_comm]
  refine Nat.mul_le_mul_left k (le_trans (le_of_eq ?_) (MvPolynomial.le_totalDegree hm))
  exact (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm

theorem chain (Q : MvPolynomial (Fin r) ℝ) (x : Fin r → ℝ) (b : Fin r) :
    MvPolynomial.eval x (MvPolynomial.pderiv b (MvPolynomial.aeval (full L) Q)) =
      ∑ i, MvPolynomial.eval (fun i => MvPolynomial.eval x (full L i)) (MvPolynomial.pderiv i Q) *
        jacobian (full L) x i b := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, map_add, hp, comp_eval, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, MvPolynomial.eval_X]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j]
      · simp [jacobian]
      · intro i _ ne
        rw [MvPolynomial.pderiv_X_of_ne ne.symm]; simp
      · simp

/-- Lemma A.6, Part 1: the coefficients are unique. -/
theorem unique (H : Good L k) {U : Set (Fin r → ℝ)} (hU : IsOpen U) (ne : U.Nonempty)
    (sol : ∀ y ∈ U, ∃ x : (Fin r → Fin k) → Fin r → ℝ, Function.Injective x ∧
      ∀ σ i, MvPolynomial.eval (x σ) (full L i) = y i)
    (c : (Fin r → Fin k) → MvPolynomial (Fin r) ℝ)
    (h : ∑ a, piece L a * MvPolynomial.aeval (full L) (c a) = 0) : c = 0 := by
  funext a
  obtain ⟨u, hu⟩ := ne
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp hU u hu
  refine MvPolynomial.funext_set (fun i => Metric.ball (u i) ε)
    (fun i => by rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith)) fun y hy => ?_
  have yU : y ∈ U := hε (by rw [ball_pi u ε0]; exact hy)
  obtain ⟨x, inj, hx⟩ := sol y yU
  have : table (k := k) L x *ᵥ (fun a => MvPolynomial.eval y (c a)) = 0 := funext fun l => by
    have := congrArg (MvPolynomial.eval (x l)) h
    rw [expand_eval c (x l) y (hx l), map_zero] at this
    exact this
  have z : (fun a => MvPolynomial.eval y (c a)) = 0 := by
    by_contra n
    exact (table_unit H inj hx).ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, n, this⟩)
  simpa using congrFun z a

/-- Lemma A.6, Part 3, before averaging: values and first derivatives at all points above finitely
many points can be prescribed. -/
theorem lift (H : Good L k) {J : Type*} [Fintype J] {y : J → Fin r → ℝ} {n : ℕ}
    (free : ∀ (a : J → ℝ) (d : J → Fin r → ℝ), ∃ Q : MvPolynomial (Fin r) ℝ, Q.totalDegree ≤ n ∧
      ∀ j, MvPolynomial.eval (y j) Q = a j ∧ ∀ i, MvPolynomial.eval (y j) (MvPolynomial.pderiv i Q) = d j i)
    {x : J → (Fin r → Fin k) → Fin r → ℝ} (inj : ∀ j, Function.Injective (x j))
    (hx : ∀ j σ i, MvPolynomial.eval (x j σ) (full L i) = y j i)
    (jac : ∀ j σ, (jacobian (full L) (x j σ)).det ≠ 0)
    (v : J → (Fin r → Fin k) → ℝ) (δ : J → (Fin r → Fin k) → Fin r → ℝ) :
    ∃ f : MvPolynomial (Fin r) ℝ, f.totalDegree ≤ k * n + r * (k-1) ∧
      ∀ j σ, MvPolynomial.eval (x j σ) f = v j σ ∧
        ∀ b, MvPolynomial.eval (x j σ) (MvPolynomial.pderiv b f) = δ j σ b := by
  let B (j : J) := table (k := k) L (x j)
  have uB (j) : IsUnit (B j).det := table_unit H (inj j) (hx j)
  let q (j : J) : (Fin r → Fin k) → ℝ := (B j)⁻¹ *ᵥ v j
  let R (j : J) (σ : Fin r → Fin k) (b : Fin r) : ℝ :=
    δ j σ b - ∑ a, MvPolynomial.eval (x j σ) (MvPolynomial.pderiv b (piece L a)) * q j a
  let S (j : J) : Matrix (Fin r → Fin k) (Fin r) ℝ := fun σ => R j σ ᵥ* (jacobian (full L) (x j σ))⁻¹
  let g (j : J) : Matrix (Fin r → Fin k) (Fin r) ℝ := (B j)⁻¹ * S j
  choose Q dQ hQ using fun a : Fin r → Fin k => free (fun j => q j a) fun j i => g j a i
  have yx (j σ) : (fun i => MvPolynomial.eval (x j σ) (full L i)) = y j := funext (hx j σ)
  refine ⟨∑ a, piece L a * MvPolynomial.aeval (full L) (Q a), ?_, fun j σ => ⟨?_, fun b => ?_⟩⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    have h1 := MvPolynomial.totalDegree_mul (piece L a) (MvPolynomial.aeval (full L) (Q a))
    have h2 := piece_degree H a
    have h3 := (comp_degree H (Q a)).trans (Nat.mul_le_mul_left k (dQ a))
    have h4 : ∑ i, (a i : ℕ) ≤ r * (k-1) := by
      refine (Finset.sum_le_card_nsmul univ (fun i => (a i : ℕ)) (k-1) fun i _ => ?_).trans (by simp)
      have := (a i).2
      omega
    omega
  · rw [expand_eval Q (x j σ) (y j) (hx j σ)]
    simp only [(hQ _ j).1]
    have : B j *ᵥ q j = v j := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (uB j), Matrix.one_mulVec]
    exact congrFun this σ
  · have h1 : B j * g j = S j := by
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ (uB j)]
    have h2 : (fun i => ∑ a, B j σ a * g j a i) = S j σ := funext fun i => by
      rw [← h1, Matrix.mul_apply]
    have h3 : S j σ ᵥ* jacobian (full L) (x j σ) = R j σ := by
      simp only [S]
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (jac j σ)),
        Matrix.vecMul_one]
    simp only [map_sum, MvPolynomial.pderiv_mul, map_add, map_mul, chain, comp_eval, yx, (hQ _ j).1,
      (hQ _ j).2, Finset.sum_add_distrib]
    have h4 : ∑ a, MvPolynomial.eval (x j σ) (piece L a) *
        ∑ i, g j a i * jacobian (full L) (x j σ) i b = R j σ b := by
      rw [← h3, ← h2]
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
        simp only [B, table]; ring
    rw [h4]
    simp only [R]
    ring

end FiniteMath.LostFold
