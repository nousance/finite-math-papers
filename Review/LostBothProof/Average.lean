module

public import Review.LostBothProof.Lift

@[expose] public section

/-!
# Averaging over the group
-/

noncomputable section
open Finset LostOrbits
open scoped Classical Topology Matrix
namespace FiniteMath.LostFold

variable {r : ℕ} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))}

theorem aeval_degree {P : Fin r → MvPolynomial (Fin r) ℝ} (hP : ∀ i, (P i).totalDegree ≤ 1)
    (Q : MvPolynomial (Fin r) ℝ) : (MvPolynomial.aeval P Q).totalDegree ≤ Q.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (algebraMap ℝ (MvPolynomial (Fin r) ℝ) (Q.coeff m)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left (m i) (hP i))).trans ?_
  simp only [mul_one]
  refine le_trans (le_of_eq ?_) (MvPolynomial.le_totalDegree hm)
  exact (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm

/-- f after g. -/
def after (f : MvPolynomial (Fin r) ℝ) (g : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) : MvPolynomial (Fin r) ℝ :=
  MvPolynomial.aeval (fun i => form (Pi.single i 1) g) f

theorem after_eval (f : MvPolynomial (Fin r) ℝ) (g : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) (x : Fin r → ℝ) :
    MvPolynomial.eval x (after f g) = MvPolynomial.eval (g x) f := by
  rw [after, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  change MvPolynomial.eval x _ = _
  rw [eval_form]
  simp [Pi.single_apply]

theorem after_degree (f : MvPolynomial (Fin r) ℝ) (g : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) :
    (after f g).totalDegree ≤ f.totalDegree := by
  refine aeval_degree (fun i => ?_) f
  refine MvPolynomial.totalDegree_finsetSum_le fun b _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

theorem after_deriv (f : MvPolynomial (Fin r) ℝ) (g : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))
    (x : Fin r → ℝ) (b : Fin r) : MvPolynomial.eval x (MvPolynomial.pderiv b (after f g)) =
      ∑ i, g (Pi.single b 1) i * MvPolynomial.eval (g x) (MvPolynomial.pderiv i f) := by
  have h1 := LostRandom.line_deriv (after f g) x (Pi.single b 1) 0
  have h2 := LostRandom.line_deriv f (g x) (g (Pi.single b 1)) 0
  have e : (fun t : ℝ => MvPolynomial.eval (x + t • Pi.single b 1) (after f g)) =
      fun t : ℝ => MvPolynomial.eval (g x + t • g (Pi.single b 1)) f := by
    funext t; rw [after_eval, map_add, map_smul]
  rw [e] at h1
  have := h1.unique h2
  simpa [Pi.single_apply] using this

/-- A polynomial with matching values and derivatives along the orbits gives an invariant one. -/
theorem average [Finite G] {I : Type*} {z : I → Fin r → ℝ} {f : MvPolynomial (Fin r) ℝ} {D : ℕ}
    (df : f.totalDegree ≤ D) (a : I → ℝ) (d : I → Fin r → ℝ)
    (h0 : ∀ i, ∀ g ∈ G, MvPolynomial.eval (g (z i)) f = a i)
    (h1 : ∀ i, ∀ g ∈ G, ∀ b, ∑ l, g (Pi.single b 1) l *
      MvPolynomial.eval (g (z i)) (MvPolynomial.pderiv l f) = d i b) :
    ∃ Q : MvPolynomial (Fin r) ℝ, Q.totalDegree ≤ D ∧ isInvariant G Q ∧
      ∀ i, MvPolynomial.eval (z i) Q = a i ∧
        ∀ b, MvPolynomial.eval (z i) (MvPolynomial.pderiv b Q) = d i b := by
  have := Fintype.ofFinite G
  have k0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Fintype.card G : ℝ)⁻¹ • ∑ g : G, after f g.1, ?_, fun g hg x => ?_, fun i => ⟨?_, fun b => ?_⟩⟩
  · exact (MvPolynomial.totalDegree_smul_le _ _).trans
      (MvPolynomial.totalDegree_finsetSum_le fun g _ => (after_degree f g.1).trans df)
  · rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, map_sum, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun g' => ?_
    rw [after_eval, after_eval]; rfl
  · rw [MvPolynomial.smul_eval, map_sum]
    simp only [after_eval, h0 i _ (Subtype.prop _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ k0, one_mul]
  · rw [Derivation.map_smul, MvPolynomial.smul_eval, map_sum, map_sum]
    simp only [after_deriv, h1 i _ (Subtype.prop _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ k0, one_mul]

/-- Lemma A.6, Part 3: independent values and derivatives at the points y j give independent values
and derivatives at the orbits above them, for invariant polynomials. -/
theorem lift_orbits [Finite G] {k : ℕ} {L : Fin r → List (MvPolynomial (Fin r) ℝ)} (H : Good L k)
    (inv : ∀ i, isInvariant G (full L i)) {J : Type*} [Fintype J] {y : J → Fin r → ℝ}
    {n : ℕ}
    (free : ∀ (a : J → ℝ) (d : J → Fin r → ℝ), ∃ Q : MvPolynomial (Fin r) ℝ, Q.totalDegree ≤ n ∧
      ∀ j, MvPolynomial.eval (y j) Q = a j ∧ ∀ i, MvPolynomial.eval (y j) (MvPolynomial.pderiv i Q) = d j i)
    {x : J → (Fin r → Fin k) → Fin r → ℝ} (inj : ∀ j, Function.Injective (x j))
    (hx : ∀ j σ i, MvPolynomial.eval (x j σ) (full L i) = y j i)
    (jac : ∀ j σ, (jacobian (full L) (x j σ)).det ≠ 0)
    {I : Type*} {z : I → Fin r → ℝ} (above : ∀ i, ∃ j, ∀ l, MvPolynomial.eval (z i) (full L l) = y j l)
    (dis : ∀ i i', ∀ g ∈ G, ∀ g' ∈ G, g (z i) = g' (z i') → i = i' ∧ g = g')
    (a : I → ℝ) (d : I → Fin r → ℝ) :
    ∃ Q : MvPolynomial (Fin r) ℝ, Q.totalDegree ≤ k * n + r * (k-1) ∧ isInvariant G Q ∧
      ∀ i, MvPolynomial.eval (z i) Q = a i ∧
        ∀ b, MvPolynomial.eval (z i) (MvPolynomial.pderiv b Q) = d i b := by
  let V (p : Fin r → ℝ) : ℝ := if h : ∃ i, ∃ g ∈ G, p = g (z i) then a h.choose else 0
  let W (p : Fin r → ℝ) (l : Fin r) : ℝ := if h : ∃ i, ∃ g ∈ G, p = g (z i) then
    ∑ b, h.choose_spec.choose.symm (Pi.single l 1) b * d h.choose b else 0
  have hV (i) (g) (hg : g ∈ G) : V (g (z i)) = a i := by
    have h : ∃ i', ∃ g' ∈ G, g (z i) = g' (z i') := ⟨i, g, hg, rfl⟩
    have e := dis i h.choose g hg h.choose_spec.choose h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2
    simp only [V]
    rw [dite_eq_left h, ← e.1]
  have hW (i) (g) (hg : g ∈ G) (l) : W (g (z i)) l = ∑ b, g.symm (Pi.single l 1) b * d i b := by
    have h : ∃ i', ∃ g' ∈ G, g (z i) = g' (z i') := ⟨i, g, hg, rfl⟩
    have e := dis i h.choose g hg h.choose_spec.choose h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2
    simp only [W]
    rw [dite_eq_left h, ← e.2, ← e.1]
  obtain ⟨f, df, hf⟩ := lift H free inj hx jac (fun j σ => V (x j σ)) fun j σ => W (x j σ)
  have hit (i) (g) (hg : g ∈ G) : ∃ j σ, g (z i) = x j σ := by
    obtain ⟨j, hj⟩ := above i
    refine ⟨j, ?_⟩
    by_contra! no
    have := fibre_card H (ι := Option (Fin r → Fin k)) (x := fun o => o.elim (g (z i)) (x j))
      (y := y j) (by
        rintro (_ | σ) (_ | τ) h
        · rfl
        · exact absurd h (no τ)
        · exact absurd h.symm (no σ)
        · exact congrArg some (inj j h)) (by
        rintro (_ | σ) l
        · exact (inv l g hg (z i)).trans (hj l)
        · exact hx j σ l)
    simp at this
  refine average df a d (fun i g hg => ?_) fun i g hg b => ?_
  · obtain ⟨j, σ, e⟩ := hit i g hg
    rw [e, (hf j σ).1, ← e, hV i g hg]
  · obtain ⟨j, σ, e⟩ := hit i g hg
    simp only [e, (hf j σ).2]
    simp only [← e, hW i g hg]
    have lin : g.symm (g (Pi.single b 1)) =
        ∑ l, g (Pi.single b 1) l • g.symm (Pi.single l (1:ℝ)) := by
      conv_lhs => rw [← Finset.univ_sum_single (g (Pi.single b 1)), map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [LinearEquiv.symm_apply_apply] at lin
    have c (m : Fin r) := congrFun lin m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at c
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, ← c]
    simp [Pi.single_apply]

end FiniteMath.LostFold
