module

public import Review.SymmCountMixingProof.Mixing

@[expose] public section

/-! # Prime-power collision mixing -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

/-- The algebra of one step of the double induction. -/
theorem step_algebra (T θ X M r v v' A B H' Hm h h' : ℝ) (hT : 1 ≤ T)
    (hX : X = 8*M + 8*T) (hvv : v' ≤ v) (hA : 0 ≤ A) (hBA : 2*B = A)
    (d : v - h ≤ θ*v/2 + r*X + A*v) (d' : v' - h' ≤ θ*v'/2 + (r-1)*X + B*v')
    (hm : (1-θ/2)*(v - v') - 8*M ≤ Hm) (one : Hm + h' ≤ h + T*(H' - h + 8)) :
    v - H' ≤ θ*v/2 + r*X + A*v*(1 - 1/T/2) := by
  have hT0 : 0 < T := by linarith
  have e1 : T * (v - H') ≤ T * (θ*v/2 + r*X + A*v*(1 - 1/T/2)) := by
    have e2 : T * (θ*v/2 + r*X + A*v*(1 - 1/T/2)) = T*θ*v/2 + T*r*X + T*A*v - A*v/2 := by
      field_simp
      ring
    rw [e2]
    have q1 := mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ T - 1)
    have q2 : B*v' ≤ A*v/2 := by
      have : B = A/2 := by linarith
      rw [this]; nlinarith
    subst hX
    nlinarith
  exact le_of_mul_le_mul_left e1 hT0

variable {p : ℕ} [Fact p.Prime]

theorem multiples_zero {G : Type} [AddCommGroup G] [Fintype G] :
    (Nat.card (multiples G p 0) : ℝ) = Fintype.card G := by
  have : multiples G p 0 = ⊤ := by
    rw [eq_top_iff]; intro x _; exact ⟨x, by simp⟩
  rw [this, AddSubgroup.card_top, Nat.card_eq_fintype_card]

theorem multiples_top {G : Type} [AddCommGroup G] [Fintype G] (k : ℕ) (hk : ∀ x : G, p^k • x = 0) :
    Real.logb 2 (Nat.card (multiples G p k)) = 0 := by
  have : multiples G p k = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; exact hk x
  rw [this]; simp

/-- The double induction over layers and doublings. -/
theorem layered (θ : ℝ) (h0 : 0 < θ) (G : Type) [AddCommGroup G] [Fintype G] (μ : G → ℝ) (hμ : IsLaw μ)
    (k j : ℕ) (hk : ∀ x : G, p^k • x = 0)
    (hl : ∀ i m, 2^j ≤ m →
        (1-θ/2) * (Real.logb 2 (Nat.card (multiples G p i)) -
          Real.logb 2 (Nat.card (multiples G p (i+1)))) - 8 * (2:ℝ)^j ≤
        entropy (image' (QuotientAddGroup.mk' (multiples G p (i+1)))
          (image' (nsmulAddMonoidHom (p^i)) (sumLaw μ m)))) (a : ℕ) :
    ∀ r i, i + r = k → Real.logb 2 (Nat.card (multiples G p i)) -
      entropy (image' (nsmulAddMonoidHom (p^i)) (sumLaw μ (2^a*2^j))) ≤
      θ * Real.logb 2 (Nat.card (multiples G p i)) / 2 + r * (8*(2:ℝ)^j + 8*layerConstant p) +
        2^r * (1 - 1/layerConstant p/2)^a * Real.logb 2 (Nat.card (multiples G p i)) := by
  have hT : 1 ≤ layerConstant p := by
    unfold layerConstant; have : (0:ℝ) ≤ p := Nat.cast_nonneg p; linarith
  have hlm : 0 ≤ 1 - 1/layerConstant p/2 := by
    have : 1/layerConstant p ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
    linarith
  have v0 : ∀ i, 0 ≤ Real.logb 2 (Nat.card (multiples G p i)) := fun i =>
    Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.card_pos)
  have law : ∀ i m, IsLaw (image' (nsmulAddMonoidHom (p^i)) (sumLaw μ m)) := fun i m =>
    (hμ.sumLaw m).image' _
  have bot : ∀ a, Real.logb 2 (Nat.card (multiples G p k)) -
      entropy (image' (nsmulAddMonoidHom (p^k)) (sumLaw μ (2^a*2^j))) ≤ 0 := fun a => by
    rw [multiples_top k hk]; have := entropy_nonneg (law k (2^a*2^j)); linarith
  induction a with
  | zero =>
    intro r i _
    have h1 := entropy_nonneg (law i (2^0*2^j))
    have h2 := v0 i
    have h3 : (1:ℝ) ≤ 2^r := one_le_pow₀ one_le_two
    have h4 : (0:ℝ) ≤ r * (8*(2:ℝ)^j + 8*layerConstant p) := by positivity
    have h5 : 0 ≤ θ * Real.logb 2 (Nat.card (multiples G p i)) / 2 := by positivity
    rw [pow_zero (1 - 1/layerConstant p/2), mul_one]
    have h6 := le_mul_of_one_le_left h2 h3
    refine (sub_le_self _ h1).trans ?_
    linarith
  | succ a ih =>
    intro r i hi
    cases r with
    | zero =>
      obtain rfl : i = k := by omega
      refine (bot (a+1)).trans ?_
      rw [multiples_top i hk]; simp
    | succ r =>
      have d := ih (r+1) i hi
      have d' := ih r (i+1) (by omega)
      have hm := hl i (2^a*2^j) (Nat.le_mul_of_pos_left _ (by positivity))
      set S := image' (nsmulAddMonoidHom (p^i)) (sumLaw μ (2^a*2^j)) with hS
      have one := one_convolution_entropy p (multiples G p (i+1)) S (law i _) (by
        intro x hx
        by_contra hcon
        refine hx ?_
        rw [hS]
        unfold image'
        refine sum_eq_zero fun y hy => ?_
        refine absurd ⟨y, ?_⟩ hcon
        rw [← (mem_filter.1 hy).2]
        simp only [nsmulAddMonoidHom_apply, pow_succ', mul_smul])
      have e1 : image' (nsmulAddMonoidHom p) S =
          image' (nsmulAddMonoidHom (p^(i+1))) (sumLaw μ (2^a*2^j)) := by
        rw [hS, image'_comp]
        congr 1
        ext x; simp only [AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply, pow_succ', mul_smul]
      have e2 : conv S S = image' (nsmulAddMonoidHom (p^i)) (sumLaw μ (2^(a+1)*2^j)) := by
        rw [hS, ← image'_conv, ← sumLaw_add]; congr 2; ring
      rw [e1, e2] at one
      have hvv : Real.logb 2 (Nat.card (multiples G p (i+1))) ≤
          Real.logb 2 (Nat.card (multiples G p i)) := by
        refine Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast Nat.card_pos) ?_
        exact_mod_cast Nat.card_le_card_of_injective _
          (AddSubgroup.inclusion_injective (multiples_succ_le (G := G) p i))
      have := step_algebra (layerConstant p) θ _ ((2:ℝ)^j) ((r+1:ℕ):ℝ) _ _
        (2^(r+1) * (1 - 1/layerConstant p/2)^a) (2^r * (1 - 1/layerConstant p/2)^a) _ _ _ _ hT rfl
        hvv (by positivity) (by ring) d (by
          refine d'.trans (le_of_eq ?_); push_cast; ring) hm one
      refine this.trans (le_of_eq ?_)
      rw [pow_succ (1 - 1/layerConstant p/2) a]; ring

/-- Prime-power collision mixing. For fixed `p` and `θ` one number of summands, a power of two
at most `(2K)^c p^(ck)`, works for every group of exponent dividing `p^k`. -/
theorem mixing (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ c : ℕ, ∀ K : ℝ, 1 ≤ K → ∀ k : ℕ, ∃ n : ℕ, (2:ℝ)^n ≤ (2*K)^c * (p:ℝ)^(c*k) ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (μ : G → ℝ), (∀ x : G, p^k • x = 0) →
        IsLaw μ → SpreadMod p K μ →
        (1-θ) * Real.logb 2 (Fintype.card G) - k * (2*K)^c ≤ entropy (sumLaw μ (2^n)) := by
  obtain ⟨c₀, hc⟩ := layers (p := p) C hFR (θ/2) (by linarith) (by linarith)
  have hT : 1 ≤ layerConstant p := by
    unfold layerConstant; have : (0:ℝ) ≤ p := Nat.cast_nonneg p; linarith
  set lam := 1 - 1/layerConstant p/2 with hlam
  have l0 : 0 ≤ lam := by
    have : 1/layerConstant p ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
    rw [hlam]; linarith
  have l1 : lam < 1 := by
    have : 0 < 1/layerConstant p := by positivity
    rw [hlam]; linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) l1
  obtain ⟨u, u1, -⟩ := near_pow (2/θ) (by rw [le_div_iff₀ h0]; linarith)
  obtain ⟨w, w1, -⟩ := near_pow (8*layerConstant p) (by linarith)
  obtain ⟨e, he⟩ : ∃ e, e = N*u + u*c₀ + 4 + w := ⟨_, rfl⟩
  refine ⟨c₀ + e + N, fun K hK k => ?_⟩
  obtain ⟨j, hj, hl⟩ := hc K hK
  have hK2 : 2 ≤ 2*K := by linarith
  have hj' : (2:ℝ)^j ≤ (2*K)^(c₀ + u*c₀) := by
    calc (2:ℝ)^j ≤ (2*K/(θ/2))^c₀ := hj
      _ = (2*K)^c₀ * (2/θ)^c₀ := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ (2*K)^c₀ * ((2:ℝ)^u)^c₀ := by gcongr
      _ ≤ (2*K)^c₀ * ((2*K)^u)^c₀ := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨N*(k+u) + j, ?_, fun G _ _ μ hk hμ hsp => ?_⟩
  · calc (2:ℝ)^(N*(k+u)+j) = (2:ℝ)^(N*u) * (2:ℝ)^j * (2:ℝ)^(N*k) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (2*K)^(N*u) * (2*K)^(c₀ + u*c₀) * (p:ℝ)^(N*k) := by gcongr
      _ = (2*K)^(N*u + (c₀ + u*c₀)) * (p:ℝ)^(N*k) := by rw [← pow_add]
      _ ≤ _ := by
          refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by rw [he]; omega))
            (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right k (by omega)))
            (by positivity) (by positivity)
  · have main := layered θ h0 G μ hμ k j hk (hl G μ hμ hsp) (N*(k+u)) k 0 (by omega)
    rw [multiples_zero, ← hlam] at main
    have e1 : image' (nsmulAddMonoidHom (p^0)) (sumLaw μ (2^(N*(k+u))*2^j)) =
        sumLaw μ (2^(N*(k+u)+j)) := by
      rw [← pow_add]
      funext z
      simp only [image'_apply, nsmulAddMonoidHom_apply, pow_zero, one_smul, mul_ite, mul_one,
        mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [e1] at main
    have v0 : 0 ≤ Real.logb 2 (Fintype.card G) := by
      refine Real.logb_nonneg one_lt_two ?_
      exact_mod_cast Fintype.card_pos
    have small : (2:ℝ)^k * lam^(N*(k+u)) ≤ θ/2 := by
      calc (2:ℝ)^k * lam^(N*(k+u)) ≤ (2:ℝ)^k * (1/2)^(k+u) := by
            rw [pow_mul]; gcongr
        _ = 1/(2:ℝ)^u := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num; rw [one_div, inv_pow]
        _ ≤ θ/2 := by
            rw [div_le_iff₀ (by positivity)]
            rw [div_le_iff₀ h0] at u1; linarith
    have hX : 8*(2:ℝ)^j + 8*layerConstant p ≤ (2*K)^(c₀+e+N) := by
      have g1 : (8:ℝ)*(2:ℝ)^j ≤ (2*K)^(c₀ + u*c₀ + 3) := by
        rw [pow_add _ _ 3, mul_comm]
        refine mul_le_mul hj' ?_ (by norm_num) (by positivity)
        calc (8:ℝ) = 2^3 := by norm_num
          _ ≤ _ := by gcongr
      have g2 : 8*layerConstant p ≤ (2*K)^w := w1.trans (by gcongr)
      have g3 : (2*K)^(c₀ + u*c₀ + 3) ≤ (2*K)^(c₀ + u*c₀ + 3 + w) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have g4 : (2*K)^w ≤ (2*K)^(c₀ + u*c₀ + 3 + w) := pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ 2 * (2*K)^(c₀ + u*c₀ + 3 + w) := by linarith
        _ ≤ (2*K) * (2*K)^(c₀ + u*c₀ + 3 + w) := by gcongr
        _ = (2*K)^(c₀ + u*c₀ + 3 + w + 1) := by rw [pow_succ]; ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    have kX : (k:ℝ) * (8*(2:ℝ)^j + 8*layerConstant p) ≤ k * (2*K)^(c₀+e+N) := by gcongr
    have := mul_le_mul_of_nonneg_right small v0
    linarith

end FiniteMath.SymmCount
