module

public import Review.NearFair.Analytic.Thinning
public import Review.NearFair.Analytic.Marginal
public import Review.NearFair.Analytic.Selection
public import Review.NearFair.MaskTail
public import Review.Tikhomirov.Main

@[expose] public section

/-!
# Uniform lattice counting after Bernoulli thinning

The finite-dimensional analytic core of near-fair Lemma A, derived from
the proved Tikhomirov Corollary 4.3. The constant `L` is selected before
`M`, the dimension, the bias, or a mask. All integer selection budgets are
explicit; the canonical choices are treated in `Dimension.lean`.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Finset

noncomputable section

theorem thinned_levy_le_embedding {n m : ℕ} (e : Fin m ↪ Fin n)
    (x : Fin n → ℝ) (θ : Fin n → Bool) (t : ℝ)
    (he : ∀ i, θ (e i) = true) :
    levy (bernVec (1 / 2) (Fin n)) (fun b => bsum x (fun i => b i && θ i)) t ≤
      bernLevy (1 / 2) (fun i => x (e i)) t := by
  have hG : Finset.univ.image e ⊆ Finset.univ.filter (fun i => θ i = true) := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he i⟩
  have h := thinned_levy_le_subset x θ t (Finset.univ.image e) hG
  have hsum (b : Fin n → Bool) :
      (∑ j ∈ Finset.univ.image e, bit (b j) * x j) =
        ∑ i : Fin m, bit (b (e i)) * x (e i) := by
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact e.injective hij
  simp_rw [hsum] at h
  exact h.trans_eq (levy_sum_embedding (1 / 2) e x t)

theorem sqrt_dimension_le_two {n m : ℕ} (h : n < 2 * m) :
    Real.sqrt n ≤ 2 * Real.sqrt m := by
  have hnm : (n : ℝ) ≤ 4 * m := by
    have h' : (n : ℝ) < 2 * m := by exact_mod_cast h
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  calc Real.sqrt n ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hnm
    _ = 2 * Real.sqrt m := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

open Classical in
/-- Finite-dimensional Lemma A with explicit split/interval budgets. Every
analytic and probabilistic input is discharged; only numerical conditions
on the dimensions and parameters remain in the hypotheses. `L` is chosen
before the arbitrary saving exponent `M`. -/
theorem lattice_count_selected {d ε₁ K : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hK : 1 ≤ K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ (n N a b r : ℕ) (δ ε p : ℝ),
          n₀ ≤ a + b → 1 ≤ N →
          (N : ℝ) ≤ (((1 / 2 : ℝ) + ε₁) ^ (a + b))⁻¹ →
          (N : ℝ) ≤ (2 : ℝ) ^ n →
          0 ≤ δ → δ ≤ 1 → 0 < ε → ε * (n : ℝ) ≤ r →
          ⌊d * (a + b)⌋₊ = a →
          a + r ≤ ⌊δ * n⌋₊ → b + r ≤ n - ⌊δ * n⌋₊ →
          n < 2 * (a + b) →
          0 ≤ p → p ≤ 1 / 2 → 1 / 2 - NearFair.thinningWindow ε ≤ p →
          ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
          (∀ i : Fin n, ∀ z ∈ A i, (z : ℝ) ≤ (n : ℝ) * N / 2) →
          (((Fintype.piFinset A).filter (fun x : Fin n → ℤ =>
              5 * L / N ≤ bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n))).card : ℝ) ≤
            (2 : ℝ) ^ n * Real.exp (-(M * (a + b))) *
              ((Fintype.piFinset A).card : ℝ) := by
  have hKK : 1 ≤ K ^ 2 := by nlinarith
  obtain ⟨L₄, hL₄, hCor⟩ := Tikhomirov.anticoncentration_holds d ε₁ (1 / 2) (K ^ 2)
    hd hd1 hε₁ hε₁1 (by norm_num) (by norm_num) hKK
  let L : ℝ := max 1 L₄
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL₄L : L₄ ≤ L := le_max_right _ _
  refine ⟨L, hL1, ?_⟩
  intro M hM
  obtain ⟨n₀, hn₀, hCorM⟩ := hCor M hM
  refine ⟨n₀, hn₀, ?_⟩
  intro n N a b r δ ε p hn hN hNcap hN2 hδ0 hδ1 hε hr hfloor ha hb hnm hp0 hp1 hp A hA hmax
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hAne : ∀ i, (A i).Nonempty := by
    intro i
    exact Finset.card_pos.mp (lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one hN)
      (admissible_card_ge hA i))
  have hμ : IsLaw (unifBox A) := by
    apply IsLaw.pi
    intro i
    obtain ⟨z, hz⟩ := hAne i
    let : Nonempty ↥(A i) := ⟨⟨z, hz⟩⟩
    exact isLaw_unif _
  let Good : (Fin n → Bool) → Prop := fun θ => NearFair.frozenCount θ ≤ r
  let Mask := {θ : Fin n → Bool // Good θ}
  have hselect (θ : Mask) : ∃ e : Fin (a + b) ↪ Fin n,
      (∀ i, θ.1 (e i) = true) ∧
        Admissible N (a + b) (K ^ 2) d (fun i => A (e i)) := by
    obtain ⟨e, he, hAe⟩ := exists_admissible_selection hA hN hK hδ0 hδ1 hd.le hfloor ha hb
      hnm hmax (Finset.univ.filter (fun i => θ.1 i = false)) θ.2
    refine ⟨e, ?_, hAe⟩
    intro i
    have hfalse : θ.1 (e i) ≠ false := by
      intro h
      exact he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    cases h : θ.1 (e i) with
    | false => exact False.elim (hfalse h)
    | true => rfl
  let sel (θ : Mask) : Fin (a + b) ↪ Fin n := Classical.choose (hselect θ)
  have hsel (θ : Mask) := Classical.choose_spec (hselect θ)
  let E (θ : Mask) (x : Fin n → ℤ) : Prop :=
    L₄ / N ≤ bernLevy (1 / 2) (fun j => (x (sel θ j) : ℝ)) (Real.sqrt (a + b))
  let Bad (x : Fin n → ℤ) : Prop := ∃ θ : Mask, E θ x
  have hprob (θ : Mask) :
      prob (unifBox A) (fun X => E θ (fun i => (X i : ℤ))) ≤ Real.exp (-(M * (a + b))) := by
    change prob (unifBox A) (fun X =>
      (fun x : Fin (a + b) → ℤ => L₄ / N ≤
        bernLevy (1 / 2) (fun j => (x j : ℝ)) (Real.sqrt (a + b)))
          (fun j => (X (sel θ j) : ℤ))) ≤ _
    rw [prob_unifBox_embedding A hAne (sel θ) (fun x : Fin (a + b) → ℤ =>
      L₄ / N ≤ bernLevy (1 / 2) (fun j => (x j : ℝ)) (Real.sqrt (a + b)))]
    have hc := hCorM (a + b) N hn hN
      (by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hNcap)
      (fun j => A (sel θ j)) (hsel θ).2
    rw [← Corollary43.prob_unifBox_mul_card] at hc
    have hcpos : (0 : ℝ) < (Fintype.piFinset (fun j => A (sel θ j))).card := by
      exact_mod_cast Finset.card_pos.mpr (Fintype.piFinset_nonempty.mpr
        (fun j => hAne (sel θ j)))
    simpa only [Nat.cast_add] using (mul_le_mul_iff_left₀ hcpos).1 hc
  have hcardMask : (Fintype.card Mask : ℝ) ≤ (2 : ℝ) ^ n := by
    have h := Fintype.card_subtype_le Good
    simpa using (Nat.cast_le (α := ℝ)).mpr h
  have hBadProb : prob (unifBox A) (fun X => Bad (fun i => (X i : ℤ))) ≤
      (2 : ℝ) ^ n * Real.exp (-(M * (a + b))) := by
    have hu := prob_exists_le hμ.nonneg (Finset.univ : Finset Mask)
      (fun θ X => E θ (fun i => (X i : ℤ)))
    simp only [Finset.mem_univ, true_and] at hu
    calc prob (unifBox A) (fun X => Bad (fun i => (X i : ℤ)))
        ≤ ∑ θ : Mask, prob (unifBox A) (fun X => E θ (fun i => (X i : ℤ))) := hu
      _ ≤ ∑ _θ : Mask, Real.exp (-(M * (a + b))) := Finset.sum_le_sum (fun θ _ => hprob θ)
      _ = (Fintype.card Mask : ℝ) * Real.exp (-(M * (a + b))) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardMask (Real.exp_pos _).le
  have htail : prob (bernVec (2 * p) (Fin n)) (fun θ => ¬Good θ) ≤ L / N := by
    have hmask := isLaw_bernVec (show 0 ≤ 2 * p by linarith) (show 2 * p ≤ 1 by linarith) (Fin n)
    have ht := NearFair.prob_thinning_frozen_ge_le_four_inv hε hp0 hp1 hp n r hr
    have hm : prob (bernVec (2 * p) (Fin n)) (fun θ => ¬Good θ) ≤
        prob (bernVec (2 * p) (Fin n)) (fun θ => r ≤ NearFair.frozenCount θ) := by
      apply prob_mono hmask.nonneg
      intro θ hθ
      exact Nat.le_of_lt (Nat.lt_of_not_ge hθ)
    refine (hm.trans ht).trans ((le_div_iff₀ hNpos).2 ?_)
    calc (1 / 4 : ℝ) ^ n * N ≤ (1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hN2 (by positivity)
      _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      _ ≤ L := hL1
  have hgood (x : Fin n → ℤ) (hx : ¬Bad x) :
      bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n) < 5 * L / N := by
    have hg (θ : Fin n → Bool) (hθ : Good θ) :
        levy (bernVec (1 / 2) (Fin n))
          (fun b => bsum (fun i => (x i : ℝ)) (fun i => b i && θ i)) (Real.sqrt n) ≤ 2 * (L / N) := by
      let θ' : Mask := ⟨θ, hθ⟩
      have hsmall : bernLevy (1 / 2) (fun j => (x (sel θ' j) : ℝ))
          (Real.sqrt (a + b)) ≤ L / N := by
        have hnE : ¬E θ' x := fun h => hx ⟨θ', h⟩
        have hs : bernLevy (1 / 2) (fun j => (x (sel θ' j) : ℝ))
            (Real.sqrt (a + b)) < L₄ / N := lt_of_not_ge hnE
        exact hs.le.trans (div_le_div_of_nonneg_right hL₄L hNpos.le)
      calc
        levy (bernVec (1 / 2) (Fin n))
          (fun bits => bsum (fun i => (x i : ℝ)) (fun i => bits i && θ i)) (Real.sqrt n)
          ≤ bernLevy (1 / 2) (fun j => (x (sel θ' j) : ℝ)) (Real.sqrt n) :=
            thinned_levy_le_embedding (sel θ') _ θ _ (hsel θ').1
        _ ≤ bernLevy (1 / 2) (fun j => (x (sel θ' j) : ℝ)) (2 * Real.sqrt (a + b)) :=
            bernLevy_mono (by norm_num) (by norm_num) _
              (by simpa only [Nat.cast_add] using sqrt_dimension_le_two hnm)
        _ ≤ 2 * bernLevy (1 / 2) (fun j => (x (sel θ' j) : ℝ)) (Real.sqrt (a + b)) :=
            levy_two_mul_le (isLaw_bernVec (by norm_num) (by norm_num) (Fin (a + b))).nonneg
              _ (Real.sqrt_nonneg _)
        _ ≤ 2 * (L / N) := by linarith only [hsmall]
    have hc := bernLevy_le_good_mask_add_bad hp0 hp1
      (show 0 ≤ 2 * (L / N) by positivity) (fun i => (x i : ℝ)) (Real.sqrt n) Good hg
    have hLN : 0 < L / N := div_pos (lt_of_lt_of_le zero_lt_one hL1) hNpos
    have hsum : bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n) ≤ 3 * (L / N) := by
      linarith only [hc, htail]
    calc bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n)
        ≤ 3 * (L / N) := hsum
      _ < 5 * L / N := by rw [mul_div_assoc]; linarith only [hLN]
  have htarget : prob (unifBox A) (fun X =>
      5 * L / N ≤ bernLevy p (fun i => ((X i : ℤ) : ℝ)) (Real.sqrt n)) ≤
        prob (unifBox A) (fun X => Bad (fun i => (X i : ℤ))) := by
    apply prob_mono hμ.nonneg
    intro X hX
    by_contra h
    exact (not_lt_of_ge hX) (hgood _ h)
  rw [← Corollary43.prob_unifBox_mul_card]
  exact mul_le_mul_of_nonneg_right (htarget.trans hBadProb) (Nat.cast_nonneg _)

end

end FiniteMath.NearFair.Analytic
