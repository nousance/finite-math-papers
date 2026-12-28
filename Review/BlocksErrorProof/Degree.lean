module

public import Review.BlocksErrorProof.Gap
public import Review.BlocksErrorProof.Tie
public import Mathlib.Algebra.BigOperators.Ring.Finset

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The largest weighted moment has small degree -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)}

/-! ## Products of centred coordinates -/

/-- The product of the centred coordinates, times a monomial. -/
def centred {J : Type*} [Fintype J] (x : J → ι) (c : J → ℝ) (w : ι → ℕ) (p : ι → ℝ) : ℝ :=
  (∏ j, (p (x j) - c j)) * mon w p

theorem centred_continuous {J : Type*} [Fintype J] (x : J → ι) (c : J → ℝ) (w : ι → ℕ) :
    Continuous (centred x c w) := by
  unfold centred
  have := mon_continuous w
  fun_prop

theorem centred_gap (hμ : isLaw μ) (hν : isLaw ν) {J : Type*} [Fintype J] (x : J → ι) (c : J → ℝ)
    (w : ι → ℕ) : gap μ ν (centred x c w) =
      ∑ s : Finset J, (∏ j ∈ sᶜ, -c j) * moment μ ν (tally s x + w) := by
  have e : centred x c w = fun p =>
      ∑ s ∈ (univ : Finset (Finset J)), (∏ j ∈ sᶜ, -c j) * mon (tally s x + w) p := by
    funext p
    unfold centred
    simp only [sub_eq_add_neg]
    rw [Finset.prod_add, Finset.powerset_univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [prod_tally, mon_add, Finset.compl_eq_univ_sdiff]
    ring
  rw [e]
  refine (gap_sum hμ hν univ (f := fun (s : Finset J) p => (∏ j ∈ sᶜ, -c j) * mon (tally s x + w) p)
    fun s => continuous_const.mul (mon_continuous _)).trans ?_
  exact Finset.sum_congr rfl fun s _ => gap_mul _ _

theorem coefficient_le {J : Type*} {c : J → ℝ} (hc : ∀ j, |c j| ≤ 1) (s : Finset J) :
    |∏ j ∈ s, -c j| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => by rw [abs_neg]; exact hc j

/-- Bounds for all moments that occur bound the integral. -/
theorem centred_le (hμ : isLaw μ) (hν : isLaw ν) {J : Type*} [Fintype J] (x : J → ι) {c : J → ℝ}
    (hc : ∀ j, |c j| ≤ 1) (w : ι → ℕ) {K : ℝ}
    (hK : ∀ s : Finset J, |moment μ ν (tally s x + w)| ≤ K) :
    |gap μ ν (centred x c w)| ≤ 2 ^ Fintype.card J * K := by
  rw [centred_gap hμ hν]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _s : Finset J, K := Finset.sum_le_sum fun s _ => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (coefficient_le hc _)).trans (hK s)
    _ = _ := by simp

/-- The leading moment is controlled by the integral and the other moments. -/
theorem leading_le (hμ : isLaw μ) (hν : isLaw ν) {J : Type*} [Fintype J] (x : J → ι) {c : J → ℝ}
    (hc : ∀ j, |c j| ≤ 1) (w : ι → ℕ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s : Finset J, s ≠ univ → |moment μ ν (tally s x + w)| ≤ K) :
    |moment μ ν (tally univ x + w)| ≤ |gap μ ν (centred x c w)| + 2 ^ Fintype.card J * K := by
  rw [centred_gap hμ hν, ← Finset.add_sum_erase _ _ (mem_univ (univ : Finset J))]
  simp only [Finset.compl_univ, Finset.prod_empty, one_mul]
  have rest : |∑ s ∈ (univ : Finset (Finset J)).erase univ,
      (∏ j ∈ sᶜ, -c j) * moment μ ν (tally s x + w)| ≤ 2 ^ Fintype.card J * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _s ∈ (univ : Finset (Finset J)).erase univ, K := Finset.sum_le_sum fun s hs => by
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (coefficient_le hc _)).trans
              (hK s (Finset.ne_of_mem_erase hs))
      _ ≤ ∑ _s : Finset J, K := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => hK0
      _ = _ := by simp
  have := abs_sub_abs_le_abs_sub (moment μ ν (tally univ x + w))
    (-∑ s ∈ (univ : Finset (Finset J)).erase univ,
      (∏ j ∈ sᶜ, -c j) * moment μ ν (tally s x + w))
  rw [sub_neg_eq_add, abs_neg] at this
  linarith

/-! ## Weights -/

/-- The weight R^(Q(a)-7r|a|). -/
def weight (r : ℕ) (R : ℝ) (a : ι → ℕ) : ℝ := R ^ squares a * ((R ^ (7*r))⁻¹) ^ (∑ i, a i)

theorem weight_pos {r : ℕ} {R : ℝ} (hR : 0 < R) (a : ι → ℕ) : 0 < weight r R a := by
  unfold weight; positivity

/-- A lower moment that loses little in the squares is much smaller. -/
theorem lower {r e s u : ℕ} {R : ℝ} (hR : 1 ≤ R) {a g : ι → ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (le : weight r R a * x ≤ weight r R g * y) (deg : ∑ i, a i + e = ∑ i, g i) (he : 1 ≤ e)
    (sq : squares g ≤ squares a + s * e) (hs : s + u ≤ 7 * r) : R ^ u * x ≤ y := by
  have R0 : 0 < R := by linarith
  unfold weight at le
  rw [← deg, pow_add] at le
  have h1 : x * R ^ (7*r*e) ≤ R ^ (s*e) * y := by
    have h2 : R ^ squares a * x ≤ R ^ squares g * ((R ^ (7*r))⁻¹) ^ e * y := by
      refine le_of_mul_le_mul_left (a := ((R ^ (7*r))⁻¹) ^ (∑ i, a i)) ?_ (by positivity)
      calc _ = _ := by ring
        _ ≤ _ := le
        _ = _ := by ring
    have h3 : R ^ squares g ≤ R ^ squares a * R ^ (s*e) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hR sq
    have h4 : R ^ squares a * x ≤ R ^ squares a * R ^ (s*e) * ((R ^ (7*r))⁻¹) ^ e * y :=
      h2.trans (by gcongr)
    have h5 : x ≤ R ^ (s*e) * ((R ^ (7*r))⁻¹) ^ e * y := by
      refine le_of_mul_le_mul_left (a := R ^ squares a) ?_ (by positivity)
      calc _ ≤ _ := h4
        _ = _ := by ring
    rw [inv_pow, ← pow_mul] at h5
    calc x * R ^ (7*r*e) ≤ R ^ (s*e) * (R ^ (7*r*e))⁻¹ * y * R ^ (7*r*e) := by gcongr
      _ = _ := by field_simp
  have h6 : R ^ u * R ^ (s*e) ≤ R ^ (7*r*e) := by
    rw [← pow_add]
    refine pow_le_pow_right₀ hR ?_
    calc u + s*e ≤ u*e + s*e := by nlinarith
      _ = (s+u)*e := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  refine le_of_mul_le_mul_left (a := R ^ (s*e)) ?_ (by positivity)
  calc _ = R ^ u * R ^ (s*e) * x := by ring
    _ ≤ R ^ (7*r*e) * x := by gcongr
    _ ≤ _ := by linarith

/-- Below g in every slot the squares fall at most in proportion to the degree. -/
theorem squares_le {a g : ι → ℕ} (le : ∀ i, a i ≤ g i) {c e : ℕ} (hc : ∀ i, a i + g i ≤ c)
    (deg : ∑ i, a i + e = ∑ i, g i) : squares g ≤ squares a + c * e := by
  have h1 : ∑ i, g i ^ 2 ≤ ∑ i, (a i ^ 2 + c * (g i - a i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le i)
    have := hc i
    rw [hd] at this ⊢
    rw [Nat.add_sub_cancel_left]
    nlinarith
  have h2 : ∑ i, (g i - a i) = e := by
    have : ∑ i, (g i - a i) + ∑ i, a i = ∑ i, g i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (le i)
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2] at h1
  exact h1

theorem le_total_degree (a : ι → ℕ) (i : ι) : a i ≤ ∑ i, a i :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem exists_part {g : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, g i) :
    ∃ v : ι → ℕ, (∀ i, v i ≤ g i) ∧ ∑ i, v i = k := by
  obtain ⟨x, hx⟩ := exists_count _ g rfl
  refine ⟨count (fun j : Fin k => x (Fin.castLE hk j)), fun i => ?_, sum_count _⟩
  rw [← congrFun hx i]
  exact Finset.card_le_card_of_injOn (Fin.castLE hk) (fun j hj => by simpa using hj)
    (Fin.castLE_injective hk).injOn

/-- A vector of even degree splits into two of equal degree that differ by at most one. -/
theorem exists_halves {v : ι → ℕ} {h : ℕ} (hv : ∑ i, v i = 2 * h) :
    ∃ u u' : ι → ℕ, (∀ i, u i + u' i = v i) ∧ ∑ i, u i = h ∧ ∑ i, u' i = h ∧
      (∀ i, v i ≤ 2 * u i + 1) ∧ ∀ i, v i ≤ 2 * u' i + 1 := by
  set O := univ.filter fun i => v i % 2 = 1 with hO
  have h1 : ∑ i, v i = 2 * ∑ i, v i / 2 + O.card := by
    rw [hO, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (show O.card / 2 ≤ O.card by omega)
  have ind : ∀ T : Finset ι, ∑ i, (v i / 2 + if i ∈ T then 1 else 0) = ∑ i, v i / 2 + T.card := by
    intro T; rw [Finset.sum_add_distrib]; simp
  have hd := Finset.card_sdiff_add_card_eq_card hS
  refine ⟨fun i => v i / 2 + if i ∈ S then 1 else 0, fun i => v i / 2 + if i ∈ O \ S then 1 else 0,
    fun i => ?_, by rw [ind]; omega, by rw [ind]; omega, fun i => by dsimp only; omega,
    fun i => by dsimp only; omega⟩
  have mO : i ∈ O ↔ v i % 2 = 1 := by simp [hO]
  dsimp only
  by_cases a : i ∈ S
  · have := mO.mp (hS a)
    simp [a]; omega
  · by_cases c : i ∈ O
    · have := mO.mp c
      simp [a, c]; omega
    · have := mt mO.mpr c
      simp [a, c]; omega

end ChangingBlocks
