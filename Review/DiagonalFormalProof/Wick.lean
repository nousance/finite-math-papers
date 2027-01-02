module

public import Review.DiagonalFormalProof.Unit
public import Review.DiagonalFormalProof.Match

@[expose] public section

/-! # Wick's formula for the tilted functional

K(P) = ε(E P) with E = exp(t Σ w_i - t^2 Σ w_i^2 / 2). Its covariance is B(t^2), up to the factor t^2. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFormal
open Finset MvPolynomial DiagonalExpansion

variable {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ)

local notation "S" => PowerSeries (MvPolynomial V ℝ)

/-- B(t^2). -/
def Bh (i j : V) : PowerSeries ℝ := sq (B Q i j)

theorem Bh_symm (hQ : ∀ i j, Q i j = Q j i) (i j : V) : Bh Q i j = Bh Q j i := by rw [Bh, Bh, B_symm Q hQ]

theorem inverth (u s : V → PowerSeries ℝ)
    (h : ∀ i, u i + PowerSeries.X ^ 2 * ∑ j, PowerSeries.C (Q i j) * u j = PowerSeries.X ^ 2 * ∑ j, PowerSeries.C (Q i j) * s j) (i : V) :
    u i = ∑ j, Bh Q i j * s j := by
  have hR : ∀ j, sq (R Q i j) + PowerSeries.X ^ 2 * ∑ k, PowerSeries.C (Q k j) * sq (R Q i k) = if i = j then 1 else 0 := by
    intro j
    have := congrArg sq (R_eq Q i j)
    simp only [map_add, map_mul, sq_X, map_sum, PowerSeries.smul_eq_C_mul, sq_C] at this
    rw [this]; split_ifs <;> simp
  have key : ∀ x : V → PowerSeries ℝ, ∑ k, sq (R Q i k) * (PowerSeries.X ^ 2 * ∑ j, PowerSeries.C (Q k j) * x j) = x i - ∑ j, sq (R Q i j) * x j := by
    intro x
    have h1 : ∑ k, sq (R Q i k) * (PowerSeries.X ^ 2 * ∑ j, PowerSeries.C (Q k j) * x j) =
        ∑ j, (PowerSeries.X ^ 2 * ∑ k, PowerSeries.C (Q k j) * sq (R Q i k)) * x j := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      ring
    rw [h1, eq_sub_iff_add_eq, ← sum_add_distrib]
    simp only [← add_mul]
    rw [sum_congr rfl fun j _ => by rw [add_comm, hR j]]
    simp
  have h2 : ∑ k, sq (R Q i k) * (u k + PowerSeries.X ^ 2 * ∑ j, PowerSeries.C (Q k j) * u j) = u i := by
    simp only [mul_add, sum_add_distrib]
    rw [key]; ring
  have hB : ∀ j, Bh Q i j = (if i = j then 1 else 0) - sq (R Q i j) := by
    intro j; rw [Bh, B_eq, map_sub]; congr 1; split_ifs <;> simp
  rw [← h2, sum_congr rfl fun k _ => by rw [h k], key]
  simp only [hB, sub_mul, sum_sub_distrib]
  simp

variable (hQ : ∀ i j, Q i j = Q j i) (h0 : ∀ i, ∑ j, Q i j = 0) (E : PowerSeries (MvPolynomial V ℝ))

/-- The tilted functional. -/
def K (P : PowerSeries (MvPolynomial V ℝ)) : PowerSeries ℝ := Lh Q hQ (E * P)

/-- t w_i. -/
def Y (i : V) : PowerSeries (MvPolynomial V ℝ) := PowerSeries.X * PowerSeries.C (X i)

include h0 in
/-- Stein's identity for K. -/
theorem K_stein (hE : ∀ j, pdh j E = (PowerSeries.X - PowerSeries.X ^ 2 * PowerSeries.C (X j)) * E) (P : PowerSeries (MvPolynomial V ℝ))
    (P' : V → PowerSeries (MvPolynomial V ℝ)) (hP : ∀ j, pdh j P = PowerSeries.X * P' j) (i : V) :
    K Q hQ E (Y i * P) = ∑ j, Bh Q i j * K Q hQ E (P' j) := by
  refine inverth Q (fun i => K Q hQ E (Y i * P)) (fun j => K Q hQ E (P' j)) (fun i => ?_) i
  have e1 : K Q hQ E (Y i * P) = PowerSeries.X * Lh Q hQ (PowerSeries.C (X i) * (E * P)) := by
    rw [K, ← Lh_X]; congr 1; rw [Y]; ring
  have e2 : ∀ j, pdh j (E * P) = PowerSeries.X * (E * P) - PowerSeries.X * (E * (Y j * P)) + PowerSeries.X * (E * P' j) := by
    intro j; rw [pdh_mul, hE, hP, Y]; ring
  rw [e1, Lh_stein]
  simp only [e2, Lh_add, Lh_sub, Lh_X]
  have e3 : ∑ j, PowerSeries.C (Q i j) * (PowerSeries.X * Lh Q hQ (E * P)) = 0 := by
    rw [← sum_mul, ← map_sum, h0]; simp
  have e4 : ∑ j, PowerSeries.C (Q i j) * (PowerSeries.X * Lh Q hQ (E * P) - PowerSeries.X * Lh Q hQ (E * (Y j * P)) + PowerSeries.X * Lh Q hQ (E * P' j)) =
      ∑ j, PowerSeries.C (Q i j) * (PowerSeries.X * Lh Q hQ (E * P)) +
        PowerSeries.X * (∑ j, PowerSeries.C (Q i j) * K Q hQ E (P' j) - ∑ j, PowerSeries.C (Q i j) * K Q hQ E (Y j * P)) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [K]; ring
  rw [e4, e3]; ring

theorem pdh_Y (i j : V) : pdh j (Y i) = PowerSeries.X * if i = j then 1 else 0 := by
  ext1 n
  rw [coeff_pdh, Y]
  cases n with
  | zero => by_cases h : i = j <;> simp [h]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, PowerSeries.coeff_one]; split_ifs <;> simp
    · rw [if_neg h]; split_ifs <;> simp [pderiv_X_of_ne h]

theorem pdh_prod {ι : Type*} [DecidableEq ι] (i : ι → V) (j : V) (s : Finset ι) :
    pdh j (∏ u ∈ s, Y (i u)) = PowerSeries.X * ∑ c ∈ s, if i c = j then ∏ u ∈ s.erase c, Y (i u) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [pdh_one]
  | insert a s ha ih =>
    rw [prod_insert ha, pdh_mul, ih, pdh_Y, sum_insert ha, erase_insert ha]
    have : ∑ c ∈ s, (if i c = j then ∏ u ∈ (insert a s).erase c, Y (i u) else 0) = Y (i a) * ∑ c ∈ s, if i c = j then ∏ u ∈ s.erase c, Y (i u) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun c hc => ?_
      have hac : a ≠ c := fun h => ha (h ▸ hc)
      split_ifs
      · rw [erase_insert_of_ne hac, prod_insert (fun h => ha (mem_of_mem_erase h))]
      · simp
    rw [this]
    split_ifs <;> ring

theorem K_sum {κ : Type*} (s : Finset κ) (f : κ → PowerSeries (MvPolynomial V ℝ)) : K Q hQ E (∑ i ∈ s, f i) = ∑ i ∈ s, K Q hQ E (f i) := by
  rw [K, mul_sum, Lh_sum]; rfl

theorem K_zero : K Q hQ E 0 = 0 := by rw [K, mul_zero, Lh_zero]

include h0 in
/-- Wick's formula. -/
theorem wick {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hE : ∀ j, pdh j E = (PowerSeries.X - PowerSeries.X ^ 2 * PowerSeries.C (X j)) * E) (i : ι → V) (N : ℕ) : ∀ s : Finset ι, #s = N →
    K Q hQ E (∏ u ∈ s, Y (i u)) = K Q hQ E 1 * Hf (fun u v => Bh Q (i u) (i v)) s := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [prod_empty, Hf_empty, mul_one]
    have hsp : 0 < #s := card_pos.mpr ⟨a, ha⟩
    rw [← mul_prod_erase s _ ha, K_stein Q hQ h0 E hE _ (fun j => ∑ c ∈ s.erase a, if i c = j then ∏ u ∈ (s.erase a).erase c, Y (i u) else 0)
      (fun j => pdh_prod i j _), Hf_rec _ (fun u v => Bh_symm Q hQ _ _) s a ha, mul_sum]
    simp only [K_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    rw [sum_eq_single (i c) (fun j _ hj => by rw [if_neg hj.symm, K_zero, mul_zero]) (by simp), if_pos rfl,
      ih (#((s.erase a).erase c)) (by rw [card_erase_of_mem hc, card_erase_of_mem ha]; omega) _ rfl]
    ring

/-- Two series with the same logarithmic derivative agree. -/
theorem unique_ode {f g h : PowerSeries ℝ} (h0 : PowerSeries.coeff 0 h = 0) (hfg : PowerSeries.coeff 0 f = PowerSeries.coeff 0 g)
    (hf : Dh f = h * f) (hg : Dh g = h * g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hfg
    have e1 := congrArg (PowerSeries.coeff n) hf
    have e2 := congrArg (PowerSeries.coeff n) hg
    rw [coeff_Dh, PowerSeries.coeff_mul] at e1 e2
    have : ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 h * PowerSeries.coeff p.2 f = ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 h * PowerSeries.coeff p.2 g := by
      refine sum_congr rfl fun p hp => ?_
      have hp' := mem_antidiagonal.mp hp
      rcases Nat.eq_zero_or_pos p.1 with h1 | h1
      · rw [h1, h0]; simp
      · rw [ih p.2 (by omega)]
    rw [this, ← e2] at e1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') e1

include h0 in
/-- The mass of K is G(t^2). -/
theorem K_one (hE : ∀ j, pdh j E = (PowerSeries.X - PowerSeries.X ^ 2 * PowerSeries.C (X j)) * E)
    (hD : Dh E = (PowerSeries.X * PowerSeries.C (∑ i, X i) - PowerSeries.X ^ 2 * PowerSeries.C (∑ i, X i ^ 2)) * E)
    (E0 : PowerSeries.coeff 0 E = 1) {G : PowerSeries ℝ} (G0 : PowerSeries.coeff 0 G = 1)
    (hG : D G = ((-(1 / 2) : ℝ) • ∑ i, B Q i i) * G) : K Q hQ E 1 = sq G := by
  refine unique_ode (h := -∑ i, Bh Q i i) ?_ ?_ ?_ ?_
  · rw [map_neg, map_sum, sum_eq_zero (fun i _ => by rw [Bh, coeff_sq]; simp [B]), neg_zero]
  · rw [coeff_sq, K, coeff_Lh, mul_one, E0]
    simp only [dvd_zero, if_true, Nat.zero_div, G0]
    change eps Q 1 = 1
    rw [eps, tsum_eq_single 0 (fun k hk => ?_)]
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [coeff_L, Nat.succ_eq_add_one, pow_succ, Module.End.mul_apply, lap_apply]; simp
  · have e1 : Dh (K Q hQ E 1) = ∑ i, K Q hQ E (Y i * 1) - ∑ i, K Q hQ E (Y i * Y i) := by
      rw [K, Dh_Lh, mul_one, hD, ← K_sum, ← K_sum, K, K, ← Lh_sub]
      congr 1
      rw [map_sum, map_sum, mul_comm E, mul_comm E, ← sub_mul]
      congr 2
      · rw [mul_sum]; simp [Y]
      · rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [map_pow, Y]; ring
    rw [e1]
    have e2 : ∀ i, K Q hQ E (Y i * 1) = 0 := by
      intro i
      rw [K_stein Q hQ h0 E hE 1 (fun _ => 0) (fun j => by rw [pdh_one, mul_zero])]
      simp [K_zero]
    have e3 : ∀ i, K Q hQ E (Y i * Y i) = Bh Q i i * K Q hQ E 1 := by
      intro i
      rw [K_stein Q hQ h0 E hE (Y i) (fun j => if i = j then 1 else 0) (fun j => pdh_Y i j),
        sum_eq_single i (fun j _ hj => by rw [if_neg hj.symm, K_zero, mul_zero]) (by simp), if_pos rfl]
    simp only [e2, e3, sum_const_zero, zero_sub, sum_mul, neg_mul]
  · rw [Dh_sq, hG, map_mul, PowerSeries.smul_eq_C_mul, map_mul, sq_C, map_sum]
    simp only [Bh]
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    norm_num

end DiagonalFormal
