module

public import Review.DiagonalFormalProof.Wick
public import Review.DiagonalFormalProof.Cycles

@[expose] public section

/-! # The coefficients of L(∏ (1 + w_v)) through permutations and matchings -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFormal
open Finset MvPolynomial DiagonalExpansion
open scoped Nat Classical

/-! ## The exponential factors -/

section factors
variable {A : Type*} [CommRing A] [Algebra ℝ A] (x : ℕ → A)

theorem Ek_step (k b : ℕ) (hk : 1 ≤ k) : ((k * (b + 1) : ℕ) : ℝ) • PowerSeries.coeff (k * (b + 1)) (Ek x k) = x k * PowerSeries.coeff (k * b) (Ek x k) := by
  rw [coeff_Ek_mul x k _ hk, coeff_Ek_mul x k _ hk, smul_smul, pow_succ (x k) b, mul_comm (x k ^ b), mul_smul_comm]
  congr 1
  have : (k : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]; push_cast
  field_simp
  ring

theorem Dh_Ek (k : ℕ) (hk : 1 ≤ k) : Dh (Ek x k) = PowerSeries.X ^ k * PowerSeries.C (x k) * Ek x k := by
  ext1 s
  rw [coeff_Dh, mul_assoc, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul]
  by_cases h : k ∣ s
  · obtain ⟨b, rfl⟩ := h
    cases b with
    | zero => simp; intro h; omega
    | succ b =>
      rw [if_pos (by nlinarith), show k * (b + 1) - k = k * b by rw [mul_add, mul_one, Nat.add_sub_cancel], ← Ek_step x k b hk, Algebra.smul_def]
      simp
  · rw [coeff_Ek, if_neg h]
    split_ifs with h1
    · rw [coeff_Ek, if_neg (fun h2 => h ((Nat.dvd_sub_iff_left h1 dvd_rfl).mp h2))]; simp
    · simp

end factors

variable {V : Type*} [Fintype V]

theorem pdh_Ek (x : ℕ → MvPolynomial V ℝ) (j : V) (k : ℕ) (hk : 1 ≤ k) (d : MvPolynomial V ℝ) (hd : pderiv j (x k) = (k : ℝ) • d) :
    pdh j (Ek x k) = PowerSeries.X ^ k * PowerSeries.C d * Ek x k := by
  ext1 s
  rw [coeff_pdh, mul_assoc, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul]
  by_cases h : k ∣ s
  · obtain ⟨b, rfl⟩ := h
    cases b with
    | zero => rw [coeff_Ek_mul x k _ hk, if_neg (by omega)]; simp
    | succ b =>
      rw [if_pos (by nlinarith), show k * (b + 1) - k = k * b by rw [mul_add, mul_one, Nat.add_sub_cancel],
        coeff_Ek_mul x k _ hk, coeff_Ek_mul x k _ hk, Derivation.map_smul, Derivation.leibniz_pow, hd, Nat.add_sub_cancel]
      have : (k : ℝ) ≠ 0 := by positivity
      rw [mul_smul_comm, smul_eq_mul, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_comm d]
      congr 1
      rw [Nat.factorial_succ, pow_succ]; push_cast
      field_simp
  · rw [coeff_Ek, if_neg h]
    split_ifs with h1
    · rw [coeff_Ek, if_neg (fun h2 => h ((Nat.dvd_sub_iff_left h1 dvd_rfl).mp h2))]; simp
    · simp

/-- The variables. -/
abbrev Xv : V → MvPolynomial V ℝ := X

/-- exp(t Σ w - t^2 Σ w^2 / 2). -/
def E0 : PowerSeries (MvPolynomial V ℝ) := Ek (xs (Xv (V := V))) 1 * Ek (xs (Xv (V := V))) 2

variable [DecidableEq V]

theorem E0_pd (j : V) : pdh j (E0 (V := V)) = (PowerSeries.X - PowerSeries.X ^ 2 * PowerSeries.C (X j)) * E0 := by
  have h1 : pderiv j (xs (Xv (V := V)) 1) = ((1 : ℕ) : ℝ) • (1 : MvPolynomial V ℝ) := by
    simp only [xs, pw, Xv, pow_one, neg_neg, one_mul, map_sum]
    rw [sum_eq_single j (fun i _ hi => pderiv_X_of_ne hi) (by simp)]; simp
  have h2 : pderiv j (xs (Xv (V := V)) 2) = ((2 : ℕ) : ℝ) • (-X j : MvPolynomial V ℝ) := by
    simp only [xs, pw, Xv]
    rw [show (-(-1) ^ 2 : MvPolynomial V ℝ) = -1 by ring, neg_one_mul, map_neg, map_sum,
      sum_eq_single j (fun i _ hi => by rw [Derivation.leibniz_pow, pderiv_X_of_ne hi]; simp) (by simp), Derivation.leibniz_pow, pderiv_X_self]
    rw [smul_neg, Nat.cast_smul_eq_nsmul]; simp
  rw [E0, pdh_mul, pdh_Ek _ j 1 le_rfl 1 h1, pdh_Ek _ j 2 (by norm_num) _ h2]
  simp only [map_neg, map_one]; ring

theorem E0_D : Dh (E0 (V := V)) = (PowerSeries.X * PowerSeries.C (∑ i, X i) - PowerSeries.X ^ 2 * PowerSeries.C (∑ i, X i ^ 2)) * E0 := by
  rw [E0, Dh_mul, Dh_Ek _ 1 le_rfl, Dh_Ek _ 2 (by norm_num)]
  have h1 : xs (Xv (V := V)) 1 = ∑ i, X i := by simp [xs, pw]
  have h2 : xs (Xv (V := V)) 2 = -∑ i, X i ^ 2 := by simp [xs, pw]
  rw [h1, h2, map_neg]; ring

theorem E0_zero : PowerSeries.coeff 0 (E0 (V := V)) = 1 := by
  rw [E0, PowerSeries.coeff_mul]
  simp [coeff_Ek]

/-! ## Homogeneity -/

variable (Q : Matrix V V ℝ) (hQ : ∀ i j, Q i j = Q j i) (h0 : ∀ i, ∑ j, Q i j = 0)

theorem euler_mon (t : Finset V) : ∑ i, X i * pderiv i (∏ v ∈ t, X v : MvPolynomial V ℝ) = (#t : ℝ) • ∏ v ∈ t, X v := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h : ∀ i, X i * pderiv i (∏ v ∈ insert a t, X v : MvPolynomial V ℝ) =
        X a * (X i * pderiv i (∏ v ∈ t, X v)) + if i = a then ∏ v ∈ insert a t, X v else 0 := by
      intro i
      rw [prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      split_ifs with h
      · subst h; rw [pderiv_X_self]; ring
      · rw [pderiv_X_of_ne (Ne.symm h)]; ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← mul_sum, ih, sum_ite_eq' univ a, if_pos (mem_univ _), prod_insert ha, card_insert_of_notMem ha]
    push_cast; rw [add_smul, one_smul, mul_smul_comm]

include hQ in
theorem coeff_mon (t : Finset V) (k : ℕ) (h : #t ≠ 2 * k) : PowerSeries.coeff k (L Q (∏ v ∈ t, X v)) = 0 := by
  have h1 := congrArg (PowerSeries.coeff k) (euler Q hQ (∏ v ∈ t, X v : MvPolynomial V ℝ))
  rw [← L_sum, euler_mon, L_smul, coeff_D, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((k : ℝ) - 1 / 2 * #t) * PowerSeries.coeff k (L Q (∏ v ∈ t, X v)) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso; apply h
    have : ((#t : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · exact h3

/-- The coefficients of L(∏ (1 + w_v)) in terms of ε. -/
theorem coeff_P1 (k : ℕ) : PowerSeries.coeff k (L Q P1) = PowerSeries.coeff (2 * k) (Lh Q hQ (∏ v, (1 + PowerSeries.X * PowerSeries.C (Xv v)))) := by
  rw [coeff_Lh, coeff_prod, map_sum, P1, prod_one_add, L_sum, map_sum, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · change _ = eps Q _
    rw [eps, tsum_eq_single k (fun k' hk' => coeff_mon Q hQ t k' (by omega))]
  · exact coeff_mon Q hQ t k h

/-! ## The expansion of Ψ_3 -/

theorem coeff_K (E P : PowerSeries (MvPolynomial V ℝ)) (M : ℕ) :
    PowerSeries.coeff M (K Q hQ E P) = PowerSeries.coeff M (∑ N ∈ range (M + 1), K Q hQ E (PowerSeries.X ^ N * PowerSeries.C (PowerSeries.coeff N P))) := by
  rw [K, coeff_Lh, PowerSeries.coeff_mul, Nat.sum_antidiagonal_swap.symm, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, map_sum]
  refine sum_congr rfl fun N hN => ?_
  rw [K, coeff_Lh, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_pos (Nat.lt_succ_iff.mp (mem_range.mp hN)), PowerSeries.coeff_mul_C]
  rfl

/-- The sum over the permutations without short cycles. -/
def Sg {ι : Type*} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℝ A] (b : ι → ι → A) (N : ℕ) : A :=
  (N ! : ℝ)⁻¹ • ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => ∀ a ∈ π.partition.parts, 3 ≤ a),
    (((Equiv.Perm.sign π : ℤˣ) : ℤ) : A) * ∑ i ∈ univ.filter (fun i : Fin N → ι => ∀ u, i (π u) = i u), Hf (fun u v => b (i u) (i v)) univ

theorem Psi_coeff {A : Type*} [CommRing A] [Algebra ℝ A] (x : ℕ → A) (N : ℕ) : PowerSeries.coeff N (Psi x 3) =
    (N ! : ℝ)⁻¹ • ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => ∀ a ∈ π.partition.parts, 3 ≤ a), (π.partition.parts.map x).prod := by
  have h := sum_perms N (fun m => if ∀ a ∈ m, 3 ≤ a then (m.map x).prod else 0)
  rw [sum_filter, h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, coeff_Psi]
  simp only [smul_ite, smul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext m
  rw [mem_filter, mem_Ms (by norm_num), mem_Ms (by norm_num)]
  exact ⟨fun h => ⟨⟨h.1, fun a ha => le_trans (by norm_num) (h.2 a ha)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem K_smul (E : PowerSeries (MvPolynomial V ℝ)) (c : ℝ) (P : PowerSeries (MvPolynomial V ℝ)) :
    K Q hQ E (PowerSeries.C (MvPolynomial.C c) * P) = PowerSeries.C c * K Q hQ E P := by
  rw [K, mul_left_comm, K, ← PowerSeries.map_C, Lh_real]

include h0 in
theorem K_Psi (N : ℕ) : K Q hQ E0 (PowerSeries.X ^ N * PowerSeries.C (PowerSeries.coeff N (Psi (xs (Xv (V := V))) 3))) =
    K Q hQ E0 1 * Sg (Bh Q) N := by
  have h1 : ∀ π : Equiv.Perm (Fin N), PowerSeries.X ^ N * PowerSeries.C ((π.partition.parts.map (xs (Xv (V := V)))).prod) =
      PowerSeries.C (MvPolynomial.C (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ)) *
        ∑ i ∈ univ.filter (fun i : Fin N → V => ∀ u, i (π u) = i u), ∏ u, Y (i u) := by
    intro π
    rw [prod_xs, sign_parts, ← sum_cyc]
    simp only [Xv, Y, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_sum, map_mul, map_sum, map_prod, map_intCast]
    ring_nf
    congr!
  have h2 : PowerSeries.X ^ N * PowerSeries.C (PowerSeries.coeff N (Psi (xs (Xv (V := V))) 3)) =
      PowerSeries.C (MvPolynomial.C (N ! : ℝ)⁻¹) * ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => ∀ a ∈ π.partition.parts, 3 ≤ a),
        PowerSeries.X ^ N * PowerSeries.C ((π.partition.parts.map (xs (Xv (V := V)))).prod) := by
    rw [Psi_coeff, MvPolynomial.smul_eq_C_mul, map_mul, map_sum, mul_left_comm, mul_sum]
  rw [h2, K_smul, K_sum, Sg, PowerSeries.smul_eq_C_mul, mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [h1, K_smul, K_sum, mul_left_comm]
  congr 1
  · simp
  · rw [mul_sum]
    exact sum_congr (by ext; simp) fun i _ => wick Q hQ h0 E0 E0_pd i N univ (by simp)

include hQ h0 in
theorem main_coeff {G : PowerSeries ℝ} (G0 : PowerSeries.coeff 0 G = 1) (hG : D G = ((-(1 / 2) : ℝ) • ∑ i, B Q i i) * G) (k : ℕ) :
    PowerSeries.coeff k (L Q P1) = PowerSeries.coeff (2 * k) (sq G * ∑ N ∈ range (2 * k + 1), Sg (Bh Q) N) := by
  rw [coeff_P1 Q hQ, prod_split, ← E0, show Lh Q hQ (E0 * Psi (xs (Xv (V := V))) 3) = K Q hQ E0 (Psi (xs (Xv (V := V))) 3) from rfl, coeff_K,
    sum_congr rfl fun N _ => K_Psi Q hQ h0 N, ← mul_sum, K_one Q hQ h0 E0 E0_pd E0_D E0_zero G0 hG]

end DiagonalFormal
