module

public import Review.DiagonalExpansionProof.Hierarchy
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-! # The Gaussian functional at z = 1, applied to series

ε(p) is the value at z = 1 of L(p). It is applied coefficient by coefficient to series in t over the polynomials in w. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFormal
open Finset MvPolynomial DiagonalExpansion

variable {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ)

theorem nil (hQ : ∀ i j, Q i j = Q j i) (p : MvPolynomial V ℝ) : ∃ M, ∀ k, M ≤ k → (lap Q ^ k) p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ, Module.End.mul_apply, lap_apply]
    simp
  | add p q hp hq =>
    obtain ⟨M, hM⟩ := hp
    obtain ⟨N, hN⟩ := hq
    exact ⟨max M N, fun k hk => by rw [map_add, hM k (le_trans (le_max_left _ _) hk), hN k (le_trans (le_max_right _ _) hk), add_zero]⟩
  | mul_X p i hp =>
    obtain ⟨M, hM⟩ := hp
    refine ⟨M + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 1 M) hk)
    rw [mul_comm, pow_X_mul Q hQ, hM _ (by omega), hM _ (by omega)]
    simp

theorem summ (hQ : ∀ i j, Q i j = Q j i) (p : MvPolynomial V ℝ) : Summable fun k => PowerSeries.coeff k (L Q p) := by
  obtain ⟨M, hM⟩ := nil Q hQ p
  refine summable_of_ne_finset_zero (s := range M) fun k hk => ?_
  rw [coeff_L, hM k (by simpa using hk)]; simp

/-- ε. -/
def eps (p : MvPolynomial V ℝ) : ℝ := ∑' k, PowerSeries.coeff k (L Q p)

theorem eps_add (hQ : ∀ i j, Q i j = Q j i) (p q : MvPolynomial V ℝ) : eps Q (p + q) = eps Q p + eps Q q := by
  rw [eps, eps, eps, ← (summ Q hQ p).tsum_add (summ Q hQ q)]
  simp only [L_add, map_add]

theorem eps_smul (c : ℝ) (p : MvPolynomial V ℝ) : eps Q (c • p) = c * eps Q p := by
  rw [eps, eps, ← tsum_mul_left]
  simp only [L_smul, map_smul, smul_eq_mul]

/-- ε as a linear map. -/
def epsL (hQ : ∀ i j, Q i j = Q j i) : MvPolynomial V ℝ →ₗ[ℝ] ℝ where
  toFun := eps Q
  map_add' := eps_add Q hQ
  map_smul' := eps_smul Q

theorem eps_stein (hQ : ∀ i j, Q i j = Q j i) (i : V) (p : MvPolynomial V ℝ) :
    eps Q (X i * p) = ∑ j, Q i j * eps Q (pderiv j p) := by
  rw [eps, (summ Q hQ _).tsum_eq_zero_add, stein_zero, zero_add]
  simp only [stein_succ Q hQ]
  rw [Summable.tsum_finsetSum fun j _ => (summ Q hQ _).mul_left _]
  exact sum_congr rfl fun j _ => tsum_mul_left

variable (hQ : ∀ i j, Q i j = Q j i)

/-- ε applied to each coefficient. -/
def Lh (P : PowerSeries (MvPolynomial V ℝ)) : PowerSeries ℝ := PowerSeries.mk fun n => epsL Q hQ (PowerSeries.coeff n P)

@[simp] theorem coeff_Lh (n : ℕ) (P : PowerSeries (MvPolynomial V ℝ)) :
    PowerSeries.coeff n (Lh Q hQ P) = epsL Q hQ (PowerSeries.coeff n P) := PowerSeries.coeff_mk _ _

theorem Lh_add (P P' : PowerSeries (MvPolynomial V ℝ)) : Lh Q hQ (P + P') = Lh Q hQ P + Lh Q hQ P' := by
  ext n; simp

theorem Lh_sub (P P' : PowerSeries (MvPolynomial V ℝ)) : Lh Q hQ (P - P') = Lh Q hQ P - Lh Q hQ P' := by
  ext n; simp

theorem Lh_zero : Lh Q hQ 0 = 0 := by ext n; simp

theorem Lh_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (MvPolynomial V ℝ)) :
    Lh Q hQ (∑ i ∈ s, f i) = ∑ i ∈ s, Lh Q hQ (f i) := by
  ext n; simp

/-- Real series are constants. -/
theorem Lh_real (a : PowerSeries ℝ) (P : PowerSeries (MvPolynomial V ℝ)) :
    Lh Q hQ (PowerSeries.map MvPolynomial.C a * P) = a * Lh Q hQ P := by
  ext n
  simp only [coeff_Lh, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_map]
  refine sum_congr rfl fun p _ => ?_
  rw [MvPolynomial.C_mul', map_smul, smul_eq_mul]

theorem Lh_X (P : PowerSeries (MvPolynomial V ℝ)) : Lh Q hQ (PowerSeries.X * P) = PowerSeries.X * Lh Q hQ P := by
  have h := Lh_real Q hQ PowerSeries.X P
  rwa [PowerSeries.map_X] at h

/-- ∂_j on each coefficient. -/
def pdh (j : V) (P : PowerSeries (MvPolynomial V ℝ)) : PowerSeries (MvPolynomial V ℝ) :=
  PowerSeries.mk fun n => pderiv j (PowerSeries.coeff n P)

@[simp] theorem coeff_pdh (n : ℕ) (j : V) (P : PowerSeries (MvPolynomial V ℝ)) :
    PowerSeries.coeff n (pdh j P) = pderiv j (PowerSeries.coeff n P) := PowerSeries.coeff_mk _ _

theorem pdh_mul (j : V) (P P' : PowerSeries (MvPolynomial V ℝ)) : pdh j (P * P') = pdh j P * P' + P * pdh j P' := by
  ext1 n
  simp only [coeff_pdh, map_add, PowerSeries.coeff_mul, map_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem pdh_one (j : V) : pdh j 1 = 0 := by
  ext1 n; simp only [coeff_pdh, PowerSeries.coeff_one]; split_ifs <;> simp

theorem Lh_stein (i : V) (P : PowerSeries (MvPolynomial V ℝ)) :
    Lh Q hQ (PowerSeries.C (X i) * P) = ∑ j, PowerSeries.C (Q i j) * Lh Q hQ (pdh j P) := by
  ext n
  simp only [coeff_Lh, PowerSeries.coeff_C_mul, map_sum, coeff_pdh]
  exact eps_stein Q hQ i _

/-- t d/dt over any ring. -/
def Dh {A : Type*} [CommRing A] (P : PowerSeries A) : PowerSeries A := PowerSeries.mk fun n => (n : A) * PowerSeries.coeff n P

@[simp] theorem coeff_Dh {A : Type*} [CommRing A] (n : ℕ) (P : PowerSeries A) :
    PowerSeries.coeff n (Dh P) = n * PowerSeries.coeff n P := PowerSeries.coeff_mk _ _

theorem Dh_mul {A : Type*} [CommRing A] (P P' : PowerSeries A) : Dh (P * P') = Dh P * P' + P * Dh P' := by
  ext n
  simp only [coeff_Dh, map_add, PowerSeries.coeff_mul, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp]; push_cast; ring

theorem Dh_Lh (P : PowerSeries (MvPolynomial V ℝ)) : Dh (Lh Q hQ P) = Lh Q hQ (Dh P) := by
  ext n
  simp only [coeff_Dh, coeff_Lh]
  rw [← map_natCast MvPolynomial.C n, MvPolynomial.C_mul', map_smul, smul_eq_mul]

/-! ## The substitution z = t^2 -/

/-- f(t^2). -/
def sq0 (f : PowerSeries ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0

theorem coeff_sq0 (n : ℕ) (f : PowerSeries ℝ) : PowerSeries.coeff n (sq0 f) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 :=
  PowerSeries.coeff_mk _ _

theorem sq0_mul (f g : PowerSeries ℝ) : sq0 (f * g) = sq0 f * sq0 g := by
  ext n
  rw [coeff_sq0, PowerSeries.coeff_mul (φ := sq0 f)]
  simp only [coeff_sq0]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ two_pos, PowerSeries.coeff_mul]
    symm
    refine sum_of_injOn_symm k f g
  · symm
    refine sum_eq_zero fun p hp => ?_
    have := mem_antidiagonal.mp hp
    by_cases h1 : 2 ∣ p.1
    · rw [if_neg (fun h2 => h (this ▸ dvd_add h1 h2)), mul_zero]
    · rw [if_neg h1, zero_mul]
where
  sum_of_injOn_symm (k : ℕ) (f g : PowerSeries ℝ) :
    ∑ p ∈ antidiagonal (2 * k), (if 2 ∣ p.1 then PowerSeries.coeff (p.1 / 2) f else 0) * (if 2 ∣ p.2 then PowerSeries.coeff (p.2 / 2) g else 0) =
      ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g := by
    symm
    refine sum_of_injOn (fun p => (2 * p.1, 2 * p.2)) (fun p _ q _ h => by
      simp only [Prod.mk.injEq] at h; ext <;> omega) (fun p hp => by
      have := mem_antidiagonal.mp hp
      exact Finset.mem_coe.mpr (mem_antidiagonal.mpr (by simp only []; omega))) (fun p hp hq => ?_) (fun p _ => by simp)
    have h := mem_antidiagonal.mp hp
    by_cases h1 : 2 ∣ p.1
    · exfalso
      apply hq
      obtain ⟨a, ha⟩ := h1
      refine ⟨(a, k - a), ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_antidiagonal]; omega
      · ext <;> simp <;> omega
    · rw [if_neg h1, zero_mul]

/-- f(t^2) as a ring map. -/
def sq : PowerSeries ℝ →+* PowerSeries ℝ where
  toFun := sq0
  map_mul' := sq0_mul
  map_one' := by
    ext n; rw [coeff_sq0]; simp only [PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · rw [if_neg h.ne']
      split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
  map_zero' := by ext n; rw [coeff_sq0]; simp
  map_add' f g := by ext n; simp only [coeff_sq0, map_add]; split_ifs <;> simp

theorem coeff_sq (n : ℕ) (f : PowerSeries ℝ) : PowerSeries.coeff n (sq f) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 :=
  coeff_sq0 n f

theorem coeff_sq2 (k : ℕ) (f : PowerSeries ℝ) : PowerSeries.coeff (2 * k) (sq f) = PowerSeries.coeff k f := by
  rw [coeff_sq]; simp

theorem sq_X : sq PowerSeries.X = PowerSeries.X ^ 2 := by
  ext n; rw [coeff_sq, PowerSeries.coeff_X_pow]
  simp only [PowerSeries.coeff_X]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem sq_C (a : ℝ) : sq (PowerSeries.C a) = PowerSeries.C a := by
  ext n; rw [coeff_sq]; simp only [PowerSeries.coeff_C]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem Dh_sq (f : PowerSeries ℝ) : Dh (sq f) = PowerSeries.C 2 * sq (D f) := by
  ext n
  rw [coeff_Dh, PowerSeries.coeff_C_mul, coeff_sq, coeff_sq, coeff_D]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ two_pos]; push_cast; ring
  · simp

end DiagonalFormal
