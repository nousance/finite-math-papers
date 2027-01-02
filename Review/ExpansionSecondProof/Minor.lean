module

public import Review.ExpansionSecondProof.Removal
public import Review.ExpansionSecondProof.Orders
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Maximal minors and the number of orders at one matrix -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Filter Topology Matrix
open scoped Classical Nat

variable {m : ℕ}

/-- The maximal minor without column i. -/
def minorZ (B : Fin m → Fin (m+1) → Fin 5) (i : Fin (m+1)) : ℤ :=
  ((matZ B).submatrix id i.succAbove).det

theorem minorZ_congr {B B' : Fin m → Fin (m+1) → Fin 5} {i : Fin (m+1)}
    (h : ∀ j, j ≠ i → col B j = col B' j) : minorZ B i = minorZ B' i := by
  unfold minorZ
  congr 1
  ext a b
  simp only [matZ, submatrix_apply, of_apply, id]
  rw [show B a (i.succAbove b) = B' a (i.succAbove b) from
    congrFun (h _ (Fin.succAbove_ne i b)) a]

theorem dvd_of_mul_dvd {q : ℕ} {v : Fin m → ℤ} (hv : PrimZ q v) {d : ℤ}
    (h : ∀ i, (q : ℤ) ∣ d * v i) : (q : ℤ) ∣ d := by
  let g := univ.gcd fun i => (v i).natAbs
  have h₁ : q ∣ d.natAbs * g := by
    have h₂ : q ∣ univ.gcd fun i => d.natAbs * (v i).natAbs := by
      refine dvd_gcd fun i _ => ?_
      rw [← Int.natAbs_mul, ← Int.natCast_dvd]
      exact h i
    rwa [Finset.gcd_mul_left, normalize_eq] at h₂
  have hc : Nat.Coprime q g := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨i, hi⟩ := hv p hp (hpd.trans (Nat.gcd_dvd_left _ _))
    apply hi
    rw [Int.natCast_dvd]
    exact (hpd.trans (Nat.gcd_dvd_right _ _)).trans (gcd_dvd (mem_univ i))
  rw [Int.natCast_dvd]
  exact hc.dvd_of_dvd_mul_right h₁

/-- An order at the other columns divides the minor. -/
theorem dvd_minor {q : ℕ} {B : Fin m → Fin (m+1) → Fin 5} {i : Fin (m+1)} {v : Fin m → ℤ}
    (hv : PrimZ q v) (h : ∀ j, j ≠ i → (q : ℤ) ∣ dot v (col B j)) : (q : ℤ) ∣ minorZ B i := by
  set S := (matZ B).submatrix id i.succAbove with hS
  have h₁ : ∀ j, (q : ℤ) ∣ (v ᵥ* S) j := by
    intro j
    refine (h _ (Fin.succAbove_ne i j)).trans (dvd_of_eq ?_)
    simp [vecMul, dotProduct, hS, matZ, dot, col]
  apply dvd_of_mul_dvd hv
  intro a
  have h₂ : (v ᵥ* S) ᵥ* S.adjugate = S.det • v := by
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
  have h₃ := congrFun h₂ a
  rw [Pi.smul_apply, smul_eq_mul] at h₃
  change (q : ℤ) ∣ S.det * v a
  rw [← h₃]
  change (q : ℤ) ∣ ∑ j, (v ᵥ* S) j * S.adjugate j a
  exact dvd_sum fun j _ => Dvd.dvd.mul_right (h₁ j) _

theorem fullRow_eq_zero {B : Fin m → Fin (m+1) → Fin 5} (hB : FullRow B) {z : Fin m → ℤ}
    (h : ∀ j, dot z (col B j) = 0) : z = 0 := by
  have h₁ : (fun i => (z i : ℚ)) = 0 := by
    apply hB
    change _ ᵥ* _ = _ ᵥ* _
    rw [zero_vecMul]
    funext j
    have := congrArg (Int.cast : ℤ → ℚ) (h j)
    simpa [vecMul, dotProduct, matZ, dot, col] using this
  funext i
  have := congrFun h₁ i
  rw [Pi.zero_apply] at this ⊢
  exact_mod_cast this

/-- A column with a nonzero coefficient in a rational relation can be removed. -/
theorem minor_ne_zero {B : Fin m → Fin (m+1) → Fin 5} (hB : FullRow B) {i : Fin (m+1)}
    {k : Fin (m+1) → ℤ} (hk : ∀ a, dot k (B a) = 0) (hki : k i ≠ 0) : minorZ B i ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hz'⟩ := exists_vecMul_eq_zero_iff.mpr h0
  have h₁ : ∀ j, j ≠ i → dot z (col B j) = 0 := by
    intro j hj
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
    have := congrFun hz' a
    simpa [vecMul, dotProduct, matZ, dot, col] using this
  have h₂ := dot_dot B z k
  simp only [hk, mul_zero, sum_const_zero] at h₂
  rw [sum_eq_single i (fun j _ hj => by rw [h₁ j hj, mul_zero]) (by simp)] at h₂
  have h₃ : dot z (col B i) = 0 := (mul_eq_zero.mp h₂.symm).resolve_left hki
  apply hz
  apply fullRow_eq_zero hB
  intro j
  by_cases hj : j = i
  · rw [hj]; exact h₃
  · exact h₁ j hj

theorem exists_minor {B : Fin m → Fin (m+1) → Fin 5} (hB : FullRow B) : ∃ i, minorZ B i ≠ 0 := by
  obtain ⟨k, hk, hp⟩ := exists_kernel (Nat.lt_succ_self m) B
  obtain ⟨i, hi⟩ := hp 2 Nat.prime_two
  exact ⟨i, minor_ne_zero hB hk fun h => hi (h ▸ dvd_zero _)⟩

/-- A nonzero minor gives full row rank. -/
theorem fullRow_of_minor {B : Fin m → Fin (m+1) → Fin 5} {i : Fin (m+1)} (h : minorZ B i ≠ 0) :
    FullRow B := by
  intro u u' huu
  set S := (matZ B).submatrix id i.succAbove with hS
  have hdet : (S.map (Int.castRingHom ℚ)).det ≠ 0 := by
    have : (S.map (Int.castRingHom ℚ)).det = ((S.det : ℤ) : ℚ) :=
      ((Int.castRingHom ℚ).map_det S).symm
    rw [this]
    exact_mod_cast h
  have h₁ : u ᵥ* S.map (Int.castRingHom ℚ) = u' ᵥ* S.map (Int.castRingHom ℚ) := by
    funext j
    have := congrFun huu (i.succAbove j)
    simpa [vecMul, dotProduct, hS] using this
  by_contra hne
  apply hdet
  refine exists_vecMul_eq_zero_iff.mp ⟨u - u', sub_ne_zero.mpr hne, ?_⟩
  rw [sub_vecMul, h₁, sub_self]

theorem minor_le (B : Fin m → Fin (m+1) → Fin 5) (i : Fin (m+1)) :
    ((minorZ B i).natAbs : ℝ) ≤ (2*m)^m := by
  have h := det_le (A := (matZ B).submatrix id i.succAbove) (abv := AbsoluteValue.abs) (x := 2)
    fun a b => abs_val_le _
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  have h₁ : (minorZ B i).natAbs ≤ m ! * 2 ^ m := by
    zify; exact h
  have h₂ : m ! ≤ m ^ m := Nat.factorial_le_pow m
  calc ((minorZ B i).natAbs : ℝ) ≤ ((m^m * 2^m : ℕ) : ℝ) := by
        exact_mod_cast h₁.trans (Nat.mul_le_mul_right _ h₂)
    _ = _ := by push_cast; rw [mul_pow, mul_comm]

/-- The number of orders dividing one minor is subexponential. -/
theorem eventually_large_orders {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (D : ℕ)
    (B : Fin m → Fin (m+1) → Fin 5) (i : Fin (m+1)), minorZ B i ≠ 0 → ∀ T : Finset ℕ,
    (∀ q ∈ T, Large D m q ∧ (q : ℤ) ∣ minorZ B i) → (T.card : ℝ) ≤ Real.exp (ε * m) := by
  filter_upwards [eventually_orders 0.62 (by norm_num) ε hε] with m h D B i hi T hT
  have hn : (minorZ B i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hi
  refine le_trans ?_ (h _ hn (minor_le B i))
  have hsub : T ⊆ ((minorZ B i).natAbs.divisors.filter fun q : ℕ => (q : ℝ) ≤ Real.exp (0.62*m)) ∪
      (minorZ B i).natAbs.primeFactors := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := hT q hq
    rw [Int.natCast_dvd] at h₂
    rcases h₁.prime_or_le with hp | hle
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, h₂, hn⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₂, hn⟩, hle⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

end FiniteMath.SecondTerm
end
