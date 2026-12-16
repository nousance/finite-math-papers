module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Arbitrarily large primes dividing polynomial values

The progression argument in Schur's theorem only needs the finiteness of the fibres
of a nonconstant polynomial. The coefficient ring here is the ordinary integers.
-/

namespace JSS

open Filter Polynomial

/-- A nonconstant integral polynomial has a zero modulo some prime above any bound. -/
theorem exists_large_prime_dvd_eval (f : ℤ[X]) (hf : f.natDegree ≠ 0) (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ ∃ x : ℤ, (q : ℤ) ∣ f.eval x := by
  have h : Tendsto f.eval cofinite cofinite :=
    (tendstoCofinite_iff _).mp (f.tendstoCofinite_of_natDegree_ne_zero hf)
  obtain ⟨a, ha⟩ := (h.eventually (eventually_cofinite_ne 0)).exists
  let d := f.eval a * (B.factorial : ℤ)
  have hd : d ≠ 0 := mul_ne_zero ha (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _))
  let u (n : ℤ) := a + d * n
  have hu : Function.Injective u :=
    fun _ _ hxy ↦ mul_left_cancel₀ hd (add_left_cancel hxy)
  have ht := h.comp hu.tendsto_cofinite
  obtain ⟨n, hn, hn'⟩ := (ht.eventually
    ((eventually_cofinite_ne (f.eval a)).and (eventually_cofinite_ne (-f.eval a)))).exists
  have hdiv : d ∣ f.eval (u n) - f.eval a := by
    apply dvd_trans _ (Polynomial.sub_dvd_eval_sub _ _ f)
    exact ⟨n, by simp [u]⟩
  obtain ⟨k, hk⟩ := hdiv
  let w : ℤ := 1 + (B.factorial : ℤ) * k
  have hfac : f.eval (u n) = f.eval a * w := by
    rw [sub_eq_iff_eq_add.mp hk]
    dsimp [d, w]
    ring
  have hw : w.natAbs ≠ 1 := by
    intro he
    rcases Int.natAbs_eq_iff.mp he with hw | hw
    · exact hn (by simpa only [Function.comp_apply, hw, Nat.cast_one, mul_one] using hfac)
    · exact hn' (by simpa only [Function.comp_apply, hw, Nat.cast_one, mul_neg, mul_one] using hfac)
  obtain ⟨q, hq, hqw⟩ := Nat.exists_prime_and_dvd hw
  have hqw' : (q : ℤ) ∣ w := Int.ofNat_dvd_left.mpr hqw
  refine ⟨q, hq, ?_, u n, by rw [hfac]; exact dvd_mul_of_dvd_right hqw' _⟩
  by_contra! hle
  have hqf : (q : ℤ) ∣ (B.factorial : ℤ) := by
    exact_mod_cast Nat.dvd_factorial hq.pos hle
  have hdvd : (q : ℤ) ∣ 1 := by
    simpa [w] using dvd_sub hqw' (dvd_mul_of_dvd_left hqf k)
  exact hq.not_dvd_one (by exact_mod_cast hdvd)

end JSS
