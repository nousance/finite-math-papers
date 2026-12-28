module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-! # Theorem 11.5, Step 4: the product determines the exponents

For `1 ≤ m_1 < ⋯ < m_h` the number `2^e ∏ (2^(m_l) + 1)` determines `e` and the `m_l`: the product is odd, and
modulo `2^(m_1 + 1)` it is `2^(m_1) + 1`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset

theorem prod_mod {ι : Type} (T : Finset ι) (m : ι → ℕ) (a : ℕ) (h : ∀ i ∈ T, a ≤ m i) :
    ∏ i ∈ T, (2^(m i) + 1) ≡ 1 [MOD 2^a] := by
  refine Finset.prod_induction _ (fun x => x ≡ 1 [MOD 2^a]) (fun x y hx hy => ?_) (Nat.ModEq.refl 1) ?_
  · simpa using hx.mul hy
  · intro i hi
    have : 2^(m i) ≡ 0 [MOD 2^a] := (Nat.modEq_zero_iff_dvd).2 (pow_dvd_pow 2 (h i hi))
    simpa using this.add_right 1

theorem first_le {h : ℕ} {m m' : Fin (h+1) → ℕ} (hm : StrictMono m) (hm' : StrictMono m')
    (hP : ∏ l, (2^(m l) + 1) = ∏ l, (2^(m' l) + 1)) : m' 0 ≤ m 0 := by
  by_contra hlt
  push Not at hlt
  have h1 : ∏ l, (2^(m' l) + 1) ≡ 1 [MOD 2^(m 0 + 1)] :=
    prod_mod _ m' _ fun l _ => hlt.trans_le (hm'.monotone (Fin.zero_le l))
  have h2 : ∏ l : Fin h, (2^(m l.succ) + 1) ≡ 1 [MOD 2^(m 0 + 1)] :=
    prod_mod _ (fun l => m l.succ) _ fun l _ => hm (Fin.succ_pos l)
  rw [← hP, Fin.prod_univ_succ] at h1
  have h3 : 2^(m 0) + 1 ≡ 1 [MOD 2^(m 0 + 1)] := by
    have := (h2.mul_left (2^(m 0) + 1)).symm.trans h1
    simpa using this
  have h4 : 2^(m 0) ≡ 0 [MOD 2^(m 0 + 1)] := Nat.ModEq.add_right_cancel' 1 (by simpa using h3)
  have h5 := Nat.le_of_dvd (by positivity) ((Nat.modEq_zero_iff_dvd).1 h4)
  exact absurd ((Nat.pow_le_pow_iff_right (by norm_num)).1 h5) (by omega)

theorem prod_injective : ∀ {h : ℕ} {m m' : Fin h → ℕ}, StrictMono m → StrictMono m' →
    ∏ l, (2^(m l) + 1) = ∏ l, (2^(m' l) + 1) → m = m'
  | 0, _, _, _, _, _ => funext fun l => l.elim0
  | h+1, m, m', hm, hm', hP => by
    have h0 : m 0 = m' 0 := le_antisymm (first_le hm' hm hP.symm) (first_le hm hm' hP)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, h0] at hP
    have ht := prod_injective (m := fun l => m l.succ) (m' := fun l => m' l.succ)
      (fun a b hab => hm (Fin.succ_lt_succ_iff.2 hab)) (fun a b hab => hm' (Fin.succ_lt_succ_iff.2 hab))
      (Nat.eq_of_mul_eq_mul_left (by positivity) hP)
    funext l
    refine Fin.cases h0 (fun i => congrFun ht i) l

theorem exponent_le {e e' P P' : ℕ} (hP' : Odd P') (h : 2^e * P = 2^e' * P') : e ≤ e' := by
  have h1 : 2^e ∣ 2^e' * P' := ⟨P, h.symm⟩
  have h2 : Nat.Coprime (2^e) P' := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hP')
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (h2.dvd_of_dvd_mul_right h1)

/-- Step 4: `2^e ∏ (2^(m_l) + 1)` determines `e` and `m_1 < ⋯ < m_h`. -/
theorem decode {h : ℕ} {m m' : Fin h → ℕ} (hm : StrictMono m) (hm' : StrictMono m')
    (h1 : ∀ l, 1 ≤ m l) (h1' : ∀ l, 1 ≤ m' l) {e e' : ℕ}
    (hP : 2^e * ∏ l, (2^(m l) + 1) = 2^e' * ∏ l, (2^(m' l) + 1)) : e = e' ∧ m = m' := by
  have odd : ∀ {n : Fin h → ℕ}, (∀ l, 1 ≤ n l) → Odd (∏ l, (2^(n l) + 1)) := by
    intro n hn
    have := prod_mod univ n 1 fun l _ => hn l
    rw [Nat.odd_iff]
    simpa [Nat.ModEq] using this
  have he : e = e' := le_antisymm (exponent_le (odd h1') hP) (exponent_le (odd h1) hP.symm)
  subst he
  exact ⟨rfl, prod_injective hm hm' (Nat.eq_of_mul_eq_mul_left (by positivity) hP)⟩

end FiniteMath.Verification.CubeSectionLanguages.Lang
