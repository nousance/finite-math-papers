module

public import Review.SquaresSharpProof.Crowd
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-! # The maxima Q_P(r) -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt
open scoped Classical

def Qs {n : ℕ} (a : Fin n → ℤ) (r P : ℕ) : Set ℕ := {e | ∃ c : ℤ, r ≤ #{i | (P : ℤ) ^ e ∣ a i - c}}
def Qe {n : ℕ} (a : Fin n → ℤ) (r P : ℕ) : ℕ := sSup (Qs a r P)

lemma Qs_bound {n r P : ℕ} {a : Fin n → ℤ} (inj : Function.Injective a) (r2 : 2 ≤ r) {e : ℕ} (he : e ∈ Qs a r P) : P ^ e ≤ ∑ i, ∑ j, (a i - a j).natAbs := by
  obtain ⟨c, hc⟩ := he
  obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.1 (by omega : 1 < #{i | (P : ℤ) ^ e ∣ a i - c})
  have d : (P : ℤ) ^ e ∣ a i - a j := by
    have : a i - a j = (a i - c) - (a j - c) := by ring
    rw [this]; exact dvd_sub (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have h1 : P ^ e ≤ (a i - a j).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 fun h => ij (inj h))) (by
    rw [← Int.natCast_dvd]; exact_mod_cast d)
  refine h1.trans ((single_le_sum (f := fun j => (a i - a j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ?_)
  exact single_le_sum (f := fun i => ∑ j, (a i - a j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem Qe_greatest {n r P : ℕ} {a : Fin n → ℤ} (inj : Function.Injective a) (r2 : 2 ≤ r) (rn : r ≤ n) (hP : P.Prime) : IsGreatest (Qs a r P) (Qe a r P) := by
  have b : BddAbove (Qs a r P) := ⟨∑ i, ∑ j, (a i - a j).natAbs, fun e he => (Nat.lt_pow_self hP.one_lt).le.trans (Qs_bound inj r2 he)⟩
  have ne : (Qs a r P).Nonempty := ⟨0, 0, by simp [rn]⟩
  exact ⟨Nat.sSup_mem ne b, fun e he => le_csSup b he⟩

theorem Q_finite {n r : ℕ} {a : Fin n → ℤ} (inj : Function.Injective a) (r2 : 2 ≤ r) (rn : r ≤ n) : {P : ℕ | P.Prime ∧ 1 < P ^ Qe a r P}.Finite := by
  refine (Set.finite_Iic (∑ i, ∑ j, (a i - a j).natAbs)).subset fun P hP => ?_
  obtain ⟨pP, h⟩ := hP
  have e0 : Qe a r P ≠ 0 := by intro h0; rw [h0, pow_zero] at h; omega
  exact (Nat.le_self_pow e0 P).trans (Qs_bound inj r2 (Qe_greatest inj r2 rn pP).1)

theorem Q_sum {n r : ℕ} {a : Fin n → ℤ} (inj : Function.Injective a) (r2 : 2 ≤ r) (rn : r ≤ n) {B : ℝ} (h : Crowd a r B) :
    ∑ᶠ P ∈ {P : ℕ | P.Prime}, Real.log ((P ^ Qe a r P : ℕ) : ℝ) ≤ B := by
  let S := (Q_finite inj r2 rn).toFinset
  have e : ∑ᶠ P ∈ {P : ℕ | P.Prime}, Real.log ((P ^ Qe a r P : ℕ) : ℝ) = ∑ P ∈ S, Real.log ((P ^ Qe a r P : ℕ) : ℝ) := by
    apply finsum_mem_eq_sum_of_inter_support_eq
    ext P
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, mem_coe, S, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ?_⟩, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩⟩
    by_contra hc
    have : P ^ Qe a r P = 1 := le_antisymm (not_lt.1 hc) (pow_pos h1.pos _)
    rw [this] at h2; simp at h2
  rw [e]
  refine le_trans (le_of_eq (sum_congr rfl fun P _ => ?_)) (h S (Qe a r) fun P hP => ?_)
  · push_cast; rw [Real.log_pow]
  · have hP := (Set.Finite.mem_toFinset _).1 hP
    refine ⟨hP.1, ?_⟩
    obtain ⟨c, hc⟩ := (Qe_greatest inj r2 rn hP.1).1
    exact ⟨c, by push_cast; exact hc⟩

theorem crowd_answer {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ ∃ r : ℕ, r0 n ≤ r ∧ r ≤ n ∧
    ¬ ((∀ P : ℕ, P.Prime → IsGreatest (Qs u r P) (Qe u r P)) ∧ {P : ℕ | P.Prime ∧ 1 < P ^ Qe u r P}.Finite ∧ ∑ᶠ P ∈ {P : ℕ | P.Prime}, Real.log ((P ^ Qe u r P : ℕ) : ℝ) ≤ VV n r * (1 + Real.log (VV n r))) := by
  obtain ⟨n₂, H2⟩ := sizes 1000 (by norm_num)
  refine negl_mono (crowd_rare hη hη1) (max n₂ 2) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨u, hu, r, r1, rn, h⟩ := hE
  refine ⟨u, hu, r, r1, rn, fun hC => h ?_⟩
  have inj := SquaresLn.rel_injective (by omega) reg (core_good (by omega) ha core) hu
  have r2 : 2 ≤ r := by
    refine le_trans ?_ r1
    have l0 := (H2 n (by omega)).1
    have : 1 < r0 n := Nat.lt_ceil.2 (by push_cast; linarith [le_self_pow₀ (show 1 ≤ Real.log n by linarith) (show 20 ≠ 0 by norm_num)])
    omega
  exact ⟨fun P hP => Qe_greatest inj r2 rn hP, Q_finite inj r2 rn, Q_sum inj r2 rn hC⟩

end SquaresSh
