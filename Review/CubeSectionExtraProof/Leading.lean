module

public import Review.CubeSectionExtraProof.QuasiPoly
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
/-!
# Degree and leading coefficient of an increasing quasi-polynomial
-/
noncomputable section
namespace CubeSections.Quasi
open Finset Filter Polynomial
open scoped Classical Topology

/-- Division by a power picks out one coefficient. -/
lemma tendsto_coeff {p : ℚ[X]} {e : ℕ} (h : p.natDegree ≤ e) :
    Tendsto (fun n : ℕ => p.eval (n:ℚ)/(n:ℚ)^e) atTop (𝓝 (p.coeff e)) := by
  have one (i : ℕ) (hi : i ∈ range (e+1)) :
      Tendsto (fun n : ℕ => p.coeff i*((n:ℚ)^i/(n:ℚ)^e)) atTop
        (𝓝 (p.coeff i*if i = e then 1 else 0)) := by
    refine Tendsto.const_mul _ ?_
    split
    next h =>
      subst h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [div_self (by positivity)]
    next h =>
      have lt : i < e := by have := mem_range.mp hi; omega
      exact (tendsto_pow_div_pow_atTop_zero lt).comp tendsto_natCast_atTop_atTop
  have := tendsto_finsetSum _ one
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range,Nat.lt_succ_self,ite_true] at this
  refine this.congr fun n => ?_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h),Finset.sum_div]
  exact sum_congr rfl fun i _ => by ring

lemma degree_le {p : ℚ[X]} {e : ℕ} {C : ℚ}
    (h : ∀ᶠ n : ℕ in atTop, |p.eval (n:ℚ)| ≤ C*(n:ℚ)^e) : p.natDegree ≤ e := by
  by_contra! lt
  have t := tendsto_coeff (le_refl p.natDegree)
  have z : Tendsto (fun n : ℕ => C*((n:ℚ)^e/(n:ℚ)^p.natDegree)) atTop (𝓝 0) := by
    have := ((tendsto_pow_div_pow_atTop_zero (𝕜 := ℚ) lt).comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa using this
  have : Tendsto (fun n : ℕ => p.eval (n:ℚ)/(n:ℚ)^p.natDegree) atTop (𝓝 0) := by
    have z' := z.neg
    rw [neg_zero] at z'
    have key : ∀ᶠ n : ℕ in atTop, |p.eval (n:ℚ)/(n:ℚ)^p.natDegree| ≤
        C*((n:ℚ)^e/(n:ℚ)^p.natDegree) := by
      filter_upwards [h] with n hn
      rw [abs_div,abs_of_nonneg (show (0:ℚ) ≤ (n:ℚ)^p.natDegree by positivity),← mul_div_assoc]
      exact div_le_div_of_nonneg_right hn (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' z' z
      (key.mono fun n hn => (abs_le.mp hn).1) (key.mono fun n hn => (abs_le.mp hn).2)
  have := tendsto_nhds_unique t this
  rw [coeff_natDegree,leadingCoeff_eq_zero] at this
  simp [this] at lt

/-- An increasing function of exact order `k^e` that is eventually quasi-polynomial: all
the polynomials have degree `e` and the same leading coefficient. -/
theorem same_leading {g : ℕ → ℕ} {P e K : ℕ} (hP : 0 < P) {f : ℕ → ℚ[X]}
    (hf : ∀ᶠ k : ℕ in atTop, (g k : ℚ) = (f (k%P)).eval (k:ℚ))
    (ho : ∀ᶠ k in atTop, (k+1)^e ≤ K*g k ∧ g k ≤ K*(k+1)^e) (mono : Monotone g) :
    (∀ r < P, (f r).natDegree = e ∧ 0 < (f r).leadingCoeff) ∧
      ∀ r < P, ∀ s < P, (f r).leadingCoeff = (f s).leadingCoeff := by
  obtain ⟨p,hp⟩ : ∃ p : ℕ → ℚ[X], ∀ r, p r = (f r).comp (C (P:ℚ)*X + C (r:ℚ)) := ⟨_,fun _ => rfl⟩
  have hP' : (P:ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have lin (r : ℕ) : (C (P:ℚ)*X + C (r:ℚ)).natDegree = 1 := natDegree_linear hP'
  have deg (r : ℕ) : (p r).natDegree = (f r).natDegree := by
    rw [hp,natDegree_comp,lin,mul_one]
  have top (r : ℕ) : Tendsto (fun n => n*P+r) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_right n hP).trans (Nat.le_add_right _ _))
      tendsto_id
  have val (r : ℕ) (hr : r < P) : ∀ᶠ n : ℕ in atTop, (p r).eval (n:ℚ) = g (n*P+r) := by
    filter_upwards [(top r).eventually hf] with n hn
    rw [hn,show (n*P+r)%P = r by rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]]
    rw [hp,eval_comp]
    simp only [eval_add,eval_mul,eval_C,eval_X]
    push_cast
    rw [mul_comm]
  have le (r : ℕ) (hr : r < P) : (p r).natDegree ≤ e := by
    apply degree_le (C := (K*(2*P)^e : ℕ))
    filter_upwards [val r hr,(top r).eventually ho,eventually_gt_atTop 0] with n hn hh h0
    rw [hn,Nat.abs_cast]
    have : n*P+r+1 ≤ 2*P*n := by
      have := Nat.mul_le_mul_right P (show 1 ≤ n from h0)
      nlinarith
    have := hh.2.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left this e))
    rw [mul_pow,← mul_assoc] at this
    exact_mod_cast this
  have pos (r : ℕ) (hr : r < P) : 0 < (p r).coeff e := by
    have t := (tendsto_coeff (le r hr)).const_mul (K:ℚ)
    have : (1:ℚ) ≤ K*(p r).coeff e := by
      refine ge_of_tendsto t ?_
      filter_upwards [val r hr,(top r).eventually ho,eventually_gt_atTop 0] with n hn hh h0
      rw [hn,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
      have : n^e ≤ K*g (n*P+r) := (Nat.pow_le_pow_left (by
        have := Nat.le_mul_of_pos_right n hP
        omega) e).trans hh.1
      exact_mod_cast this
    exact pos_of_mul_pos_right (lt_of_lt_of_le one_pos this) (Nat.cast_nonneg K)
  have eq (r : ℕ) (hr : r < P) : (p r).natDegree = e :=
    le_antisymm (le r hr) (le_natDegree_of_ne_zero (pos r hr).ne')
  have lc (r : ℕ) (hr : r < P) : (p r).coeff e = (f r).leadingCoeff*(P:ℚ)^e := by
    have h1 : (p r).leadingCoeff = (f r).leadingCoeff*(P:ℚ)^(f r).natDegree := by
      rw [hp,leadingCoeff_comp (by rw [lin]; exact one_ne_zero),leadingCoeff_linear hP']
    rwa [leadingCoeff,eq r hr,← deg r,eq r hr] at h1
  refine ⟨fun r hr => ⟨(deg r).symm.trans (eq r hr),?_⟩,?_⟩
  · have := pos r hr
    rw [lc r hr] at this
    exact pos_of_mul_pos_left this (by positivity)
  have half : ∀ r < P, ∀ s < P, (p r).coeff e ≤ (p s).coeff e := by
    intro r hr s hs
    have t1 := tendsto_coeff (le r hr)
    -- compare with the next round of residues
    let q : ℚ[X] := (p s).comp (X + C 1)
    have hq : q.natDegree = e := by
      unfold q
      rw [natDegree_comp,natDegree_X_add_C,mul_one,eq s hs]
    have cq : q.coeff e = (p s).coeff e := by
      have h1 : q.leadingCoeff = (p s).leadingCoeff := by
        unfold q
        rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),leadingCoeff_X_add_C]
        simp
      rwa [leadingCoeff,leadingCoeff,hq,eq s hs] at h1
    have t2 := tendsto_coeff hq.le
    rw [cq] at t2
    refine le_of_tendsto_of_tendsto t1 t2 ?_
    filter_upwards [val r hr,(tendsto_add_atTop_nat 1).eventually (val s hs)] with n h1 h2
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h3 : q.eval (n:ℚ) = (p s).eval ((n+1:ℕ):ℚ) := by
      unfold q
      rw [eval_comp]
      simp
    rw [h1,h3,h2]
    exact_mod_cast mono (show n*P+r ≤ (n+1)*P+s by rw [add_mul,one_mul]; omega)
  intro r hr s hs
  have h := le_antisymm (half r hr s hs) (half s hs r hr)
  rw [lc r hr,lc s hs] at h
  exact mul_right_cancel₀ (pow_ne_zero e hP') h

end CubeSections.Quasi
