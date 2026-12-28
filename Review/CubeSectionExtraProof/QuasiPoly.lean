module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
# Functions that are eventually a polynomial on each residue class
-/
noncomputable section
namespace CubeSections.Quasi
open Finset Filter Polynomial
open scoped Classical

/-- Eventually one polynomial on each residue class of a modulus. -/
def IsQuasi (g : ℕ → ℚ) : Prop :=
  ∃ P > 0, ∃ f : ℕ → ℚ[X], ∀ᶠ k : ℕ in atTop, g k = (f (k%P)).eval (k:ℚ)

variable {g h : ℕ → ℚ}

lemma IsQuasi.congr (hg : IsQuasi g) (e : ∀ᶠ k in atTop, h k = g k) : IsQuasi h := by
  obtain ⟨P,hP,f,hf⟩ := hg
  exact ⟨P,hP,f,(e.and hf).mono fun k hk => hk.1.trans hk.2⟩

lemma IsQuasi.zero : IsQuasi fun _ => 0 := ⟨1,one_pos,fun _ => 0,.of_forall fun k => by simp⟩

lemma IsQuasi.linear (hg : IsQuasi g) (hh : IsQuasi h) (c : ℚ) : IsQuasi fun k => g k + c*h k := by
  obtain ⟨P,hP,f,hf⟩ := hg
  obtain ⟨R,hR,e,he⟩ := hh
  refine ⟨P*R,Nat.mul_pos hP hR,fun r => f (r%P) + C c*e (r%R),(hf.and he).mono fun k hk => ?_⟩
  simp only [hk.1,hk.2,Nat.mod_mul_right_mod,Nat.mod_mul_left_mod,eval_add,eval_mul,eval_C]

lemma IsQuasi.add (hg : IsQuasi g) (hh : IsQuasi h) : IsQuasi fun k => g k + h k := by
  simpa using hg.linear hh 1

lemma IsQuasi.sub (hg : IsQuasi g) (hh : IsQuasi h) : IsQuasi fun k => g k - h k := by
  simpa [sub_eq_add_neg] using hg.linear hh (-1)

/-- A polynomial with prescribed differences at distance `q`. -/
lemma antidifference (p : ℚ[X]) {q : ℚ} (hq : q ≠ 0) :
    ∃ s : ℚ[X], ∀ x, s.eval x - s.eval (x-q) = p.eval x := by
  have mono (n : ℕ) : ∃ s : ℚ[X], ∀ x, s.eval x - s.eval (x-q) = x^n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      choose! t ht using ih
      let c (i : ℕ) : ℚ := (-q)^(n+1-i)*((n+1).choose i)
      refine ⟨C (1/((n+1)*q))*(X^(n+1) + ∑ i ∈ range n, C (c i)*t i),fun x => ?_⟩
      have hs : ∑ i ∈ range n, c i*(t i).eval x - ∑ i ∈ range n, c i*(t i).eval (x-q) =
          ∑ i ∈ range n, x^i*c i := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [← mul_sub,ht i (mem_range.mp hi),mul_comm]
      have hb : (x-q)^(n+1) = ∑ i ∈ range n, x^i*c i + x^n*((-q)*(n+1)) + x^(n+1) := by
        rw [sub_eq_add_neg,add_pow,sum_range_succ,sum_range_succ]
        simp [c,mul_assoc]
      have hn : ((n:ℚ)+1)*q ≠ 0 := mul_ne_zero (by positivity) hq
      simp only [eval_mul,eval_C,eval_add,eval_pow,eval_X,eval_finsetSum]
      rw [← mul_sub,div_mul_eq_mul_div,one_mul,div_eq_iff hn]
      linear_combination hs - hb
  choose t ht using mono
  refine ⟨∑ i ∈ p.support, C (p.coeff i)*t i,fun x => ?_⟩
  simp only [eval_finsetSum,eval_mul,eval_C]
  rw [← sum_sub_distrib,eval_eq_sum,Polynomial.sum]
  exact sum_congr rfl fun i _ => by rw [← mul_sub,ht]

lemma IsQuasi.shift (hg : IsQuasi g) (a : ℕ) : IsQuasi fun k => g (k-a) := by
  obtain ⟨P,hP,f,hf⟩ := hg
  obtain ⟨K,hK⟩ := eventually_atTop.mp hf
  refine ⟨P,hP,fun r => (f ((r+P*a-a)%P)).comp (X - C (a:ℚ)),?_⟩
  filter_upwards [eventually_ge_atTop (K+a)] with k hk
  rw [hK _ (by omega),eval_comp]
  have e : (k-a)%P = (k%P+P*a-a)%P := by
    have h1 : a ≤ P*a := Nat.le_mul_of_pos_left a hP
    have h2 : k-a+P*a = k%P+P*a-a+P*(k/P) := by have := Nat.mod_add_div k P; omega
    rw [← Nat.add_mul_mod_self_left (k-a) P a,h2,Nat.add_mul_mod_self_left]
  rw [e]
  congr 1
  simp only [eval_sub,eval_X,eval_C]
  rw [Nat.cast_sub (by omega)]

/-- Sums along an arithmetic progression. -/
theorem IsQuasi.sum {a : ℕ} (ha : 0 < a) (hh : IsQuasi h)
    (e : ∀ᶠ k in atTop, g k = g (k-a) + h k) : IsQuasi g := by
  obtain ⟨P,hP,f,hf⟩ := hh
  obtain ⟨K,hK⟩ := eventually_atTop.mp (e.and hf)
  let Q := a*P
  have hQ : 0 < Q := Nat.mul_pos ha hP
  have tele (n : ℕ) : ∀ k ≥ K+n*a, g k = g (k-n*a) + ∑ j ∈ range n, h (k-j*a) := by
    induction n with
    | zero => intro k _; simp
    | succ n ih =>
      intro k hk
      rw [add_mul,one_mul] at hk ⊢
      rw [ih k (by omega),sum_range_succ,(hK (k-n*a) (by omega)).1,Nat.sub_sub]
      ring
  let p (r : ℕ) : ℚ[X] := ∑ j ∈ range P, (f ((r+Q-j*a)%P)).comp (X - C ((j*a:ℕ):ℚ))
  have step : ∀ k ≥ K+Q, g k = g (k-Q) + (p (k%Q)).eval (k:ℚ) := by
    intro k hk
    rw [tele P k (by rwa [mul_comm P a]),mul_comm P a]
    congr 1
    simp only [p,eval_finsetSum,eval_comp,eval_sub,eval_X,eval_C]
    refine sum_congr rfl fun j hj => ?_
    have hj : j*a + a ≤ Q := by
      have := Nat.mul_le_mul_right a (mem_range.mp hj)
      rw [Nat.succ_mul] at this
      rwa [show Q = P*a from mul_comm _ _]
    rw [(hK (k-j*a) (by omega)).2,Nat.cast_sub (by omega)]
    have : (k-j*a)%P = (k%Q+Q-j*a)%P := by
      have h1 := Nat.mod_add_div k Q
      have h3 : 1 ≤ k/Q := (Nat.one_le_div_iff hQ).mpr (by omega)
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' h3
      have h2 : k-j*a = k%Q+Q-j*a+P*(a*n) := by
        rw [hn,mul_add,mul_one] at h1
        have : Q*n = P*(a*n) := by unfold Q; ring
        omega
      rw [h2,Nat.add_mul_mod_self_left]
    rw [this]
  choose s hs using fun r => antidifference (p r) (q := (Q:ℚ)) (by exact_mod_cast hQ.ne')
  let D (k : ℕ) := g k - (s (k%Q)).eval (k:ℚ)
  have per : ∀ k ≥ K+Q, D k = D (k-Q) := by
    intro k hk
    have m : (k-Q)%Q = k%Q := by
      conv_rhs => rw [← Nat.sub_add_cancel (show Q ≤ k by omega)]
      rw [Nat.add_mod_right]
    unfold D
    rw [m,step k hk,Nat.cast_sub (by omega)]
    linear_combination -hs (k%Q) k
  let K' := Q*(K+1)
  have hK' : K ≤ K' := by
    have := Nat.le_mul_of_pos_left (K+1) hQ
    omega
  have down (k : ℕ) : k ≥ K' → D k = D (K'+k%Q) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases lt : k < K'+Q
      · congr 1
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
        have : (K'+r)%Q = r := by
          rw [Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · rw [per k (by omega),ih (k-Q) (by omega) (by omega)]
        congr 2
        conv_rhs => rw [← Nat.sub_add_cancel (show Q ≤ k by omega)]
        rw [Nat.add_mod_right]
  refine ⟨Q,hQ,fun r => s r + C (D (K'+r)),?_⟩
  filter_upwards [eventually_ge_atTop K'] with k hk
  rw [eval_add,eval_C,← down k hk]
  unfold D
  ring

end CubeSections.Quasi
