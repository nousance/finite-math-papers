module

public import Review.LostSampleProof.Pairs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Means of increasing functions of a binomial count
-/

noncomputable section
open Finset
open scoped Classical
namespace LostMove
open LostSample

variable {X : Type*} [Fintype X]
set_option linter.unusedSectionVars false

theorem draws_insert (P : X → ℝ) {K : ℕ} (i : Fin (K+1)) (x : X) (z : Fin K → X) :
    draws P (i.insertNth x z : Fin (K+1) → X) = P x * draws P z := by
  simp [draws, Fin.prod_univ_succAbove _ i]

theorem sum_insert {K : ℕ} (i : Fin (K+1)) (F : (Fin (K+1) → X) → ℝ) :
    ∑ z, F z = ∑ x, ∑ z : Fin K → X, F (i.insertNth x z) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (K+1) => X) i).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Second moment of a sum of centred terms. -/
theorem square_mean {P : X → ℝ} (P1 : ∑ x, P x = 1) {u : X → ℝ} (u0 : ∑ x, P x * u x = 0) :
    ∀ (K : ℕ) (c : ℝ), ∑ z : Fin K → X, draws P z * (c + ∑ l, u (z l))^2 =
      c^2 + K * ∑ x, P x * u x ^ 2 := by
  intro K
  induction K with
  | zero => intro c; simp [draws]
  | succ K ih =>
    intro c
    rw [sum_insert 0]
    have e (x) : ∑ z : Fin K → X, draws P (Fin.insertNth 0 x z : Fin (K+1) → X) *
        (c + ∑ l, u ((Fin.insertNth 0 x z : Fin (K+1) → X) l))^2 =
        P x * ((c + u x)^2 + K * ∑ x, P x * u x ^ 2) := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [draws_insert, Fin.sum_univ_succAbove _ 0]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    simp only [e]
    have e2 (x) : P x * ((c + u x)^2 + K * ∑ x, P x * u x ^ 2) =
        P x * (c^2 + K * ∑ x, P x * u x ^ 2) + 2 * c * (P x * u x) + P x * u x^2 := by ring
    simp only [e2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P1, u0]
    push_cast
    ring

/-- The same weighted by a count. -/
theorem weighted_square {P : X → ℝ} (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) {u a : X → ℝ}
    (u0 : ∑ x, P x * u x = 0) (u1 : ∀ x, u x ^ 2 ≤ 1) (a0 : ∀ x, 0 ≤ a x) (K : ℕ) :
    ∑ z : Fin K → X, draws P z * ((∑ i, a (z i)) * (∑ l, u (z l))^2) ≤ K * K * ∑ x, P x * a x := by
  rcases K with _ | K
  · simp
  have one (i : Fin (K+1)) : ∑ z : Fin (K+1) → X, draws P z * (a (z i) * (∑ l, u (z l))^2) ≤
      ((K+1 : ℕ):ℝ) * ∑ x, P x * a x := by
    rw [sum_insert i]
    have e (x) : ∑ z : Fin K → X, draws P (i.insertNth x z : Fin (K+1) → X) *
        (a ((i.insertNth x z : Fin (K+1) → X) i) *
          (∑ l, u ((i.insertNth x z : Fin (K+1) → X) l))^2) =
        P x * a x * (u x^2 + K * ∑ x, P x * u x ^ 2) := by
      rw [← square_mean P1 u0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [draws_insert, Fin.sum_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    simp only [e]
    have v : ∑ x, P x * u x ^ 2 ≤ 1 := by
      rw [← P1]
      exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (P0 x) (u1 x)
    have r : ((K+1 : ℕ):ℝ) * ∑ x, P x * a x = ∑ x, ((K+1 : ℕ):ℝ) * (P x * a x) := Finset.mul_sum _ _ _
    rw [r]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm ((K+1 : ℕ):ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (P0 x) (a0 x))
    have := mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ K)
    push_cast
    linarith [u1 x]
  calc _ = ∑ i : Fin (K+1), ∑ z : Fin (K+1) → X, draws P z * (a (z i) * (∑ l, u (z l))^2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ ∑ _i : Fin (K+1), ((K+1 : ℕ):ℝ) * ∑ x, P x * a x := Finset.sum_le_sum fun i _ => one i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Number of draws in a set. -/
def hits {K : ℕ} (A : X → Prop) (z : Fin K → X) : ℕ := (univ.filter fun t => A (z t)).card

/-- The law of one coin. -/
def coin (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

/-- Mean of F at a binomial count. -/
def response (K : ℕ) (F : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ z : Fin K → Bool, draws (coin x) z * F (hits (· = true) z)

/-- The number of hits of any set is binomial. -/
theorem response_eq (P : X → ℝ) (P1 : ∑ x, P x = 1) (A : X → Prop) (K : ℕ) (F : ℕ → ℝ) :
    ∑ z : Fin K → X, draws P z * F (hits A z) = response K F (∑ x with A x, P x) := by
  unfold response
  have key (w : Fin K → Bool) : draws (coin (∑ x with A x, P x)) w =
      ∑ z : Fin K → X, if (fun t => decide (A (z t))) = w then draws P z else 0 := by
    have c (b : Bool) : coin (∑ x with A x, P x) b = ∑ x, if decide (A x) = b then P x else 0 := by
      cases b
      · have := Finset.sum_filter_add_sum_filter_not univ (fun x => A x) P
        rw [P1] at this
        simp only [coin, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
        rw [← Finset.sum_filter]
        linarith
      · simp only [coin, ite_true, decide_eq_true_eq]
        rw [← Finset.sum_filter]
    simp only [draws, c]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : (fun t => decide (A (z t))) = w
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun t _ => ite_eq_left (congrFun h t)
    · rw [ite_eq_right h]
      obtain ⟨t, ht⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
  simp only [key, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (fun t => decide (A (z t)))]
  · simp [hits]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

/-- Three-valued trials that couple the counts for x ≤ y. -/
def three (x y : ℝ) (k : Fin 3) : ℝ := ![x, y-x, 1-y] k

theorem three_total (x y : ℝ) : ∑ k, three x y k = 1 := by
  simp [three, Fin.sum_univ_three]

theorem couple (K : ℕ) (F : ℕ → ℝ) (x y : ℝ) : response K F y - response K F x =
    ∑ z : Fin K → Fin 3, draws (three x y) z * (F (hits (· ≤ 1) z) - F (hits (· = 0) z)) := by
  have h1 : ∑ z : Fin K → Fin 3, draws (three x y) z * F (hits (· ≤ 1) z) = response K F y := by
    rw [response_eq (three x y) (three_total x y) (· ≤ 1) K F]
    congr 1
    rw [Finset.sum_filter, Fin.sum_univ_three]
    simp [three]
  have h2 : ∑ z : Fin K → Fin 3, draws (three x y) z * F (hits (· = 0) z) = response K F x := by
    rw [response_eq (three x y) (three_total x y) (· = 0) K F]
    congr 1
    rw [Finset.sum_filter, Fin.sum_univ_three]
    simp [three]
  rw [← h1, ← h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem three_nonneg {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) (k) : 0 ≤ three x y k := by
  fin_cases k <;> simp [three] <;> linarith

theorem hits_mono {K : ℕ} (z : Fin K → Fin 3) : hits (· = 0) z ≤ hits (· ≤ 1) z :=
  Finset.card_le_card fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [ht]; decide

theorem response_mono (K : ℕ) {F : ℕ → ℝ} (hF : Monotone F) {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y)
    (y1 : y ≤ 1) : response K F x ≤ response K F y := by
  rw [← sub_nonneg, couple]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (draws_nonneg (three_nonneg x0 xy y1) z)
    (sub_nonneg.mpr (hF (hits_mono z)))

/-- The ramp of width √K around Kx. -/
def ramp (K : ℕ) (x : ℝ) (B : ℕ) : ℝ := min 1 (max 0 (1/2 + (B - K*x)/(8*√K)))

theorem ramp_mono (K : ℕ) (x : ℝ) : Monotone (ramp K x) := fun a b h => by
  unfold ramp
  have : ((a:ℝ) - K*x)/(8*√K) ≤ (b - K*x)/(8*√K) :=
    div_le_div_of_nonneg_right (by have : (a:ℝ) ≤ b := by exact_mod_cast h
                                   linarith) (by positivity)
  exact min_le_min le_rfl (max_le_max le_rfl (by linarith))

theorem ramp_mem (K : ℕ) (x : ℝ) (B : ℕ) : 0 ≤ ramp K x B ∧ ramp K x B ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem hits_sum {K : ℕ} (A : X → Prop) [DecidablePred A] (z : Fin K → X) :
    (hits A z : ℝ) = ∑ t, if A (z t) then 1 else 0 := by
  rw [hits, Finset.sum_boole]
  congr!

/-- The ramp sees short differences. -/
theorem ramp_short {K : ℕ} (hK : 1 ≤ K) {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1)
    (short : √K * (y-x) ≤ 1) :
    √K * (y-x) / 16 ≤ response K (ramp K x) y - response K (ramp K x) x := by
  have K0 : (0:ℝ) < K := by exact_mod_cast hK
  set R := √(K:ℝ) with hR
  have R0 : 0 < R := Real.sqrt_pos.mpr K0
  have RR : R*R = K := Real.mul_self_sqrt K0.le
  have P0 := three_nonneg x0 xy y1
  have P1 := three_total x y
  rw [couple]
  let W (z : Fin K → Fin 3) : ℝ := ∑ i, if z i = 1 then 1 else 0
  let U (z : Fin K → Fin 3) : ℝ := ∑ i, ((if z i = 0 then 1 else 0) - x)
  let V (z : Fin K → Fin 3) : ℝ := ∑ i, ((if z i ≤ 1 then 1 else 0) - y)
  have W0 (z) : 0 ≤ W z := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hU (z) : (hits (· = 0) z : ℝ) = K*x + U z := by
    rw [hits_sum]
    simp only [U, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hV (z) : (hits (· ≤ 1) z : ℝ) = K*y + V z := by
    rw [hits_sum]
    simp only [V, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hW (z : Fin K → Fin 3) : (hits (· ≤ 1) z : ℝ) - hits (· = 0) z = W z := by
    rw [hits_sum, hits_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize z i = k
    fin_cases k <;> simp
  -- pointwise bound
  have pt (z) : 1/(8*R) * (W z * (1 - U z^2/(16*K) - V z^2/(9*K))) ≤
      ramp K x (hits (· ≤ 1) z) - ramp K x (hits (· = 0) z) := by
    have m : 0 ≤ ramp K x (hits (· ≤ 1) z) - ramp K x (hits (· = 0) z) :=
      sub_nonneg.mpr (ramp_mono K x (hits_mono z))
    by_cases hu : U z^2 ≤ 16*K
    · by_cases hv : V z^2 ≤ 9*K
      · have u4 : |U z| ≤ 4*R := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
        have v3 : |V z| ≤ 3*R := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
        have Kyx : K*(y-x) ≤ R := by
          have := mul_le_mul_of_nonneg_left short R0.le
          rw [← mul_assoc, RR, mul_one] at this
          exact this
        have Kyx0 : 0 ≤ K*(y-x) := mul_nonneg K0.le (by linarith)
        have inside (t : ℝ) (ht : |t| ≤ 4*R) : min 1 (max 0 (1/2 + t/(8*R))) = 1/2 + t/(8*R) := by
          have h1 : t/(8*R) ≤ 1/2 := by
            rw [div_le_iff₀ (by positivity)]; linarith [(abs_le.mp ht).2]
          have h2 : -(1/2) ≤ t/(8*R) := by
            rw [le_div_iff₀ (by positivity)]; linarith [(abs_le.mp ht).1]
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        have r0 : ramp K x (hits (· = 0) z) = 1/2 + U z/(8*R) := by
          rw [ramp, hU, add_sub_cancel_left, inside _ u4]
        have r1 : ramp K x (hits (· ≤ 1) z) = 1/2 + (K*(y-x) + V z)/(8*R) := by
          rw [ramp, hV, show K*y + V z - K*x = K*(y-x) + V z by ring, inside]
          rw [abs_le] at v3 ⊢
          constructor <;> linarith [v3.1, v3.2]
        have w : W z = K*(y-x) + V z - U z := by rw [← hW, hU, hV]; ring
        rw [r0, r1]
        have : 1/2 + (K*(y-x) + V z)/(8*R) - (1/2 + U z/(8*R)) = 1/(8*R) * W z := by rw [w]; ring
        rw [this]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (W0 z) ?_) (by positivity)
        have : 0 ≤ U z^2/(16*K) + V z^2/(9*K) := by positivity
        linarith
      · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (W0 z) ?_)) m
        have h1 : 1 ≤ V z^2/(9*K) := by rw [le_div_iff₀ (by positivity)]; linarith
        have : 0 ≤ U z^2/(16*K) := by positivity
        linarith
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (W0 z) ?_)) m
      have h1 : 1 ≤ U z^2/(16*K) := by rw [le_div_iff₀ (by positivity)]; linarith
      have : 0 ≤ V z^2/(9*K) := by positivity
      linarith
  refine le_trans ?_ (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (pt z)
    (draws_nonneg P0 z))
  have a1 : ∑ k, three x y k * (if k = 1 then (1:ℝ) else 0) = y-x := by
    simp [three]
  have EW : ∑ z : Fin K → Fin 3, draws (three x y) z * W z = K*(y-x) := by
    simp only [W, Finset.mul_sum]
    rw [Finset.sum_comm]
    have (i : Fin K) := draws_one P1 i fun k : Fin 3 => if k = 1 then (1:ℝ) else 0
    simp only [this, a1]
    simp
    ring
  have x1 : x ≤ 1 := xy.trans y1
  have y0 : 0 ≤ y := x0.trans xy
  have EU := weighted_square P0 P1 (u := fun k => (if k = 0 then (1:ℝ) else 0) - x)
    (a := fun k => if k = 1 then (1:ℝ) else 0) (by simp [three, Fin.sum_univ_three]; ring)
    (fun k => by split_ifs <;> nlinarith) (fun k => by split_ifs <;> norm_num) K
  have EV := weighted_square P0 P1 (u := fun k => (if k ≤ 1 then (1:ℝ) else 0) - y)
    (a := fun k => if k = 1 then (1:ℝ) else 0) (by simp [three, Fin.sum_univ_three]; ring)
    (fun k => by split_ifs <;> nlinarith) (fun k => by split_ifs <;> norm_num) K
  rw [a1] at EU EV
  have e : ∑ z : Fin K → Fin 3, draws (three x y) z *
      (1/(8*R) * (W z * (1 - U z^2/(16*K) - V z^2/(9*K)))) =
      1/(8*R) * (∑ z : Fin K → Fin 3, draws (three x y) z * W z -
        (∑ z : Fin K → Fin 3, draws (three x y) z * (W z * U z^2))/(16*K) -
        (∑ z : Fin K → Fin 3, draws (three x y) z * (W z * V z^2))/(9*K)) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, EW]
  have bU : (∑ z : Fin K → Fin 3, draws (three x y) z * (W z * U z^2))/(16*K) ≤ K*(y-x)/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ∑ z : Fin K → Fin 3, draws (three x y) z * (W z * U z^2) ≤ K*K*(y-x) := EU
    linarith
  have bV : (∑ z : Fin K → Fin 3, draws (three x y) z * (W z * V z^2))/(9*K) ≤ K*(y-x)/9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ∑ z : Fin K → Fin 3, draws (three x y) z * (W z * V z^2) ≤ K*K*(y-x) := EV
    linarith
  have Kyx0 : 0 ≤ K*(y-x) := mul_nonneg K0.le (by linarith)
  calc R*(y-x)/16 = 1/(8*R) * (K*(y-x)/2) := by rw [← RR]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The ramp sees all differences on its scale. -/
theorem ramp_gap {K : ℕ} (hK : 1 ≤ K) {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    min 1 (√K * (y-x)) / 16 ≤ response K (ramp K x) y - response K (ramp K x) x := by
  have K0 : (0:ℝ) < K := by exact_mod_cast hK
  have R0 : 0 < √(K:ℝ) := Real.sqrt_pos.mpr K0
  rcases le_total (√K * (y-x)) 1 with h | h
  · rw [min_eq_right h]
    exact ramp_short hK x0 xy y1 h
  · rw [min_eq_left h]
    have h' : 1/√K ≤ y - x := by rw [div_le_iff₀ R0, mul_comm]; exact h
    have p : 0 < 1/√(K:ℝ) := by positivity
    have e : √K * (x + 1/√K - x) = 1 := by field_simp; ring
    have s := ramp_short hK x0 (y := x + 1/√K) (by linarith) (by linarith) e.le
    have m := response_mono K (ramp_mono K x) (x := x + 1/√K) (y := y) (by linarith) (by linarith) y1
    rw [e] at s
    linarith

/-- For a finite list of numbers one increasing function of the count tells all of them apart. -/
theorem list_response {K r : ℕ} (hK : 1 ≤ K) (l : Fin r → ℝ) (hl : ∀ i, l i ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 < r) : ∃ F : ℕ → ℝ, Monotone F ∧ (∀ B, 0 ≤ F B ∧ F B ≤ 1) ∧
      ∀ i j, min 1 (√K * |l i - l j|) / (16*r) ≤ |response K F (l i) - response K F (l j)| := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  refine ⟨fun B => (∑ s, ramp K (l s) B) / r, fun a b h => ?_, fun B => ⟨?_, ?_⟩, ?_⟩
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ramp_mono K _ h) r0.le
  · exact div_nonneg (Finset.sum_nonneg fun s _ => (ramp_mem K _ B).1) r0.le
  · rw [div_le_one r0]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun s _ => (ramp_mem K _ B).2).trans (by simp)
  have e (x) : response K (fun B => (∑ s, ramp K (l s) B) / r) x = (∑ s, response K (ramp K (l s)) x) / r := by
    simp only [response, ← mul_div_assoc, Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
  have main (i j) (h : l i ≤ l j) : min 1 (√K * |l i - l j|) / (16*r) ≤
      |response K (fun B => (∑ s, ramp K (l s) B) / r) (l i) -
        response K (fun B => (∑ s, ramp K (l s) B) / r) (l j)| := by
    rw [abs_sub_comm (l i), abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    rw [e, e, ← sub_div, ← Finset.sum_sub_distrib, ← div_div]
    refine div_le_div_of_nonneg_right ?_ r0.le
    refine (ramp_gap hK (hl i).1 h (hl j).2).trans ?_
    exact Finset.single_le_sum (f := fun s => response K (ramp K (l s)) (l j) -
      response K (ramp K (l s)) (l i)) (fun s _ => sub_nonneg.mpr
        (response_mono K (ramp_mono K _) (hl i).1 h (hl j).2)) (Finset.mem_univ i)
  intro i j
  rcases le_total (l i) (l j) with h | h
  · exact main i j h
  · have := main j i h
    rwa [abs_sub_comm (l j), abs_sub_comm (response K _ (l j))] at this

end LostMove
