module

public import Review.SquaresRouteProof.ClassRate
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-! # Arrays with many large common divisors -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt
open scoped Classical

/-- The sum of d^(-1/2) over the divisors. -/
def sig (q : ℕ) : ℝ := ∑ d ∈ q.divisors, (Real.sqrt d)⁻¹

lemma sig_nonneg (q : ℕ) : 0 ≤ sig q := sum_nonneg fun _ _ => by positivity

lemma sig_mul (a b : ℕ) : sig (a * b) ≤ sig a * sig b := by
  unfold sig
  have sub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image fun x => x.1 * x.2 := by
    intro d hd
    obtain ⟨h1, h2⟩ := Nat.mem_divisors.1 hd
    obtain ⟨x, y, hx, hy, e⟩ := exists_dvd_and_dvd_of_dvd_mul h1
    have := mul_ne_zero_iff.1 h2
    exact mem_image.2 ⟨(x, y), mem_product.2 ⟨Nat.mem_divisors.2 ⟨hx, this.1⟩, Nat.mem_divisors.2 ⟨hy, this.2⟩⟩, e.symm⟩
  let F : ℕ → ℝ := fun d => (Real.sqrt d)⁻¹
  have F0 : ∀ d, 0 ≤ F d := fun d => by simp only [F]; positivity
  calc _ ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image fun x => x.1 * x.2, F d := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => F0 _
    _ ≤ ∑ x ∈ a.divisors ×ˢ b.divisors, F (x.1 * x.2) := sum_image_le_of_nonneg fun _ _ => F0 _
    _ = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, F x * F y := by
        rw [sum_product]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        simp only [F]
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
    _ = _ := (sum_mul_sum _ _ _ _).symm

lemma sig_pow {P : ℕ} (hP : P.Prime) (e : ℕ) : sig (P ^ e) ≤ Real.exp (4 / Real.sqrt P) := by
  have P2 : (2 : ℝ) ≤ P := by exact_mod_cast hP.two_le
  obtain ⟨x, hx⟩ : ∃ x, x = (Real.sqrt P)⁻¹ := ⟨_, rfl⟩
  have s0 : 0 < Real.sqrt P := Real.sqrt_pos.2 (by linarith)
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ 3 / 4 := by
    rw [hx, inv_le_comm₀ s0 (by norm_num)]
    apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have e1 : sig (P ^ e) = ∑ i ∈ range (e + 1), x ^ i := by
    unfold sig
    rw [Nat.sum_divisors_prime_pow hP]
    refine sum_congr rfl fun i _ => ?_
    rw [hx, Nat.cast_pow, inv_pow]; congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by linarith)]
  rw [e1]
  have g : ∑ i ∈ range (e + 1), x ^ i ≤ (1 - x)⁻¹ := by
    have := (summable_geometric_of_lt_one x0.le (by linarith)).sum_le_tsum (range (e + 1)) fun i _ => by positivity
    rwa [tsum_geometric_of_lt_one x0.le (by linarith)] at this
  refine g.trans ?_
  rw [show 4 / Real.sqrt P = 4 * x by rw [hx]; ring]
  have : (1 - x)⁻¹ ≤ 1 + 4 * x := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  linarith [Real.add_one_le_exp (4 * x)]

/-- The Rankin sum. -/
lemma gcd_sum (q : ℕ) [NeZero q] : ∑ x : ZMod q, Real.sqrt (Nat.gcd q x.val) ≤ q * sig q := by
  have q0 := NeZero.pos q
  calc _ ≤ ∑ x : ZMod q, ∑ d ∈ q.divisors, if d ∣ x.val then Real.sqrt d else 0 := by
        refine sum_le_sum fun x _ => ?_
        have h : Nat.gcd q x.val ∈ q.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, q0.ne'⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun d => if d ∣ x.val then Real.sqrt d else 0) (fun d _ => by split_ifs <;> positivity) h)
        exact (ite_eq_left (Nat.gcd_dvd_right _ _)).symm
    _ = ∑ d ∈ q.divisors, #{x : ZMod q | d ∣ x.val} * Real.sqrt d := by
        rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ q.divisors, q * (Real.sqrt d)⁻¹ := by
        refine sum_le_sum fun d hd => ?_
        have dq := (Nat.mem_divisors.1 hd).1
        have d0 : 0 < d := Nat.pos_of_dvd_of_pos dq q0
        have c : #{x : ZMod q | d ∣ x.val} ≤ q / d := by
          calc _ ≤ #(range (q / d)) := by
                refine card_le_card_of_injOn (fun x => x.val / d) ?_ ?_
                · intro x hx
                  exact mem_coe.2 (mem_range.2 (Nat.div_lt_div_of_lt_of_dvd dq (ZMod.val_lt x)))
                · intro x hx y hy e
                  have hx := (mem_fl.1 (mem_coe.1 hx)).2
                  have hy := (mem_fl.1 (mem_coe.1 hy)).2
                  apply ZMod.val_injective q
                  rw [← Nat.div_mul_cancel hx, ← Nat.div_mul_cancel hy]; exact congrArg (· * d) e
            _ = _ := card_range _
        have c' : (#{x : ZMod q | d ∣ x.val} : ℝ) ≤ q / d := (Nat.cast_le.2 c).trans Nat.cast_div_le
        have ds : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast d0)
        have dr : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have dn : (d : ℝ) ≠ 0 := by positivity
        calc _ ≤ (q / d : ℝ) * Real.sqrt d := by gcongr
          _ = _ := by
              rw [div_mul_eq_mul_div, div_eq_iff dn, mul_assoc]; congr 1
              rw [eq_comm, inv_mul_eq_iff_eq_mul₀ ds.ne']; exact dr.symm
    _ = _ := by unfold sig; rw [mul_sum]

/-- Many large common divisors with q. -/
def Rich {n q : ℕ} (ρ : ℝ) (w : Fin n → ZMod q) : Prop := ρ * Real.log q ≤ ∑ k, Real.log (Nat.gcd q (w k).val)

lemma rich_card {n q : ℕ} [NeZero q] (ρ : ℝ) : (#{w : Fin n → ZMod q | Rich ρ w} : ℝ) ≤ Real.exp (-(ρ / 2 * Real.log q)) * (q * sig q) ^ n := by
  have q0 := NeZero.pos q
  have g0 : ∀ x : ZMod q, 0 < Nat.gcd q x.val := fun x => Nat.gcd_pos_of_pos_left _ q0
  have h : (#{w : Fin n → ZMod q | Rich ρ w} : ℝ) * Real.exp (ρ / 2 * Real.log q) ≤ (q * sig q) ^ n := by
    calc _ = ∑ _w ∈ univ.filter (fun w : Fin n → ZMod q => Rich ρ w), Real.exp (ρ / 2 * Real.log q) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ univ.filter (fun w : Fin n → ZMod q => Rich ρ w), ∏ k, Real.sqrt (Nat.gcd q (w k).val) := by
          refine sum_le_sum fun w hw => ?_
          have := (mem_fl.1 hw).2
          unfold Rich at this
          have e : ∀ k, Real.sqrt (Nat.gcd q (w k).val) = Real.exp (1 / 2 * Real.log (Nat.gcd q (w k).val)) := by
            intro k
            have : (0 : ℝ) < Nat.gcd q (w k).val := by exact_mod_cast g0 _
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos this, mul_comm]
          simp only [e]
          rw [← Real.exp_sum, ← mul_sum]
          apply Real.exp_le_exp.2; linarith
      _ ≤ ∑ w : Fin n → ZMod q, ∏ k, Real.sqrt (Nat.gcd q (w k).val) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => Real.sqrt_nonneg _
      _ = (∑ x : ZMod q, Real.sqrt (Nat.gcd q x.val)) ^ n := by
          have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (ZMod q))) (fun _ x => Real.sqrt (Nat.gcd q x.val))).symm
          rw [Fintype.piFinset_univ] at h
          rw [h]; simp
      _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (gcd_sum q) n
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  exact h

/-- The columns satisfy a rich relation modulo q with a small atom. -/
def Rch {n : ℕ} (κ ρ : ℝ) (c : Fin n → Fin n → Bool) (q : ℕ) : Prop :=
  ∃ (_ : NeZero q) (w : Fin n → ZMod q), Rich ρ w ∧ Rela w c ∧ T κ w ≤ 2 / q

theorem rich_pay {n q d : ℕ} (n0 : 0 < n) (q0 : 0 < q) {η p ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) :
    pay (n := n) p d (fun c => Rch (η / 8) ρ c q) ≤ 2 ^ n * q * sig q ^ n * Real.exp (-(ρ / 2 * Real.log q)) := by
  haveI : NeZero q := ⟨q0.ne'⟩
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  let W : Finset (Fin n → ZMod q) := univ.filter fun w => Rich ρ w ∧ T (η / 8) w ≤ 2 / q
  let g : (Fin n → ZMod q) → ZMod q → (Fin n → Bool) → ℝ := fun w t y => if ∑ i, (if y i then w i else 0) = t then wt p y else 0
  have g0 : ∀ w t y, 0 ≤ g w t y := fun w t y => by simp only [g]; split_ifs; exacts [wt_nonneg p0 p3 _, le_rfl]
  have gs : ∀ w t, ∑ y, g w t y = atom p w t := fun w t => rfl
  have pw : ∀ w t, ∑ c : Fin n → Fin n → Bool, ∏ k, g w t (c k) = (atom p w t) ^ n := by
    intro w t
    have := sum_pow' (univ : Finset (Fin n → Bool)) (g w t) n
    rw [← gs]
    refine Eq.trans ?_ this.symm
    exact sum_congr (by ext; simp) fun _ _ => rfl
  have pn : ∀ (c : Fin n → Fin n → Bool) w t, 0 ≤ ∏ k, g w t (c k) := fun c w t => prod_nonneg fun k _ => g0 _ _ _
  calc _ ≤ ∑ c : Fin n → Fin n → Bool, ∑ w ∈ W, ∑ t, ∏ k, g w t (c k) := by
        unfold pay
        refine sum_le_sum fun c _ => ?_
        split_ifs with h
        · obtain ⟨-, -, hn, w, r1, ⟨t, ht⟩, r3⟩ := h
          have e : ∏ k, wt p (c k) = ∏ k, g w t (c k) := prod_congr rfl fun k _ => (ite_eq_left (ht k)).symm
          rw [e]
          refine le_trans (single_le_sum (f := fun t => ∏ k, g w t (c k)) (fun t _ => pn c w t) (mem_univ t)) ?_
          exact single_le_sum (f := fun w => ∑ t, ∏ k, g w t (c k)) (fun w _ => sum_nonneg fun t _ => pn c w t) (mem_filter.2 ⟨mem_univ _, r1, r3⟩)
        · exact sum_nonneg fun w _ => sum_nonneg fun t _ => pn c w t
    _ = ∑ w ∈ W, ∑ t, (atom p w t) ^ n := by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun t _ => pw w t
    _ ≤ ∑ _w ∈ W, ∑ _t : ZMod q, (2 / q : ℝ) ^ n := by
        refine sum_le_sum fun w hw => sum_le_sum fun t _ => ?_
        exact pow_le_pow_left₀ (by rw [← gs]; exact sum_nonneg fun y _ => g0 _ _ _) ((atom_le n0 hη hη1 p1 p2 w t).trans (mem_filter.1 hw).2.2) n
    _ = #W * (q * (2 / q : ℝ) ^ n) := by simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    _ ≤ (Real.exp (-(ρ / 2 * Real.log q)) * (q * sig q) ^ n) * (q * (2 / q : ℝ) ^ n) := by
        gcongr
        refine le_trans (Nat.cast_le.2 (card_le_card fun w hw => ?_)) (rich_card ρ)
        exact mem_fl.2 ⟨mem_univ _, (mem_fl.1 hw).2.1⟩
    _ = _ := by rw [mul_pow, div_pow]; field_simp

end SquaresRt
