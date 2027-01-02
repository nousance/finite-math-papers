module

public import Review.SquaresSharpProof.Phase

@[expose] public section

/-! # Congruences and both margins together -/

noncomputable section
namespace SquaresSh
open Finset SquaresAt
open scoped Classical

variable {n q : ℕ}

/-- A word with its weight, when it satisfies the congruence and has weight d modulo n + 1. -/
def Gw (p : ℝ) (v : Fin n → ZMod q) (t : ZMod q) (d : ℕ) (x : Fin n → Bool) : ℝ :=
  if ∑ i, (if x i then v i else 0) = t ∧ ((#{i | x i = true} : ℕ) : ZMod (n + 1)) = d then wt p x else 0

/-- The transform in the row phases. -/
def gy (p : ℝ) (v : Fin n → ZMod q) (t : ZMod q) (d : ℕ) (y : Fin n → ZMod (n + 1)) : ℂ :=
  ∑ x : Fin n → Bool, (Gw p v t d x : ℂ) * ∏ i, (if x i then (ZMod.stdAddChar (y i) : ℂ) else 1)

lemma phase_three [NeZero q] (x : ZMod q) (u y : ZMod (n + 1)) :
    (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar u * ZMod.stdAddChar y =
      Complex.exp (((2 * Real.pi * (y.valMinAbs / (n + 1 : ℕ) + x.valMinAbs / q + u.valMinAbs / (n + 1 : ℕ)) : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← ZMod.coe_valMinAbs x, ← ZMod.coe_valMinAbs u, ← ZMod.coe_valMinAbs y]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

lemma unit_norm {N : ℕ} [NeZero N] (x : ZMod N) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem gy_le [NeZero q] {p η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (v : Fin n → ZMod q) (t : ZMod q) (d : ℕ) (y : Fin n → ZMod (n + 1)) :
    ‖gy p v t d y‖ ≤ fc (η / 8) y v := by
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  let χ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let ψ : AddChar (ZMod (n + 1)) ℂ := ZMod.stdAddChar
  let F : ZMod q → ZMod (n + 1) → ℂ := fun z u => ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * (χ (z * v i) * ψ u * ψ (y i)))
  have pr : ∀ z u, F z u = ∑ x : Fin n → Bool, χ (z * ∑ i, (if x i then v i else 0)) * ψ (u * ((#{i | x i = true} : ℕ) : ZMod (n + 1))) * ((wt p x : ℂ) * ∏ i, (if x i then ψ (y i) else 1)) := by
    intro z u
    have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun i b => (if b then (p : ℂ) * (χ (z * v i) * ψ u * ψ (y i)) else ((1 - p : ℝ) : ℂ))))
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at h
    calc _ = ∏ i, ((p : ℂ) * (χ (z * v i) * ψ u * ψ (y i)) + ((1 - p : ℝ) : ℂ)) := prod_congr rfl fun i _ => add_comm _ _
      _ = _ := h
      _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        have c : ((#{i | x i = true} : ℕ) : ZMod (n + 1)) = ∑ i, if x i then 1 else 0 := by rw [card_filter]; push_cast; rfl
        rw [c, mul_sum, mul_sum, char_sum, char_sum, show wt p x = ∏ i, if x i then p else 1 - p from rfl, Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        split_ifs
        · rw [mul_one]; ring
        · simp
  have main : gy p v t d y = 1 / q * ∑ z : ZMod q, (1 / (n + 1 : ℕ) * ∑ u : ZMod (n + 1), χ (-(z * t)) * ψ (-(u * d)) * F z u) := by
    have each : ∀ x : Fin n → Bool, (Gw p v t d x : ℂ) * ∏ i, (if x i then ψ (y i) else 1) =
        1 / q * ∑ z : ZMod q, (1 / (n + 1 : ℕ) * ∑ u : ZMod (n + 1), χ (-(z * t)) * ψ (-(u * d)) * (χ (z * ∑ i, (if x i then v i else 0)) * ψ (u * ((#{i | x i = true} : ℕ) : ZMod (n + 1))) * ((wt p x : ℂ) * ∏ i, (if x i then ψ (y i) else 1)))) := by
      intro x
      have e : (Gw p v t d x : ℂ) =
          (if ∑ i, (if x i then v i else 0) = t then (1 : ℂ) else 0) * (if ((#{i | x i = true} : ℕ) : ZMod (n + 1)) = d then (1 : ℂ) else 0) * (wt p x : ℂ) := by
        unfold Gw
        by_cases h1 : ∑ i, (if x i then v i else 0) = t
        · by_cases h2 : ((#{i | x i = true} : ℕ) : ZMod (n + 1)) = d
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; ring
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]; simp
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp
      rw [e, indicator, indicator, mul_assoc, mul_assoc, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      have r : ∀ A c S w : ℂ, A * (c * S * w) = c * (S * (A * w)) := by intros; ring
      rw [r, sum_mul]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      have a1 : χ (z * (∑ i, (if x i then v i else 0) - t)) = χ (-(z * t)) * χ (z * ∑ i, (if x i then v i else 0)) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      have a2 : ψ (u * (((#{i | x i = true} : ℕ) : ZMod (n + 1)) - d)) = ψ (-(u * d)) * ψ (u * ((#{i | x i = true} : ℕ) : ZMod (n + 1))) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      show ψ _ * (χ _ * _) = _
      rw [a1, a2]; ring
    show ∑ x : Fin n → Bool, (Gw p v t d x : ℂ) * ∏ i, (if x i then ψ (y i) else 1) = _
    simp only [each, pr]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
  have s1 : 32 * (η / 8) ≤ 8 * (p * (1 - p)) := by nlinarith
  have nF : ∀ z u, ‖χ (-(z * t)) * ψ (-(u * d)) * F z u‖ ≤ Real.exp (-(32 * (η / 8) * Sq y v z u)) := by
    intro z u
    rw [norm_mul, norm_mul, unit_norm, unit_norm, one_mul, one_mul, norm_prod]
    refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right s1 (Sq_nonneg y v z u))))
    unfold Sq
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    have := factor_real p0 p3 ((y i).valMinAbs / (n + 1 : ℕ) + (z * v i).valMinAbs / q + u.valMinAbs / (n + 1 : ℕ))
    rw [← phase_three] at this
    rw [← neg_mul]; exact this
  rw [main, norm_mul]
  have : ‖(1 / q : ℂ)‖ = 1 / q := by simp
  rw [this]
  unfold fc
  gcongr
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [norm_mul]
  have : ‖(1 / (n + 1 : ℕ) : ℂ)‖ = 1 / (n + 1 : ℕ) := by rw [norm_div, norm_one, Complex.norm_natCast]
  rw [this]
  gcongr
  exact (norm_sum_le _ _).trans (sum_le_sum fun u _ => nF z u)

/-- The arrays with prescribed row sums, by inversion. -/
theorem array_sum {R : Type} [Fintype R] (G : (Fin n → Bool) → ℝ) (e : Fin n → ℕ) (g : (Fin n → ZMod (n + 1)) → ℂ)
    (hg : ∀ y, g y = ∑ x : Fin n → Bool, (G x : ℂ) * ∏ i, (if x i then (ZMod.stdAddChar (y i) : ℂ) else 1)) :
    ((∑ c : R → Fin n → Bool, (if ∀ i, ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = e i then ∏ k, G (c k) else 0) : ℝ) : ℂ) =
      (1 / (n + 1 : ℕ)) ^ n * ∑ y : Fin n → ZMod (n + 1), (∏ i, ZMod.stdAddChar (-(y i * (e i : ZMod (n + 1))))) * g y ^ Fintype.card R := by
  let ψ : AddChar (ZMod (n + 1)) ℂ := ZMod.stdAddChar
  have ind : ∀ c : R → Fin n → Bool, (if ∀ i, ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = e i then (1 : ℂ) else 0) =
      (1 / (n + 1 : ℕ)) ^ n * ∑ y : Fin n → ZMod (n + 1), (∏ i, ψ (-(y i * (e i : ZMod (n + 1))))) * ∏ k, ∏ i, (if c k i then ψ (y i) else 1) := by
    intro c
    have h1 : (if ∀ i, ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = e i then (1 : ℂ) else 0) = ∏ i, if ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = e i then (1 : ℂ) else 0 := by
      by_cases h : ∀ i, ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = e i
      · rw [ite_eq_left h]; exact (prod_eq_one fun i _ => ite_eq_left (h i)).symm
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    rw [h1]
    simp only [indicator]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (ZMod (n + 1)))) (fun i r => (ZMod.stdAddChar (r * (((#{k | c k i = true} : ℕ) : ZMod (n + 1)) - (e i : ZMod (n + 1)))) : ℂ))
    rw [Fintype.piFinset_univ] at h
    rw [h]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_comm, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have c1 : ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = ∑ k, if c k i then 1 else 0 := by rw [card_filter]; push_cast; rfl
    have a : y i * (((#{k | c k i = true} : ℕ) : ZMod (n + 1)) - (e i : ZMod (n + 1))) = -(y i * (e i : ZMod (n + 1))) + ∑ k, y i * (if c k i then 1 else 0) := by rw [c1, ← mul_sum]; ring
    rw [a]
    show ψ _ = _
    rw [AddChar.map_add_eq_mul, char_sum]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [Complex.ofReal_sum]
  calc _ = ∑ c : R → Fin n → Bool, (1 / (n + 1 : ℕ) : ℂ) ^ n * ∑ y : Fin n → ZMod (n + 1), (∏ i, ψ (-(y i * (e i : ZMod (n + 1))))) * ∏ k, ((G (c k) : ℂ) * ∏ i, (if c k i then ψ (y i) else 1)) := by
        refine sum_congr rfl fun c _ => ?_
        have : (((if ∀ i, ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = e i then ∏ k, G (c k) else 0 : ℝ)) : ℂ) =
            (if ∀ i, ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = e i then (1 : ℂ) else 0) * ∏ k, (G (c k) : ℂ) := by
          split_ifs <;> simp
        rw [this, ind c, mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun y _ => ?_
        rw [prod_mul_distrib]; ring
    _ = _ := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun y _ => ?_
        rw [← mul_sum]
        congr 1
        have h := (Finset.prod_univ_sum (fun _ : R => (univ : Finset (Fin n → Bool))) (fun _ x => (G x : ℂ) * ∏ i, (if x i then ψ (y i) else 1))).symm
        rw [Fintype.piFinset_univ] at h
        rw [h, prod_const, card_univ, hg]

/-- The columns k have weight d and the inner product t with v, and the row sums are e. -/
theorem joint [NeZero q] {R : Type} [Fintype R] (n0 : 0 < n) (hR1 : Fintype.card R ≤ n) (hR2 : n ≤ 2 * Fintype.card R) {p η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (p1 : η ≤ p) (p2 : p ≤ 1 - η) (v : Fin n → ZMod q) (t : ZMod q) (d : ℕ) (e : Fin n → ℕ) :
    ∑ c : R → Fin n → Bool, (if (∀ k, #{i | c k i = true} = d ∧ ∑ i, (if c k i then v i else 0) = t) ∧ ∀ i, #{k | c k i = true} = e i then ∏ k, wt p (c k) else 0) ≤
      q * n * (40 / η / Real.sqrt n) ^ (Fintype.card R + (n - 1)) * T (η / 8) v ^ Fintype.card R := by
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have nr0 : (0 : ℝ) < n := by linarith
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 nr0
  obtain ⟨M, hM⟩ : ∃ M, M = Fintype.card R := ⟨_, rfl⟩
  have M2 : (n : ℝ) ≤ 2 * M := by rw [hM]; exact_mod_cast hR2
  have M0 : (0 : ℝ) < M := by linarith
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = 40 / η / Real.sqrt n := ⟨_, rfl⟩
  have c00 : 0 ≤ c0 := by rw [hc0]; positivity
  have T0 : 0 ≤ T (η / 8) v := le_trans (by unfold term; positivity) (term_le (η / 8) v ⟨0, n0⟩)
  have sq : Real.sqrt n ≤ n + 1 := by
    have := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n + 1) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have K : ∀ c, η ^ 2 / 4 * n ≤ c → 1 / ((n + 1 : ℕ) : ℝ) * (4 * (1 + 2 * (n + 1 : ℕ) / Real.sqrt c)) ≤ c0 := by
    intro c hc
    have r : η / 2 * Real.sqrt n ≤ Real.sqrt c := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt nr0.le]
      linarith [show (η / 2) ^ 2 * n = η ^ 2 / 4 * n by ring]
    have r2 : 2 * ((n + 1 : ℕ) : ℝ) / Real.sqrt c ≤ 2 * ((n + 1 : ℕ) : ℝ) / (η / 2 * Real.sqrt n) := by gcongr
    have r3 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (η * Real.sqrt n) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; nlinarith
    calc _ ≤ 1 / ((n + 1 : ℕ) : ℝ) * (4 * (1 + 2 * ((n + 1 : ℕ) : ℝ) / (η / 2 * Real.sqrt n))) := by gcongr
      _ = 4 * (1 / ((n + 1 : ℕ) : ℝ)) + 16 * (1 / (η * Real.sqrt n)) := by field_simp; ring
      _ ≤ 20 * (1 / (η * Real.sqrt n)) := by linarith
      _ ≤ 40 * (1 / (η * Real.sqrt n)) := by gcongr; norm_num
      _ = _ := by rw [hc0]; field_simp
  choose zs us hzu using fun y => fc_le (κ := η / 8) n0 (by positivity) y v
  have G0 : ∀ x, 0 ≤ Gw p v t d x := fun x => by unfold Gw; split_ifs; exacts [wt_nonneg p0 p3 _, le_rfl]
  have arr := array_sum (R := R) (Gw p v t d) e (gy p v t d) fun y => rfl
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ c : R → Fin n → Bool, (if ∀ i, ((#{k | c k i = true} : ℕ) : ZMod (n + 1)) = e i then ∏ k, Gw p v t d (c k) else 0) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by
    rw [hJ]; refine sum_nonneg fun c _ => ?_
    split_ifs; exacts [prod_nonneg fun k _ => G0 _, le_rfl]
  rw [← hJ, ← hM] at arr
  have le1 : ∑ c : R → Fin n → Bool, (if (∀ k, #{i | c k i = true} = d ∧ ∑ i, (if c k i then v i else 0) = t) ∧ ∀ i, #{k | c k i = true} = e i then ∏ k, wt p (c k) else 0) ≤ J := by
    rw [hJ]
    refine sum_le_sum fun c _ => ?_
    split_ifs with h1 h2 h2
    · refine le_of_eq (prod_congr rfl fun k _ => ?_)
      exact (ite_eq_left ⟨(h1.1 k).2, by rw [(h1.1 k).1]⟩).symm
    · exact absurd (fun i => by rw [h1.2 i]) h2
    · exact prod_nonneg fun k _ => G0 _
    · exact le_rfl
  refine le1.trans ?_
  rw [← hM, ← hc0]
  have N0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 4 * (1 + 2 * ((n + 1 : ℕ) : ℝ) / Real.sqrt (2 * (η / 8) * M)) := ⟨_, rfl⟩
  have k1 := K (8 * (η / 8) * n) (by have : η ^ 2 / 4 ≤ 8 * (η / 8) := by nlinarith [mul_nonneg hη.le (sub_nonneg.2 hη1)]
                                     gcongr)
  have k2 := K (2 * (η / 8) * M) (by
    have h1 : η ^ 2 / 4 * n ≤ η ^ 2 / 4 * (2 * M) := by gcongr
    have h2 : η ^ 2 * M ≤ η * (1 / 2) * M := by rw [pow_two]; gcongr
    linarith)
  rw [← hK2] at k2
  have K20 : 0 ≤ K2 := by rw [hK2]; positivity
  have fc0 : ∀ y, 0 ≤ fc (η / 8) y v := fun y => by unfold fc; positivity
  calc J = ‖(J : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg J0]
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) ^ n * ∑ y : Fin n → ZMod (n + 1), fc (η / 8) y v ^ M := by
        rw [arr, norm_mul]
        have : ‖((1 / (n + 1 : ℕ) : ℂ)) ^ n‖ = (1 / ((n + 1 : ℕ) : ℝ)) ^ n := by rw [norm_pow, norm_div, norm_one, Complex.norm_natCast]
        rw [this]
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
        rw [norm_mul, norm_prod, prod_congr rfl fun i _ => unit_norm _, prod_const_one, one_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (gy_le hη hη1 p1 p2 v t d y) _
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) ^ n * ∑ y : Fin n → ZMod (n + 1), (c0 * T (η / 8) v) ^ M * Real.exp (-(4 * (2 * (η / 8) * M) * Sq y v (zs y) (us y))) := by
        gcongr with y _
        calc _ ≤ (c0 * T (η / 8) v * Real.exp (-(8 * (η / 8) * Sq y v (zs y) (us y)))) ^ M := by
              refine pow_le_pow_left₀ (fc0 y) ((hzu y).trans ?_) _
              gcongr
          _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ = (1 / ((n + 1 : ℕ) : ℝ)) ^ n * ((c0 * T (η / 8) v) ^ M * ∑ y : Fin n → ZMod (n + 1), Real.exp (-(4 * (2 * (η / 8) * M) * Sq y v (zs y) (us y)))) := by simp only [mul_sum]
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) ^ n * ((c0 * T (η / 8) v) ^ M * (q * (n * ((n + 1 : ℕ) * K2 ^ (n - 1))))) := by
        rw [hK2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (last_sum n0 (by positivity) v zs us) (by positivity)) (by positivity)
    _ = q * n * (c0 ^ M * (1 / ((n + 1 : ℕ) : ℝ) * K2) ^ (n - 1)) * T (η / 8) v ^ M := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [show m + 1 - 1 = m by omega, pow_succ, mul_pow, mul_pow]
        have : 1 / ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) = 1 := by field_simp
        linear_combination ((1 / ((m + 1 + 1 : ℕ) : ℝ)) ^ m * c0 ^ M * T (η / 8) v ^ M * q * ((m + 1 : ℕ) : ℝ) * K2 ^ m) * this
    _ ≤ q * n * (c0 ^ M * c0 ^ (n - 1)) * T (η / 8) v ^ M := by gcongr
    _ = _ := by rw [pow_add]

end SquaresSh
