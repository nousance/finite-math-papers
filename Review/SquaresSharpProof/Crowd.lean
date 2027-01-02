module

public import Review.SquaresSharpProof.ClassSharp
public import Review.SquaresSharpProof.Pick

@[expose] public section

/-! # The product of the maxima -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt
open scoped Classical

/-- V = n l^8 / r. -/
def VV (n r : ℕ) : ℝ := n * Real.log n ^ 8 / r

lemma choose_exp {n r : ℕ} (r1 : 1 ≤ r) (rn : r ≤ n) : (n.choose r : ℝ) ≤ Real.exp (r * (1 + Real.log (n / r))) := by
  have rr : (0 : ℝ) < r := by exact_mod_cast r1
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r n
  have h2 := Real.pow_div_factorial_le_exp (r : ℝ) rr.le r
  calc _ ≤ (n : ℝ) ^ r / r.factorial := h1
    _ = (n / r : ℝ) ^ r * ((r : ℝ) ^ r / r.factorial) := by rw [div_pow]; field_simp
    _ ≤ Real.exp (Real.log (n / r)) ^ r * Real.exp r := by
        rw [Real.exp_log (by positivity)]; gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

lemma one_term {n r q : ℕ} {l : ℝ} (n0 : 0 < n) (hl : l = Real.log n) (l0 : 1000 ≤ l) (h1 : l ^ 20 ≤ r) (rn : r ≤ n) (q0 : 0 < q) (hV : VV n r ≤ Real.log q)
    (hP : ∀ P ∈ q.primeFactors, VV n r ≤ (P : ℝ) ^ q.factorization P) :
    ((n.choose r ^ #q.primeFactors * q ^ (n - r + 1) : ℕ) : ℝ) * (q * (2 / q : ℝ) ^ n) ≤ Real.exp (n - n * l ^ 7 / 2) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  have l1 : 1 ≤ l := by linarith
  have lp : 0 < l := by linarith
  have rp : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) h1
  have r1 : 1 ≤ r := by exact_mod_cast rp
  have rn' : (r : ℝ) ≤ n := by exact_mod_cast rn
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log q := ⟨_, rfl⟩
  have qe : (q : ℝ) = Real.exp Λ := by rw [hΛ, Real.exp_log qr]
  obtain ⟨V, hVd⟩ : ∃ V, V = VV n r := ⟨_, rfl⟩
  have Ve : V = (n / r) * l ^ 8 := by rw [hVd, hl]; unfold VV; ring
  rw [← hVd] at hV hP
  rw [← hΛ] at hV
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log ((n : ℝ) / r) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; apply Real.log_nonneg; rw [le_div_iff₀ rp]; linarith
  have xl : x ≤ l := by
    rw [hx, hl]; apply Real.log_le_log (by positivity)
    exact div_le_self nr.le (by exact_mod_cast r1)
  have V0 : 0 < V := by rw [Ve]; positivity
  have lV : Real.log V = x + 8 * Real.log l := by rw [Ve, Real.log_mul (by positivity) (by positivity), Real.log_pow, hx]; norm_num
  have ll : 1 ≤ Real.log l := by rw [Real.le_log_iff_exp_le lp]; linarith [Real.exp_one_lt_d9]
  have lV0 : 0 < Real.log V := by rw [lV]; linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω = #q.primeFactors := ⟨_, rfl⟩
  rw [← hω]
  have ωV : ω * Real.log V ≤ Λ := by
    have h : V ^ ω ≤ q := by
      have qe : ∏ P ∈ q.primeFactors, P ^ q.factorization P = q := by
        have := Nat.prod_factorization_pow_eq_self q0.ne'
        rwa [Finsupp.prod, Nat.support_factorization] at this
      calc V ^ ω = ∏ _P ∈ q.primeFactors, V := by rw [prod_const, hω]
        _ ≤ ∏ P ∈ q.primeFactors, (P : ℝ) ^ q.factorization P := prod_le_prod₀ (fun _ _ => V0.le) hP
        _ = q := by exact_mod_cast qe
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, ← hΛ] at this
  -- the choices of the classes
  have key : ω * (r * (1 + x)) ≤ r * Λ - r / l * Λ := by
    have a1 : (1 + x) * l ≤ (l - 1) * (x + 8 * Real.log l) := by nlinarith
    have a2 : l * (ω * (1 + x)) ≤ (l - 1) * Λ := by
      calc l * (ω * (1 + x)) = ω * ((1 + x) * l) := by ring
        _ ≤ ω * ((l - 1) * (x + 8 * Real.log l)) := by gcongr
        _ = (l - 1) * (ω * Real.log V) := by rw [lV]; ring
        _ ≤ _ := by gcongr
    have a3 : ω * (1 + x) ≤ (l - 1) * Λ / l := by rw [le_div_iff₀ lp]; linarith
    calc _ = r * (ω * (1 + x)) := by ring
      _ ≤ r * ((l - 1) * Λ / l) := by gcongr
      _ = _ := by field_simp
  have c1 : (n.choose r : ℝ) ^ ω ≤ Real.exp (ω * (r * (1 + x))) := by
    rw [Real.exp_nat_mul]; gcongr; rw [hx]; exact choose_exp r1 rn
  have c2 : (2 / q : ℝ) ^ n ≤ Real.exp (n * (1 - Λ)) := by
    rw [Real.exp_nat_mul, Real.exp_sub, ← qe]; gcongr; linarith [Real.exp_one_gt_d9]
  push_cast
  calc _ ≤ Real.exp (ω * (r * (1 + x))) * Real.exp Λ ^ (n - r + 1) * (Real.exp Λ * Real.exp (n * (1 - Λ))) := by
        rw [← qe]; gcongr
    _ = Real.exp (ω * (r * (1 + x)) + (n - r + 1 : ℕ) * Λ + (Λ + n * (1 - Λ))) := by simp only [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        push_cast [Nat.cast_sub rn]
        have b1 : 4 * l ≤ r := by
          have : l ^ 2 ≤ l ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
          nlinarith
        have b2 : 4 ≤ r / l := by rw [le_div_iff₀ lp]; exact b1
        have Λ0 : 0 ≤ Λ := V0.le.trans hV
        have b3 : n * l ^ 7 / 2 ≤ r / l / 2 * Λ := by
          calc _ = r / l / 2 * V := by rw [Ve]; field_simp
            _ ≤ _ := by gcongr
        have b4 : 2 * Λ ≤ r / l / 2 * Λ := by gcongr; linarith
        nlinarith

/-- A relation modulo a product of prime powers, each with a class of r positions. -/
def Mul {n : ℕ} (κ : ℝ) (r q : ℕ) (c : Fin n → Fin n → Bool) : Prop :=
  0 < q ∧ VV n r ≤ Real.log q ∧ (∀ P ∈ q.primeFactors, VV n r ≤ (P : ℝ) ^ q.factorization P) ∧ ∃ _ : NeZero q, ∃ v : Fin n → ZMod q, (Many r v ∧ T κ v ≤ 2 / q) ∧ ∃ t, ∀ k, ∑ i, (if c k i then v i else 0) = t

lemma mul_pay {n r q d : ℕ} {l η p : ℝ} (n0 : 0 < n) (hl : l = Real.log n) (l0 : 1000 ≤ l) (h1 : l ^ 20 ≤ r) (rn : r ≤ n) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) :
    pay (n := n) p d (Mul (η / 8) r q) ≤ Real.exp (n - n * l ^ 7 / 2) := by
  by_cases h : 0 < q ∧ VV n r ≤ Real.log q ∧ ∀ P ∈ q.primeFactors, VV n r ≤ (P : ℝ) ^ q.factorization P
  · obtain ⟨q0, hV, hP⟩ := h
    haveI : NeZero q := ⟨q0.ne'⟩
    let W : Finset (Fin n → ZMod q) := univ.filter fun v => Many r v ∧ T (η / 8) v ≤ 2 / q
    have a := list_pay (d := d) n0 hη hη1 p1 p2 (show (0 : ℝ) ≤ 2 / q by positivity) W fun w hw => (mem_filter.1 hw).2.2
    have cW : (#W : ℝ) ≤ ((n.choose r ^ #q.primeFactors * q ^ (n - r + 1) : ℕ) : ℝ) := by
      refine Nat.cast_le.2 (le_trans (card_le_card fun w hw => ?_) (many_card rn))
      exact mem_fl.2 ⟨mem_univ _, (mem_fl.1 hw).2.1⟩
    refine le_trans ?_ (a.trans ((mul_le_mul_of_nonneg_right cW (by positivity)).trans (one_term n0 hl l0 h1 rn q0 hV hP)))
    unfold pay
    refine sum_le_sum fun c _ => ?_
    split_ifs with g1 g2 g2
    · exact le_rfl
    · obtain ⟨g3, g4, -, -, -, hn, v, h5, h6⟩ := g1
      exact absurd ⟨g3, g4, v, mem_filter.2 ⟨mem_univ _, h5⟩, h6⟩ g2
    · exact prod_nonneg fun k _ => wt_nonneg (by linarith) (by linarith) _
    · exact le_rfl
  · refine le_trans (le_of_eq (sum_eq_zero fun c _ => ite_eq_right fun g => h ⟨g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩)) (Real.exp_pos _).le

/-- The largest modulus. -/
@[irreducible] def qmax (n : ℕ) : ℕ := ⌊Real.exp (2 * AA n)⌋₊

lemma qmax_le (n : ℕ) : (qmax n : ℝ) ≤ Real.exp (2 * AA n) := by unfold qmax; exact Nat.floor_le (Real.exp_pos _).le

lemma le_qmax {n q : ℕ} (h : (q : ℝ) ≤ Real.exp (2 * AA n)) : q ≤ qmax n := by unfold qmax; exact Nat.le_floor h

/-- The classes and moduli together. -/
def Muls {n : ℕ} (κ : ℝ) (R Q : ℕ) (c : Fin n → Fin n → Bool) : Prop := ∃ r q : ℕ, R ≤ r ∧ r ≤ n ∧ q ≤ Q ∧ Mul κ r q c

lemma muls_pay {n R Q d : ℕ} {l η p : ℝ} (n0 : 0 < n) (hl : l = Real.log n) (l0 : 1000 ≤ l) (h1 : l ^ 20 ≤ R) (hQ : (Q : ℝ) ≤ Real.exp (2 * n)) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) :
    pay (n := n) p d (Muls (η / 8) R Q) ≤ (n + 1) * ((Real.exp (2 * n) + 1) * Real.exp (n - n * l ^ 7 / 2)) := by
  have s1 : pay (n := n) p d (Muls (η / 8) R Q) ≤ ∑ r ∈ Icc R n, pay p d (fun c : Fin n → Fin n → Bool => ∃ q ∈ range (Q + 1), Mul (η / 8) r q c) :=
    pay_exists (by linarith) (by linarith) d (Icc R n) (Muls (η / 8) R Q) (fun r c => ∃ q ∈ range (Q + 1), Mul (η / 8) r q c) fun c hc => by
      obtain ⟨r, q, a1, a2, a3, a4⟩ := hc
      exact ⟨r, mem_Icc.2 ⟨a1, a2⟩, q, mem_range.2 (Nat.lt_succ_of_le a3), a4⟩
  refine s1.trans ?_
  have each : ∀ r ∈ Icc R n, pay p d (fun c : Fin n → Fin n → Bool => ∃ q ∈ range (Q + 1), Mul (η / 8) r q c) ≤ (Real.exp (2 * n) + 1) * Real.exp (n - n * l ^ 7 / 2) := by
    intro r hr
    obtain ⟨a1, a2⟩ := mem_Icc.1 hr
    have hr' : l ^ 20 ≤ (r : ℝ) := h1.trans (Nat.cast_le.2 a1)
    refine (pay_exists (by linarith) (by linarith) d (range (Q + 1)) (fun c : Fin n → Fin n → Bool => ∃ q ∈ range (Q + 1), Mul (η / 8) r q c) (fun q c => Mul (η / 8) r q c) fun c hc => hc).trans ?_
    refine (sum_le_sum fun q _ => mul_pay (q := q) n0 hl l0 hr' a2 hη hη1 p1 p2).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : #(Icc R n) ≤ n + 1 := by rw [Nat.card_Icc]; exact Nat.sub_le _ _
  have := (Nat.cast_le (α := ℝ)).2 this
  rwa [Nat.cast_add, Nat.cast_one] at this

lemma muls_numbers {n l : ℝ} (n1 : 1 ≤ n) (l0 : 1000 ≤ l) :
    Real.exp (n * l + 2 * n) * ((n + 1) * ((Real.exp (2 * n) + 1) * Real.exp (n - n * l ^ 7 / 2))) ≤ Real.exp (-(4 / 5 * n)) := by
  have l1 : 1 ≤ l := by linarith
  have e1 : n + 1 ≤ Real.exp n := Real.add_one_le_exp n
  have e2 : Real.exp (2 * n) + 1 ≤ Real.exp (3 * n) := by
    have h1 : 1 ≤ Real.exp (2 * n) := Real.one_le_exp (by linarith)
    have h2 : 2 ≤ Real.exp n := by linarith
    calc _ ≤ Real.exp (2 * n) * Real.exp n := by nlinarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (n * l + 2 * n) * (Real.exp n * (Real.exp (3 * n) * Real.exp (n - n * l ^ 7 / 2))) := by gcongr
    _ = Real.exp (n * l + 2 * n + (n + (3 * n + (n - n * l ^ 7 / 2)))) := by simp only [← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have : 1000 * l ≤ l ^ 7 := by
          calc 1000 * l ≤ l * l := by gcongr
            _ = l ^ 2 := by ring
            _ ≤ _ := pow_le_pow_right₀ l1 (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ n by linarith)]

theorem mul_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => Muls (η / 8) (r0 n) (qmax n) (SquaresLn.tr X) := by
  obtain ⟨n₁, H1⟩ := ratio hη
  obtain ⟨n₂, H2⟩ := sizes 1000 (by norm_num)
  refine negl_count _ (max n₁ (max n₂ 1)) fun n hn p p1 p2 a ha => ?_
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n0 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have l0 := (H2 n hn2).1
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have A1 : AA n ≤ n := div_le_self (by linarith) (one_le_pow₀ (by linarith))
  refine (H1 n hn1 p p1 p2 a ha (Muls (η / 8) (r0 n) (qmax n))).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_left (muls_pay n0 rfl l0 (Nat.le_ceil _) ((qmax_le n).trans (Real.exp_le_exp.2 (by linarith))) hη hη1 p1 p2) (Real.exp_pos _).le) ?_
  exact muls_numbers nr l0

lemma val_cast {q d : ℕ} [NeZero q] (h : d ∣ q) (x : ℤ) : (((x : ZMod q).val : ℕ) : ZMod d) = (x : ZMod d) := by
  have h1 : (((x : ZMod q).val : ℕ) : ℤ) = x % q := ZMod.val_intCast x
  have : (((x : ZMod q).val : ℕ) : ZMod d) = ((((x : ZMod q).val : ℕ) : ℤ) : ZMod d) := by push_cast; rfl
  rw [this, h1, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 : (d : ℤ) ∣ q := Int.natCast_dvd_natCast.2 h
  rw [Int.emod_def]
  have : x - q * (x / q) - x = q * (-(x / q)) := by ring
  rw [this]; exact h2.mul_right _

/-- The primes below V cost at most V log V. -/
lemma small_cost {V : ℝ} (V1 : 1 ≤ V) (S : Finset ℕ) (E : ℕ → ℕ) (hS : ∀ P ∈ S, P.Prime) (h : ∀ P ∈ S, (P : ℝ) ^ E P < V) : ∑ P ∈ S, E P * Real.log P ≤ V * Real.log V := by
  have lV : 0 ≤ Real.log V := Real.log_nonneg V1
  calc _ = ∑ P ∈ S.filter (fun P => E P ≠ 0), E P * Real.log P := by
        rw [sum_filter]
        refine sum_congr rfl fun P _ => ?_
        split_ifs with h
        · rfl
        · push Not at h; rw [h]; simp
    _ ≤ ∑ _P ∈ S.filter (fun P => E P ≠ 0), Real.log V := by
        refine sum_le_sum fun P hP => ?_
        have hP := (mem_filter.1 hP).1
        have : (0 : ℝ) < P := by exact_mod_cast (hS P hP).pos
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (h P hP).le
    _ = #(S.filter fun P => E P ≠ 0) * Real.log V := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ lV
        have : S.filter (fun P => E P ≠ 0) ⊆ Icc 1 ⌊V⌋₊ := by
          intro P hP
          obtain ⟨h1, h2⟩ := mem_filter.1 hP
          have p1 : (1 : ℝ) ≤ P := by exact_mod_cast (hS P h1).one_le
          exact mem_Icc.2 ⟨(hS P h1).one_le, Nat.le_floor ((le_self_pow₀ p1 h2).trans (h P h1).le)⟩
        have := card_le_card this
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))

/-- Proposition 4.2. -/
theorem crowd_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ ∃ r : ℕ, r0 n ≤ r ∧ r ≤ n ∧ ¬ Crowd u r (VV n r * (1 + Real.log (VV n r))) := by
  obtain ⟨n₂, H2⟩ := sizes 1000 (by norm_num)
  refine negl_mono (negl_or (mul_rare hη hη1) (negl_or (atom_rare hη hη1) (class_sharp hη hη1))) (max n₂ 1) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨l0, -, l2, -⟩ := H2 n (by omega)
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3⟩ := hc
  obtain ⟨u, hu, r, r1, rn, hC⟩ := hE
  unfold Crowd at hC
  push Not at hC
  obtain ⟨S, E, hS, big⟩ := hC
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hl] at l0 l2
  have l1 : 1 ≤ l := by linarith
  have lp : 0 < l := by linarith
  have r1' : l ^ 20 ≤ r := by rw [hl]; exact (Nat.le_ceil _).trans (by exact_mod_cast r1)
  have rp : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) r1'
  have rn' : (r : ℝ) ≤ n := by exact_mod_cast rn
  obtain ⟨V, hV⟩ : ∃ V, V = VV n r := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = AA n := ⟨_, rfl⟩
  have Ae : A = n / l ^ 10 := by rw [hA, hl]; rfl
  have Ve : V = n * l ^ 8 / r := by rw [hV, hl]; rfl
  have V1 : l ≤ V := by
    rw [Ve, le_div_iff₀ rp]
    have : l ≤ l ^ 8 := le_self_pow₀ l1 (by norm_num)
    calc l * r ≤ l ^ 8 * n := by gcongr
      _ = _ := by ring
  have VA : V ≤ A := by
    rw [Ve, Ae, div_le_div_iff₀ rp (by positivity)]
    calc (n : ℝ) * l ^ 8 * l ^ 10 = n * l ^ 18 := by ring
      _ ≤ n * l ^ 20 := by gcongr n * ?_; exact pow_le_pow_right₀ l1 (by norm_num)
      _ ≤ _ := by gcongr
  have V2 : 2 * Real.log V ≤ A := by
    have Vn : V ≤ n := VA.trans (by rw [Ae]; exact div_le_self nr.le (one_le_pow₀ l1))
    have h1 : Real.log V ≤ l := by rw [hl]; exact Real.log_le_log (by linarith) Vn
    have h2 : 2 * l ≤ A := by
      rw [Ae, le_div_iff₀ (by positivity)]
      calc 2 * l * l ^ 10 = 2 * l ^ 11 := by ring
        _ ≤ 1000 * l ^ 100 := by gcongr <;> norm_num
        _ ≤ _ := l2
    linarith
  rw [← hV] at big
  -- the large prime powers
  let S1 := S.filter fun P : ℕ => V ≤ (P : ℝ) ^ E P
  have sm := small_cost (V := V) (by linarith) (S.filter fun P : ℕ => ¬ V ≤ (P : ℝ) ^ E P) E (fun P hP => (hS P (mem_filter.1 hP).1).1) fun P hP => not_le.1 (mem_filter.1 hP).2
  have sp := sum_filter_add_sum_filter_not S (fun P : ℕ => V ≤ (P : ℝ) ^ E P) fun P => (E P : ℝ) * Real.log P
  have big1 : V ≤ ∑ P ∈ S1, E P * Real.log P := by show V ≤ ∑ P ∈ S.filter _, _; linarith
  have E1 : ∀ e : ℕ, ∀ P : ℕ, V ≤ (P : ℝ) ^ e → e ≠ 0 := by rintro e P h rfl; rw [pow_zero] at h; linarith
  obtain ⟨S', sS, e, he, q1, q2⟩ := pick (V := V) (A := A) (by linarith) VA V2 E S1 (fun P hP => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    obtain ⟨pP, c, hc⟩ := hS P h1
    refine ⟨pP, h2, ?_⟩
    by_contra h
    refine absurd (c3 u hu P pP (by rw [← hA]; exact not_le.1 h) c) (not_lt.2 (r1.trans (hc.trans (card_le_card fun k hk => ?_))))
    refine mem_fl.2 ⟨mem_univ _, dvd_trans ?_ (mem_fl.1 hk).2⟩
    exact_mod_cast dvd_pow_self P (E1 _ P h2)) big1
  have pS : ∀ P ∈ S', P.Prime := fun P hP => (hS P (mem_filter.1 (sS hP)).1).1
  -- the modulus
  let f : ℕ →₀ ℕ := Finsupp.indicator S' fun P _ => e P
  have fP : ∀ P ∈ S', f P = e P := fun P hP => Finsupp.indicator_of_mem hP _
  have fs : f.support = S' := by
    ext P
    rw [Finsupp.mem_support_iff]
    constructor
    · intro h
      by_contra h2
      exact h (Finsupp.indicator_of_notMem h2 _)
    · intro h
      rw [fP P h]; exact E1 _ P (he P h).2
  obtain ⟨q, hq⟩ : ∃ q, q = f.prod (· ^ ·) := ⟨_, rfl⟩
  have qf : q.factorization = f := by rw [hq]; exact Nat.prod_pow_factorization_eq_self (by rw [fs]; exact pS)
  have qp : q.primeFactors = S' := by rw [← Nat.support_factorization, qf, fs]
  have qe : q = ∏ P ∈ S', P ^ e P := by rw [hq, Finsupp.prod, fs]; exact prod_congr rfl fun P hP => by rw [fP P hP]
  have q0 : 0 < q := by rw [qe]; exact prod_pos fun P hP => pow_pos (pS P hP).pos _
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  have lq : Real.log q = ∑ P ∈ S', e P * Real.log P := by
    rw [qe]; push_cast
    rw [Real.log_prod fun P hP => by have : (0 : ℝ) < P := by exact_mod_cast (pS P hP).pos
                                     positivity]
    exact sum_congr rfl fun P _ => Real.log_pow _ _
  haveI : NeZero q := ⟨q0.ne'⟩
  rw [← lq] at q1 q2
  have qA : (q : ℝ) ≤ Real.exp (2 * A) := (Real.log_le_iff_le_exp qr).1 q2
  have hT : T (η / 8) (fun k => (u k : ZMod q)) ≤ 2 / q := by
    by_contra h
    have h := not_le.1 h
    refine absurd (c2 u hu q inferInstance h) (not_le.2 (lt_of_le_of_lt ?_ h))
    rw [← hA, Real.exp_neg, ← one_div]
    calc 1 / Real.exp (2 * A) ≤ 1 / q := one_div_le_one_div_of_le qr qA
      _ ≤ _ := by gcongr; norm_num
  refine c1 ⟨r, q, r1, rn, le_qmax (by rw [← hA]; exact qA), q0, by rw [← hV]; exact q1, fun P hP => ?_, inferInstance, fun k => (u k : ZMod q), ⟨fun P hP => ?_, hT⟩, rela_mod hu⟩
  · rw [qp] at hP
    rw [← hV, qf, fP P hP]; exact (he P hP).2
  · have hP' := hP
    rw [qp] at hP
    obtain ⟨-, c, hc⟩ := hS P (mem_filter.1 (sS hP)).1
    refine ⟨(c : ZMod (P ^ q.factorization P)), hc.trans (card_le_card fun k hk => ?_)⟩
    refine mem_fl.2 ⟨mem_univ _, ?_⟩
    rw [val_cast (Nat.ordProj_dvd q P), ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine dvd_trans ?_ (mem_fl.1 hk).2
    rw [qf, fP P hP]
    exact_mod_cast pow_dvd_pow P (he P hP).1

end SquaresSh
