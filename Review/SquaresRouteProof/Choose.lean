module

public import Review.SquaresRouteProof.Rankin
public import Review.SquaresAtomsProof.Size
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! # A modulus of moderate size with many large common divisors -/

noncomputable section
namespace SquaresRt
open Finset SquaresAt
open scoped Classical

/-- The sizes of the first e classes of the prime P. -/
def SS {n : ℕ} (b : Fin n → ℕ) (P e : ℕ) : ℝ := ∑ i ∈ Icc 1 e, (#{k | P ^ i ∣ b k} : ℝ)

lemma total {n N : ℕ} (hN : N ≠ 0) (b : Fin n → ℕ) : ∑ k, Real.log (Nat.gcd N (b k)) = ∑ P ∈ N.primeFactors, Real.log P * SS b P (N.factorization P) := by
  simp only [log_gcd N _ hN]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  unfold SS
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma SS_succ {n : ℕ} (b : Fin n → ℕ) (P e : ℕ) : SS b P (e + 1) = SS b P e + #{k | P ^ (e + 1) ∣ b k} := by
  unfold SS; rw [sum_Icc_succ_top (by omega)]

lemma cls_anti {n : ℕ} (b : Fin n → ℕ) (P : ℕ) {i j : ℕ} (h : i ≤ j) : (#{k | P ^ j ∣ b k} : ℝ) ≤ #{k | P ^ i ∣ b k} := by
  refine Nat.cast_le.2 (card_le_card fun k hk => ?_)
  exact mem_fl.2 ⟨mem_univ _, (pow_dvd_pow P h).trans (mem_fl.1 hk).2⟩

lemma SS_low {n : ℕ} (b : Fin n → ℕ) (P : ℕ) : ∀ e : ℕ, (e : ℝ) * #{k | P ^ e ∣ b k} ≤ SS b P e
  | 0 => by simp [SS]
  | e + 1 => by
    rw [SS_succ]
    have h := SS_low b P e
    have h2 := cls_anti b P (Nat.le_succ e)
    push_cast
    have : (e : ℝ) * #{k | P ^ (e + 1) ∣ b k} ≤ e * #{k | P ^ e ∣ b k} := by gcongr
    linarith

lemma SS_up {n : ℕ} (b : Fin n → ℕ) (P : ℕ) : ∀ e : ℕ, SS b P e ≤ e * #{k | P ^ 1 ∣ b k}
  | 0 => by simp [SS]
  | e + 1 => by
    rw [SS_succ]
    have h := SS_up b P e
    have h2 := cls_anti b P (show 1 ≤ e + 1 by omega)
    push_cast; linarith

/-- The averages decrease. -/
lemma SS_avg {n : ℕ} (b : Fin n → ℕ) (P e : ℕ) : ∀ t : ℕ, (e : ℝ) * SS b P (e + t) ≤ (e + t : ℕ) * SS b P e
  | 0 => by simp
  | t + 1 => by
    have h := SS_avg b P e t
    have h1 := SS_low b P e
    have h2 := cls_anti b P (show e ≤ e + t + 1 by omega)
    rw [← add_assoc, SS_succ]
    have : (e : ℝ) * #{k | P ^ (e + t + 1) ∣ b k} ≤ e * #{k | P ^ e ∣ b k} := by gcongr
    push_cast at h ⊢; linarith

lemma sig_prod (H : Finset ℕ) (e : ℕ → ℕ) (hH : ∀ P ∈ H, P.Prime) : sig (∏ P ∈ H, P ^ e P) ≤ Real.exp (∑ P ∈ H, 4 / Real.sqrt P) := by
  induction H using Finset.induction_on with
  | empty => simp [sig]
  | insert P H hP ih =>
    rw [prod_insert hP, sum_insert hP, Real.exp_add]
    refine (sig_mul _ _).trans ?_
    exact mul_le_mul (sig_pow (hH P (mem_insert_self _ _)) _) (ih fun Q hQ => hH Q (mem_insert_of_mem hQ)) (sig_nonneg _) (Real.exp_pos _).le

/-- A part with a sum in a prescribed range. -/
lemma part (G : Finset ℕ) (x : ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : ∀ P ∈ G, x P ≤ B) (h : A ≤ ∑ P ∈ G, x P) :
    ∃ H ⊆ G, A ≤ ∑ P ∈ H, x P ∧ ∑ P ∈ H, x P ≤ A + B := by
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, h, by simp; positivity⟩
  | insert P G hP ih =>
    by_cases h1 : A ≤ ∑ P ∈ G, x P
    · obtain ⟨H, h2, h3⟩ := ih (fun Q hQ => hx Q (mem_insert_of_mem hQ)) h1
      exact ⟨H, h2.trans (subset_insert _ _), h3⟩
    · refine ⟨insert P G, subset_rfl, h, ?_⟩
      rw [sum_insert hP]
      have := hx P (mem_insert_self _ _)
      linarith

/-- The cap for one prime. -/
lemma cap {n : ℕ} (b : Fin n → ℕ) {P a : ℕ} (hP : P.Prime) {L ρ θ : ℝ} (L0 : 0 < L) (ha : 1 ≤ a) (hs : Real.log P ≤ L / 4) (hθ : 4 ≤ θ * (L / 4))
    (hρ : ρ * a ≤ SS b P a) (hg : 4 / Real.sqrt P ≤ θ * (a * Real.log P)) (θ0 : 0 ≤ θ) :
    ∃ e : ℕ, e * Real.log P ≤ L / 2 ∧ ρ * e ≤ SS b P e ∧ 4 / Real.sqrt P ≤ θ * (e * Real.log P) ∧ (e = a ∨ L / 4 ≤ e * Real.log P) ∧ 1 ≤ e := by
  by_cases h : a * Real.log P ≤ L / 2
  · exact ⟨a, h, hρ, hg, Or.inl rfl, ha⟩
  have h := not_le.1 h
  have lP : 0 < Real.log P := Real.log_pos (by exact_mod_cast hP.one_lt)
  obtain ⟨e, he⟩ : ∃ e, e = ⌈L / 4 / Real.log P⌉₊ := ⟨_, rfl⟩
  have e1 : L / 4 / Real.log P ≤ e := he ▸ Nat.le_ceil _
  have e2 : (e : ℝ) ≤ L / 4 / Real.log P + 1 := he ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have e3 : L / 4 ≤ e * Real.log P := by rwa [div_le_iff₀ lP] at e1
  have e4 : e * Real.log P ≤ L / 2 := by
    calc _ ≤ (L / 4 / Real.log P + 1) * Real.log P := by gcongr
      _ = L / 4 + Real.log P := by field_simp
      _ ≤ _ := by linarith
  have e0 : 1 ≤ e := by rw [he]; exact Nat.ceil_pos.2 (by positivity)
  have ea : e ≤ a := by
    have : (e : ℝ) * Real.log P < a * Real.log P := by linarith
    have := lt_of_mul_lt_mul_right this lP.le
    exact_mod_cast this.le
  refine ⟨e, e4, ?_, ?_, Or.inr e3, e0⟩
  · have := SS_avg b P e (a - e)
    rw [Nat.add_sub_cancel' ea] at this
    have a0 : (0 : ℝ) < a := by exact_mod_cast ha
    have e00 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have h2 : (e : ℝ) * (ρ * a) ≤ a * SS b P e := (mul_le_mul_of_nonneg_left hρ e00).trans this
    have h3 : (a : ℝ) * (ρ * e) ≤ a * SS b P e := by linarith
    exact le_of_mul_le_mul_left h3 a0
  · have s1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.2 (by exact_mod_cast hP.one_le)
    calc 4 / Real.sqrt P ≤ 4 := div_le_self (by norm_num) s1
      _ ≤ θ * (L / 4) := hθ
      _ ≤ _ := by gcongr

theorem choose_modulus {n N : ℕ} (n0 : 0 < n) (hN : N ≠ 0) (b : Fin n → ℕ) {L ρ θ A B : ℝ} (L0 : 0 < L) (ρ0 : 0 ≤ ρ) (θ0 : 0 < θ) (hθ : 4 ≤ θ * (L / 4))
    (hA : A ≤ ∑ k, Real.log (Nat.gcd N (b k))) (hB : Real.log N ≤ B) (big : ∀ P : ℕ, P.Prime → Real.exp (L / 4) < P → (#{k | P ∣ b k} : ℝ) < ρ)
    (mid : ∀ P : ℕ, P.Prime → Real.sqrt n < P → 4 / Real.sqrt P ≤ θ * Real.log P)
    (num : ρ * B + (Real.sqrt n * (4 / θ) + L / 4) * n ≤ A) :
    ∃ q : ℕ, 0 < q ∧ L / 4 ≤ Real.log q ∧ Real.log q ≤ 3 * L / 4 ∧ ρ * Real.log q ≤ ∑ k, Real.log (Nat.gcd q (b k)) ∧ sig q ≤ Real.exp (θ * Real.log q) := by
  let a : ℕ → ℕ := N.factorization
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have logN : Real.log N = ∑ P ∈ N.primeFactors, (a P : ℝ) * Real.log P := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
    · exact sum_congr rfl fun P _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro P hP
      have := (Nat.prime_of_mem_primeFactors hP).pos
      positivity
  have lp : ∀ P ∈ N.primeFactors, 0 < Real.log P := fun P hP => Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hP).one_lt)
  have a1 : ∀ P ∈ N.primeFactors, 1 ≤ a P := fun P hP => (Nat.prime_of_mem_primeFactors hP).factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hP)
  have cn : ∀ Q : ℕ, (#{k | Q ∣ b k} : ℝ) ≤ n := fun Q => by exact_mod_cast (card_le_univ _).trans (by simp)
  have S0 : ∀ P e, SS b P e ≤ e * n := fun P e => (SS_up b P e).trans (mul_le_mul_of_nonneg_left (cn _) (Nat.cast_nonneg _))
  let G := N.primeFactors.filter fun P => ρ * a P ≤ SS b P (a P) ∧ 4 / Real.sqrt P ≤ θ * (a P * Real.log P)
  have split : ∀ P ∈ N.primeFactors, Real.log P * SS b P (a P) ≤ ρ * (a P * Real.log P) + (if (P : ℝ) ≤ Real.sqrt n then 4 / θ * n else 0) + (if P ∈ G then (a P * Real.log P) * n else 0) := by
    intro P hP
    have l0 := lp P hP
    have t1 : 0 ≤ ρ * (a P * Real.log P) := by positivity
    have t2 : (0 : ℝ) ≤ if (P : ℝ) ≤ Real.sqrt n then 4 / θ * n else 0 := by split_ifs <;> positivity
    have t3 : 0 ≤ if P ∈ G then (a P * Real.log P) * n else 0 := by split_ifs <;> positivity
    have up : Real.log P * SS b P (a P) ≤ (a P * Real.log P) * n := by
      calc _ ≤ Real.log P * (a P * n) := by gcongr; exact S0 _ _
        _ = _ := by ring
    by_cases h1 : ρ * a P ≤ SS b P (a P)
    · by_cases h2 : 4 / Real.sqrt P ≤ θ * (a P * Real.log P)
      · rw [ite_eq_left (show P ∈ G from mem_filter.2 ⟨hP, h1, h2⟩)]; linarith
      · have h2 := not_le.1 h2
        have pP := Nat.prime_of_mem_primeFactors hP
        have hs : (P : ℝ) ≤ Real.sqrt n := by
          by_contra hc
          have := mid P pP (not_le.1 hc)
          have a1' : (1 : ℝ) ≤ a P := by exact_mod_cast a1 P hP
          have : θ * Real.log P ≤ θ * (a P * Real.log P) := by gcongr; exact le_mul_of_one_le_left l0.le a1'
          linarith
        rw [ite_eq_left hs]
        have s1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.2 (by exact_mod_cast pP.one_le)
        have h3 : 4 / Real.sqrt P ≤ 4 := div_le_self (by norm_num) s1
        have h4 : a P * Real.log P ≤ 4 / θ := by rw [le_div_iff₀ θ0]; linarith
        have : (a P * Real.log P) * n ≤ 4 / θ * n := by gcongr
        linarith
    · have h1 := not_le.1 h1
      have : Real.log P * SS b P (a P) ≤ Real.log P * (ρ * a P) := by gcongr
      linarith
  have few : ∑ P ∈ N.primeFactors, (if (P : ℝ) ≤ Real.sqrt n then 4 / θ * n else 0) ≤ Real.sqrt n * (4 / θ * n) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    gcongr
    calc (#(N.primeFactors.filter fun P : ℕ => (P : ℝ) ≤ Real.sqrt n) : ℝ) ≤ #(Icc 1 ⌊Real.sqrt n⌋₊) := by
          refine Nat.cast_le.2 (card_le_card fun P hP => ?_)
          have h := mem_fl.1 hP
          exact mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors h.1).pos, Nat.le_floor h.2⟩
      _ ≤ _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have GG : L / 4 ≤ ∑ P ∈ G, a P * Real.log P := by
    have h := hA.trans ((total hN b).le.trans (sum_le_sum split))
    have sG : ∑ P ∈ N.primeFactors, (if P ∈ G then (a P * Real.log P) * n else 0) = (∑ P ∈ G, a P * Real.log P) * n := by
      rw [← sum_subset (filter_subset _ _) (fun P _ h => ite_eq_right h), sum_mul]
      exact sum_congr rfl fun P hP => ite_eq_left hP
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← logN, sG] at h
    have h2 : ρ * Real.log N ≤ ρ * B := by gcongr
    have h3 : (L / 4) * n ≤ (∑ P ∈ G, a P * Real.log P) * n := by linarith
    exact le_of_mul_le_mul_right h3 nr
  have small : ∀ P ∈ G, Real.log P ≤ L / 4 := by
    intro P hP
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hP
    by_contra hc
    have pP := Nat.prime_of_mem_primeFactors h1
    have P0 : (0 : ℝ) < P := by exact_mod_cast pP.pos
    have := big P pP ((Real.lt_log_iff_exp_lt P0).1 (not_le.1 hc))
    have h3 := SS_up b P (a P)
    rw [pow_one] at h3
    have a0 : (0 : ℝ) < a P := by exact_mod_cast a1 P h1
    have : (a P : ℝ) * #{k | P ∣ b k} < a P * ρ := by gcongr
    linarith
  have caps : ∀ P, ∃ e : ℕ, P ∈ G → e * Real.log P ≤ L / 2 ∧ ρ * e ≤ SS b P e ∧ 4 / Real.sqrt P ≤ θ * (e * Real.log P) ∧ (e = a P ∨ L / 4 ≤ e * Real.log P) ∧ 1 ≤ e := by
    intro P
    by_cases hP : P ∈ G
    · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hP
      obtain ⟨e, h⟩ := cap b (Nat.prime_of_mem_primeFactors h1) L0 (a1 P h1) (small P hP) hθ h2 h3 θ0.le
      exact ⟨e, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose e he using caps
  have Gp : ∀ P ∈ G, P.Prime := fun P hP => Nat.prime_of_mem_primeFactors (mem_filter.1 hP).1
  have x0 : ∀ P ∈ G, 0 ≤ (e P : ℝ) * Real.log P := fun P hP => mul_nonneg (Nat.cast_nonneg _) (lp P (mem_filter.1 hP).1).le
  have ge : L / 4 ≤ ∑ P ∈ G, (e P : ℝ) * Real.log P := by
    by_cases h : ∃ P ∈ G, L / 4 ≤ e P * Real.log P
    · obtain ⟨P, hP, h⟩ := h
      exact h.trans (single_le_sum (f := fun P => (e P : ℝ) * Real.log P) x0 hP)
    · push Not at h
      refine GG.trans (le_of_eq (sum_congr rfl fun P hP => ?_))
      rw [((he P hP).2.2.2.1).resolve_right (not_le.2 (h P hP))]
  obtain ⟨H, HG, h1, h2⟩ := part G _ (by positivity : 0 ≤ L / 4) (by positivity : 0 ≤ L / 2) (fun P hP => (he P hP).1) ge
  let f : ℕ →₀ ℕ := Finsupp.onFinset H (fun P => if P ∈ H then e P else 0) (by intro P h; by_contra hP; exact h (ite_eq_right hP))
  have fs : f.support = H := by
    ext P
    rw [Finsupp.mem_support_iff]
    show (if P ∈ H then e P else 0) ≠ 0 ↔ _
    constructor
    · intro h; by_contra hP; exact h (ite_eq_right hP)
    · intro hP; rw [ite_eq_left hP]; have := (he P (HG hP)).2.2.2.2; omega
  have fe : ∀ P ∈ H, f P = e P := fun P hP => ite_eq_left hP
  obtain ⟨q, hq⟩ : ∃ q, q = ∏ P ∈ H, P ^ e P := ⟨_, rfl⟩
  have qf : q.factorization = f := by
    rw [hq, ← Nat.prod_pow_factorization_eq_self (f := f) (by rw [fs]; exact fun P hP => Gp P (HG hP))]
    congr 1
    rw [Finsupp.prod, fs]
    exact prod_congr rfl fun P hP => by rw [fe P hP]
  have q0 : 0 < q := by rw [hq]; exact prod_pos fun P hP => pow_pos (Gp P (HG hP)).pos _
  have qp : q.primeFactors = H := by rw [← Nat.support_factorization, qf, fs]
  have lq : Real.log q = ∑ P ∈ H, (e P : ℝ) * Real.log P := by
    rw [hq, Nat.cast_prod, Real.log_prod]
    · exact sum_congr rfl fun P _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro P hP
      have := (Gp P (HG hP)).pos
      positivity
  refine ⟨q, q0, by rw [lq]; exact h1, by rw [lq]; linarith, ?_, ?_⟩
  · rw [total q0.ne', qp, lq, mul_sum]
    refine sum_le_sum fun P hP => ?_
    rw [qf, fe P hP]
    have l0 := lp P (mem_filter.1 (HG hP)).1
    calc _ = Real.log P * (ρ * e P) := by ring
      _ ≤ _ := by gcongr; exact (he P (HG hP)).2.1
  · rw [lq, hq, mul_sum]
    refine (sig_prod H e fun P hP => Gp P (HG hP)).trans (Real.exp_le_exp.2 (sum_le_sum fun P hP => (he P (HG hP)).2.2.1))

end SquaresRt
