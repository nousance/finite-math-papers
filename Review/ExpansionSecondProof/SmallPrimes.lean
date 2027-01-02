module

public import Review.ExpansionSecondProof.Masks
public import Review.ExpansionSecondProof.Numbers

@[expose] public section

/-! # Orders on a fixed set of primes -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- Orders in the list at the size m: supported on primes up to D and of size about exp(0.31m). -/
structure SmallOrder (D m h : ℕ) : Prop where
  ne_zero : h ≠ 0
  primes : ∀ p, p.Prime → p ∣ h → p ≤ D
  ge : Real.exp (0.31 * m) ≤ h
  le : (h : ℝ) ≤ D * Real.exp (0.31 * m)

/-- Numbers with all primes up to D and all exponents below T. -/
theorem card_smooth_le (D T : ℕ) (S : Finset ℕ) (hS : ∀ h ∈ S, h ≠ 0 ∧ h < 2 ^ T ∧
    ∀ p, p.Prime → p ∣ h → p ≤ D) : S.card ≤ T ^ (D + 1) := by
  calc S.card ≤ (Fintype.piFinset fun _ : Fin (D+1) => range T).card := by
        refine card_le_card_of_injOn (fun h (p : Fin (D+1)) => h.factorization p) ?_ ?_
        · intro h hh
          obtain ⟨h₀, h₁, _⟩ := hS h hh
          refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun p => mem_range.mpr ?_)
          have hT : 0 < T := by
            rcases Nat.eq_zero_or_pos T with h0 | h0
            · rw [h0] at h₁; omega
            · exact h0
          by_cases hp : (p : ℕ).Prime
          · have h₂ : (p : ℕ) ^ h.factorization p ≤ h := Nat.ordProj_le p h₀
            have h₃ : 2 ^ h.factorization p ≤ (p : ℕ) ^ h.factorization p :=
              Nat.pow_le_pow_left hp.two_le _
            exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h₃.trans_lt (h₂.trans_lt h₁))
          · exact (Nat.factorization_eq_zero_of_not_prime h hp).trans_lt hT
        · intro h hh h' hh' he
          obtain ⟨h₀, _, h₂⟩ := hS h hh
          obtain ⟨h₀', _, h₂'⟩ := hS h' hh'
          apply Nat.eq_of_factorization_eq h₀ h₀'
          intro p
          by_cases hp : p ≤ D
          · exact congrFun he ⟨p, by omega⟩
          · have z (n : ℕ) (hn : ∀ p, p.Prime → p ∣ n → p ≤ D) : n.factorization p = 0 := by
              by_cases hpp : p.Prime
              · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hp (hn p hpp hd)
              · exact Nat.factorization_eq_zero_of_not_prime n hpp
            rw [z h h₂, z h' h₂']
    _ = _ := by simp

/-- An eligible small order at the array x. -/
def SmallElig (D : ℕ) {m N : ℕ} (x : Fin N → Fin m → Fin 5) : Prop :=
  ∃ h, SmallOrder D m h ∧ ∃ v ∈ box m h, PrimV (res h v) ∧ KillsV (res h v) x

theorem eventually_exp_small {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ m : ℕ in atTop, A * Real.exp (-(c * m)) ≤ C := by
  filter_upwards [eventually_poly_le (A / C) 0 hc] with m hm
  rw [pow_zero, mul_one, div_le_iff₀ hC] at hm
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm C]
  exact hm

variable {m : ℕ}

/-- The probability of a thin annihilator. -/
theorem mass_thin_le {ρ δ γ : ℝ} {K : ℕ} (hK : 3 ≤ K) (hl : Law (orig ρ δ))
    (hc : ∀ a, orig ρ δ a ≤ 0.51) (hγ : γ * Real.log (20 * K) = 0.05) :
    mass (weight fun _ : Fin (m+1) => origCol ρ δ m) (Thin γ K) ≤
      K * Real.exp (-(0.57 * m)) := by
  have hcol : Law (origCol ρ δ m) := Law.weight fun _ => hl
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hcol
  have hK₀ : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let V (d : ℕ) : Finset (Fin m → ℕ) := (box m d).filter fun v => PrimV (res d v) ∧
    ((univ.filter fun i => res d v i ≠ 0).card : ℝ) < γ * m
  refine (mass_mono hlaw.nonneg (F := fun x => ∃ d ∈ Ico 3 K, ∃ v ∈ V d, KillsV (res d v) x)
    fun x ⟨d, hd, v, hv, hp, hk, hs⟩ => ⟨d, hd, v, mem_filter.mpr ⟨hv, hp, hs⟩, hk⟩).trans ?_
  refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := Real.exp (-(0.57*m))) fun d hd => ?_).trans ?_
  · obtain ⟨hd3, hdK⟩ := mem_Ico.mp hd
    have : NeZero d := ⟨by omega⟩
    refine (mass_exists_mem_le_card hlaw.nonneg (V d) _ (c := 0.51 ^ (m+1)) fun v hv => ?_).trans ?_
    · rw [mass_kills]
      exact pow_le_pow_left₀ (mass_nonneg hcol.nonneg _)
        (mass_prim_le hl hc hd3 (mem_filter.mp hv).2.1) _
    · have hcard : ((V d).card : ℝ) ≤ Real.exp (0.1 * m) := by
        have h₁ : (V d).card ≤ (univ.filter fun v : Fin m → ZMod d =>
            ((univ.filter fun i => v i ≠ 0).card : ℝ) < γ * m).card := by
          refine card_le_card_of_injOn (res d) (fun v hv => ?_) fun v hv v' hv' he => ?_
          · exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩)
          · funext i
            have h₂ := congrFun he i
            rw [← res_val (mem_filter.mp hv).1 i, ← res_val (mem_filter.mp hv').1 i, h₂]
        refine (Nat.cast_le.mpr h₁).trans ?_
        have hθ : (0:ℝ) < 1 / (20 * K) := by positivity
        have hθ' : 1 / (20 * (K:ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (3:ℝ) ≤ K := by exact_mod_cast hK
          linarith
        refine (card_thin_le hθ hθ').trans ?_
        have e₁ : (1 / (20 * (K:ℝ))) ^ (-(γ * m)) = Real.exp (0.05 * m) := by
          rw [Real.rpow_def_of_pos hθ, one_div, Real.log_inv]
          congr 1
          linear_combination (m:ℝ) * hγ
        have e₂ : (1 + 1 / (20 * (K:ℝ)) * d) ^ m ≤ Real.exp (0.05 * m) := by
          have h₂ : 1 + 1 / (20 * (K:ℝ)) * d ≤ Real.exp 0.05 := by
            have h₃ : 1 / (20 * (K:ℝ)) * d ≤ 0.05 := by
              rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
              have : (d:ℝ) ≤ K := by exact_mod_cast hdK.le
              linarith
            linarith [Real.add_one_le_exp (0.05:ℝ)]
          calc _ ≤ Real.exp 0.05 ^ m := pow_le_pow_left₀ (by positivity) h₂ m
            _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [e₁]
        calc _ ≤ Real.exp (0.05*m) * Real.exp (0.05*m) :=
              mul_le_mul_of_nonneg_left e₂ (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have h51 : (0.51:ℝ) ^ (m+1) ≤ Real.exp (-(0.67 * m)) := by
        calc (0.51:ℝ) ^ (m+1) ≤ 0.51 ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ Real.exp (-0.673) ^ m := pow_le_pow_left₀ (by norm_num) log_051 m
          _ = Real.exp (m * -0.673) := (Real.exp_natCast_mul _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      calc _ ≤ Real.exp (0.1*m) * Real.exp (-(0.67*m)) :=
            mul_le_mul hcard h51 (by positivity) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le K 3

/-- The probability of a failing annihilator with moderate probability. -/
theorem mass_failing_le {ρ δ b A : ℝ} {K D h : ℕ} (hl : Law (orig ρ δ)) (hD : 1 ≤ D)
    (hA : A = 10 + Real.log (4 * D)) (hh : h ≠ 0)
    (hfail : ∀ d ∈ h.divisors, ∀ [NeZero d],
      ((univ.filter fun v : Fin m → ZMod d => Fail b K v).card : ℝ) ≤
        Real.exp (-(A * m)) * (d : ℝ)^m) :
    mass (weight fun _ : Fin (m+1) => origCol ρ δ m) (Failing ρ δ b K D h) ≤
      h.divisors.card * (4 * D * Real.exp (-(10 * m))) := by
  have hcol : Law (origCol ρ δ m) := Law.weight fun _ => hl
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hcol
  have hD₀ : (1:ℝ) ≤ D := by exact_mod_cast hD
  refine mass_exists_mem_le_card hlaw.nonneg _ _ fun d hd => ?_
  have hdh := Nat.dvd_of_mem_divisors hd
  have hd₀ : NeZero d := ⟨fun h0 => hh (by rw [h0] at hdh; exact Nat.eq_zero_of_zero_dvd hdh)⟩
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  let V := (box m d).filter fun v => (∃ _ : NeZero d, Fail b K (res d v)) ∧
    d * mass (origCol ρ δ m) (fun y => test (res d v) y = 0) ≤ 4 * D
  refine (mass_mono hlaw.nonneg (F := fun x => ∃ v ∈ V, KillsV (res d v) x)
    fun x ⟨v, hv, hk, hf, hP⟩ => ⟨v, mem_filter.mpr ⟨hv, hf, hP⟩, hk⟩).trans ?_
  refine (mass_exists_mem_le_card hlaw.nonneg V _ (c := (4*D/d)^(m+1)) fun v hv => ?_).trans ?_
  · rw [mass_kills]
    apply pow_le_pow_left₀ (mass_nonneg hcol.nonneg _)
    rw [le_div_iff₀' (by linarith)]
    exact (mem_filter.mp hv).2.2
  · have hcard : (V.card : ℝ) ≤ Real.exp (-(A*m)) * (d:ℝ)^m := by
      refine le_trans ?_ (hfail d hd)
      have h₁ : V.card ≤ (univ.filter fun v : Fin m → ZMod d => Fail b K v).card := by
        refine card_le_card_of_injOn (res d) (fun v hv => ?_) fun v hv v' hv' he => ?_
        · obtain ⟨_, hf⟩ := (mem_filter.mp hv).2.1
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hf⟩)
        · funext i
          have h₂ := congrFun he i
          rw [← res_val (mem_filter.mp hv).1 i, ← res_val (mem_filter.mp hv').1 i, h₂]
      exact_mod_cast h₁
    have h4 : (0:ℝ) < 4 * D := by linarith
    have e₁ : Real.exp (-(A*m)) * (4*D:ℝ)^m = Real.exp (-(10*m)) := by
      have : (4*D:ℝ)^m = Real.exp (m * Real.log (4*D)) := by
        rw [Real.exp_natCast_mul, Real.exp_log h4]
      rw [this, ← Real.exp_add, hA]; congr 1; ring
    calc (V.card : ℝ) * (4*D/d)^(m+1) ≤ Real.exp (-(A*m)) * (d:ℝ)^m * (4*D/d)^(m+1) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Real.exp (-(A*m)) * (4*D:ℝ)^m * (4*D) / d := by
          rw [div_pow, pow_succ, pow_succ]
          field_simp
      _ = 4 * D * Real.exp (-(10*m)) / d := by rw [e₁]; ring
      _ ≤ _ := div_le_self (by positivity) hd₁

/-- The counted event at one order, averaged over the masks. -/
theorem counted_total {ρ δ b γ lm Pl : ℝ} {K h : ℕ} (hρ : 0 ≤ ρ) (hρ3 : ρ ≤ 1/1000)
    (h₂ : ρ * Real.exp (1/lm) ≤ 0.1) (hδ4 : |δ| ≤ 1/10^4) (hlm₀ : 0 < lm) (hlm₂ : lm ≤ 0.005)
    (hs : Sizes b γ (lm * m) K m) (hh : h ≠ 0) (hge : Real.exp (0.31*m) ≤ h)
    (hDiv : (h.divisors.card : ℝ) ≤ Pl) (hPl₀ : 0 ≤ Pl) :
    mass (weight fun _ : Fin (m+1) => origCol ρ δ m) (Counted b γ K h) ≤
      4 * (m+1) * Real.exp (-(0.8*m)) + 4 * (Pl * Real.exp (-(0.302*m))) := by
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hδ3 : |δ| ≤ 1/1000 := hδ4.trans (by norm_num)
  rw [mass_mask]
  have hmask := law_mask (m := m) (N := m+1) hρ (show ρ ≤ 1 by linarith)
  have hbad := mass_bad_mask (m := m) (N := m+1) hρ (show ρ ≤ 1 by linarith)
    (T := 1/lm) (s := lm*m) (by positivity)
  have hbad' : mass (maskLaw ρ m (m+1)) (fun μ => ¬ GoodMask (lm*m) μ) ≤
      4 * (m+1) * Real.exp (-(0.8*m)) := by
    refine hbad.trans ?_
    have h₁ : 1/lm * (lm*m) = m := by field_simp
    have h₃ : (1 + ρ * Real.exp (1/lm)) ^ (m+1+m) ≤ Real.exp (0.1 * (2*m+1)) := by
      calc _ ≤ Real.exp 0.1 ^ (m+1+m) := by
            apply pow_le_pow_left₀ (by positivity)
            linarith [Real.add_one_le_exp (0.1:ℝ)]
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h₁]
    have h₄ : Real.exp 0.1 ≤ 2 := by
      have h := exp_div_le (k := 1) (n := 10) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h
    calc _ ≤ (((m+1:ℕ):ℝ) + m) * (Real.exp (-m) * Real.exp (0.1 * (2*m+1))) := by gcongr
      _ = (((m+1:ℕ):ℝ) + m) * (Real.exp 0.1 * Real.exp (-(0.8*m))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ (2*(m+1)) * (2 * Real.exp (-(0.8*m))) := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · push_cast; linarith
          · exact mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
      _ = _ := by ring
  have hgood (μ : Fin (m+1) → Fin m → Bool) (hμ : GoodMask (lm*m) μ) :
      mass (condLaw δ μ) (Counted b γ K h) ≤ 4 * (Pl * Real.exp (-(0.302*m))) := by
    refine (mass_counted_le hh hs hδ4 hμ (by omega)).trans ?_
    have h₁ : 2 / (h:ℝ) ≤ 2 * Real.exp (-(0.31*m)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hge
    have h₂ : Real.exp (0.001 * ((m+1:ℕ):ℝ) + 1.4 * (lm*m)) ≤ 2 * Real.exp (0.008*m) := by
      have h₃ : Real.exp 0.001 ≤ 2 := by
        have h := exp_div_le (k := 1) (n := 1) (r := 3) (by norm_num) (by norm_num) (by norm_num)
        have h' := Real.exp_bound_div_one_sub_of_interval (x := 0.001) (by norm_num) (by norm_num)
        refine h'.trans (by norm_num)
      calc _ ≤ Real.exp (0.001 + 0.008*m) := by
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_right hlm₂ hm₀
            push_cast; linarith
        _ = Real.exp 0.001 * Real.exp (0.008*m) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
    calc _ ≤ 2 * Real.exp (-(0.31*m)) * (Pl * (2 * Real.exp (0.008*m))) := by
          gcongr
      _ = 4 * (Pl * (Real.exp (-(0.31*m)) * Real.exp (0.008*m))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  calc ∑ μ, maskLaw ρ m (m+1) μ * mass (condLaw δ μ) (Counted b γ K h)
      ≤ ∑ μ, ((if ¬ GoodMask (lm*m) μ then maskLaw ρ m (m+1) μ else 0) +
          maskLaw ρ m (m+1) μ * (4 * (Pl * Real.exp (-(0.302*m))))) := by
        refine sum_le_sum fun μ _ => ?_
        have hμ₀ := hmask.nonneg μ
        by_cases hμ : GoodMask (lm*m) μ
        · rw [ite_eq_right (not_not.mpr hμ), zero_add]
          exact mul_le_mul_of_nonneg_left (hgood μ hμ) hμ₀
        · rw [ite_eq_left hμ]
          have h₁ := mass_le_one (law_cond hδ3 μ) (Counted b γ K h)
          have h₂ := mul_le_mul_of_nonneg_left h₁ hμ₀
          have h₃ : 0 ≤ maskLaw ρ m (m+1) μ * (4 * (Pl * Real.exp (-(0.302*m)))) := by positivity
          linarith
    _ = mass (maskLaw ρ m (m+1)) (fun μ => ¬ GoodMask (lm*m) μ) +
          4 * (Pl * Real.exp (-(0.302*m))) := by
        rw [sum_add_distrib, ← sum_mul, hmask.sum_one, one_mul]
        exact congrArg (· + _) (sum_ite_eq_mass _ (fun μ => ¬ GoodMask (lm*m) μ))
    _ ≤ _ := add_le_add hbad' le_rfl

set_option maxHeartbeats 1000000 in
/-- The proposition on orders supported on a fixed set of primes. -/
theorem small_primes {D : ℕ} (hD : 2 ≤ D) : ∃ r₀ > 0, ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ →
    ρ ≤ r₀ → |δ| ≤ r₀ →
      mass (weight fun _ : Fin (m+1) => origCol ρ δ m) (SmallElig D) ≤ Real.exp (-(0.3*m)) := by
  have hD₀ : (2:ℝ) ≤ D := by exact_mod_cast hD
  set A := 10 + Real.log (4 * D) with hA
  have hA₀ : 0 < A := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 * D by linarith); linarith
  obtain ⟨K, hK3, b, hb, hfew⟩ := few_failures hA₀
  have hK₀ : (3:ℝ) ≤ K := by exact_mod_cast hK3
  have hlogK : 0 < Real.log (20 * K) := Real.log_pos (by linarith)
  set γ := 0.05 / Real.log (20 * K) with hγdef
  have hγ₀ : 0 < γ := by positivity
  have hγ : γ * Real.log (20 * K) = 0.05 := div_mul_cancel₀ _ hlogK.ne'
  set lm := min (γ/2) 0.005 with hlm
  have hlm₀ : 0 < lm := lt_min (by positivity) (by norm_num)
  have hlm₁ : lm ≤ γ/2 := min_le_left _ _
  have hlm₂ : lm ≤ 0.005 := min_le_right _ _
  set r₀ := min (1/10^4) (0.1 * Real.exp (-(1/lm))) with hr₀
  have hr₁ : r₀ ≤ 1/10^4 := min_le_left _ _
  have hr₂ : r₀ ≤ 0.1 * Real.exp (-(1/lm)) := min_le_right _ _
  refine ⟨r₀, lt_min (by norm_num) (by positivity), ?_⟩
  have hη : 0 < γ/2/(K:ℝ)^2 := by positivity
  filter_upwards [hfew, eventually_exp_small hb (show (0:ℝ) < 1/2000 by norm_num) 2 (by norm_num),
    eventually_exp_small hη (show (0:ℝ) < 1/2000 by norm_num) (2*(K:ℝ)^2) (by positivity),
    eventually_poly_le D 0 (show (0:ℝ) < 0.01 by norm_num),
    eventually_poly_le (4 * K) 0 (show (0:ℝ) < 0.27 by norm_num),
    eventually_poly_le (16 * D * ((D:ℝ)+1)^(2*(D+1))) (2*(D+1)) (show (0:ℝ) < 1 by norm_num),
    eventually_poly_le (64 * ((D:ℝ)+1)^(2*(D+1))) (2*(D+1)+1) (show (0:ℝ) < 0.002 by norm_num)]
    with m hfew e₁ e₂ e₃ e₄ e₅ e₆ ρ δ hρ hρr hδr
  simp only [pow_zero, mul_one] at e₃ e₄
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hρ4 : ρ ≤ 1/10^4 := hρr.trans hr₁
  have hδ4 : |δ| ≤ 1/10^4 := hδr.trans hr₁
  have hρ3 : ρ ≤ 1/1000 := hρ4.trans (by norm_num)
  have hδ3 : |δ| ≤ 1/1000 := hδ4.trans (by norm_num)
  have hl : Law (orig ρ δ) := law_orig hρ (by linarith) (by linarith)
  have hcol : Law (origCol ρ δ m) := Law.weight fun _ => hl
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hcol
  have hletter : ∀ a, orig ρ δ a ≤ 0.51 := by
    intro a
    have h₁ := abs_le.mp hδ3
    fin_cases a <;> simp [orig] <;> nlinarith
  -- the sizes
  have hs : Sizes b γ (lm * m) K m := by
    refine ⟨by positivity, ?_, e₁, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hm₀
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) e₂
      rw [neg_le_neg_iff, ← mul_div_right_comm, ← mul_div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_right hlm₁ hm₀
      linarith
  have hω : 2 * (K:ℝ)^2 * Real.exp (-(γ*m/(K:ℝ)^2)) ≤ 1/10 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      (hs.low.trans (by norm_num))
    rw [neg_le_neg_iff]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := hs.s_nonneg
    linarith
  have hre : ρ * Real.exp (1/lm) ≤ 0.1 := by
    calc ρ * Real.exp (1/lm) ≤ 0.1 * Real.exp (-(1/lm)) * Real.exp (1/lm) :=
          mul_le_mul_of_nonneg_right (hρr.trans hr₂) (Real.exp_pos _).le
      _ = 0.1 := by rw [mul_assoc, ← Real.exp_add]; simp
  -- the list of orders
  set T := m + D
  have hT : (D:ℝ) * Real.exp (0.31*m) < 2^T := by
    have h₁ : (D:ℝ) < 2^D := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ : Real.exp (0.31*m) ≤ 2^m := by
      calc Real.exp (0.31*m) ≤ Real.exp (m * Real.log 2) := by
            apply Real.exp_le_exp.mpr
            have := log_two_gt
            nlinarith
        _ = 2^m := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    calc (D:ℝ) * Real.exp (0.31*m) < 2^D * Real.exp (0.31*m) :=
          mul_lt_mul_of_pos_right h₁ (Real.exp_pos _)
      _ ≤ 2^D * 2^m := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by rw [← pow_add, add_comm]
  let S := (range (2^T)).filter fun h => SmallOrder D m h
  have hmemS (h : ℕ) (hh : SmallOrder D m h) : h ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hh⟩
    exact_mod_cast hh.le.trans_lt hT
  have hcardS : S.card ≤ T^(D+1) := card_smooth_le D T S fun h hh => by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hh
    exact ⟨h₂.ne_zero, mem_range.mp h₁, h₂.primes⟩
  have hcardDiv (h : ℕ) (hh : h ∈ S) : h.divisors.card ≤ T^(D+1) := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hh
    refine card_smooth_le D T _ fun d hd => ?_
    have hdh := Nat.dvd_of_mem_divisors hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h₂.ne_zero) hdh
    exact ⟨fun h0 => h₂.ne_zero (by rw [h0] at hdh; exact Nat.eq_zero_of_zero_dvd hdh),
      hle.trans_lt (mem_range.mp h₁), fun p hp hpd => h₂.primes p hp (hpd.trans hdh)⟩
  set Pl : ℝ := (T:ℝ)^(D+1) with hPl
  have hPl₀ : 0 ≤ Pl := by positivity
  have hS' : (S.card:ℝ) ≤ Pl := by rw [hPl]; exact_mod_cast hcardS
  have hDiv' (h : ℕ) (hh : h ∈ S) : (h.divisors.card:ℝ) ≤ Pl := by
    rw [hPl]; exact_mod_cast hcardDiv h hh
  have hPl2 : Pl * Pl ≤ ((D:ℝ)+1)^(2*(D+1)) * ((m:ℝ)+1)^(2*(D+1)) := by
    rw [hPl, ← pow_add, ← two_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    simp only [T]
    push_cast
    have : (0:ℝ) ≤ D := by linarith
    nlinarith
  -- the covering
  have hcover (x : Fin (m+1) → Fin m → Fin 5) (hx : SmallElig D x) : Thin γ K x ∨
      (∃ h ∈ S, Failing ρ δ b K D h x) ∨ ∃ h ∈ S, Counted b γ K h x := by
    obtain ⟨h, hh, hv⟩ := hx
    by_cases h₁ : Thin γ K x
    · exact Or.inl h₁
    by_cases h₂ : Failing ρ δ b K D h x
    · exact Or.inr (Or.inl ⟨h, hmemS h hh, h₂⟩)
    exact Or.inr (Or.inr ⟨h, hmemS h hh, hv, good_of_not_excluded hρ hρ3 hδ3 hh.ne_zero (by omega)
      hh.primes (e₁.trans (by norm_num)) hω h₁ h₂⟩)
  have B₁ := mass_thin_le (m := m) hK3 hl hletter hγ
  have B₂ : mass (weight fun _ : Fin (m+1) => origCol ρ δ m)
      (fun x => ∃ h ∈ S, Failing ρ δ b K D h x) ≤ Pl * (Pl * (4 * D * Real.exp (-(10*m)))) := by
    refine (mass_exists_mem_le_card hlaw.nonneg S _
      (c := Pl * (4 * D * Real.exp (-(10*m)))) fun h hh => ?_).trans
        (mul_le_mul_of_nonneg_right hS' (by positivity))
    have hh' := (mem_filter.mp hh).2
    refine (mass_failing_le hl (by omega) hA hh'.ne_zero fun d hd => ?_).trans
      (mul_le_mul_of_nonneg_right (hDiv' h hh) (by positivity))
    intro _
    apply hfew d
    have h₁ : (d:ℝ) ≤ h := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hh'.ne_zero) (Nat.dvd_of_mem_divisors hd)
    calc (d:ℝ) ≤ D * Real.exp (0.31*m) := h₁.trans hh'.le
      _ ≤ Real.exp (0.01*m) * Real.exp (0.31*m) := mul_le_mul_of_nonneg_right e₃ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have B₃ : mass (weight fun _ : Fin (m+1) => origCol ρ δ m)
      (fun x => ∃ h ∈ S, Counted b γ K h x) ≤
      Pl * (4 * (m+1) * Real.exp (-(0.8*m)) + 4 * (Pl * Real.exp (-(0.302*m)))) := by
    refine (mass_exists_mem_le_card hlaw.nonneg S _
      (c := 4 * (m+1) * Real.exp (-(0.8*m)) + 4 * (Pl * Real.exp (-(0.302*m)))) fun h hh => ?_).trans
        (mul_le_mul_of_nonneg_right hS' (by positivity))
    have hh' := (mem_filter.mp hh).2
    exact counted_total hρ hρ3 hre hδ4 hlm₀ hlm₂ hs hh'.ne_zero hh'.ge (hDiv' h hh) hPl₀
  refine (mass_mono hlaw.nonneg hcover).trans ((mass_or_le hlaw.nonneg _ _).trans
    ((add_le_add B₁ ((mass_or_le hlaw.nonneg _ _).trans (add_le_add B₂ B₃))).trans ?_))
  -- collecting
  set E := Real.exp (-(0.3*m)) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have c₁ : K * Real.exp (-(0.57*m)) ≤ E/4 := by
    have h₁ : E = Real.exp (0.27*m) * Real.exp (-(0.57*m)) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    rw [h₁]
    have := mul_le_mul_of_nonneg_right e₄ (Real.exp_pos (-(0.57*m))).le
    linarith
  have c₂ : Pl * (Pl * (4 * D * Real.exp (-(10*m)))) ≤ E/4 := by
    have h₁ : Real.exp (1*(m:ℝ)) * Real.exp (-(10*m)) ≤ E := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h₂ := mul_le_mul_of_nonneg_right e₅ (Real.exp_pos (-(10*m))).le
    have h₃ : Pl * Pl * (16 * D * Real.exp (-(10*m))) ≤
        ((D:ℝ)+1)^(2*(D+1)) * ((m:ℝ)+1)^(2*(D+1)) * (16 * D * Real.exp (-(10*m))) :=
      mul_le_mul_of_nonneg_right hPl2 (by positivity)
    linarith
  have hpoly : Pl * (4*(m+1)) + 4 * (Pl * Pl) ≤ Real.exp (0.002*m) / 4 := by
    have h1T : 1 ≤ Pl := by
      rw [hPl]
      apply one_le_pow₀
      have : 1 ≤ T := by simp only [T]; omega
      exact_mod_cast this
    have h₁ : Pl ≤ Pl * Pl := le_mul_of_one_le_left hPl₀ h1T
    have h₂ : Pl * (4*((m:ℝ)+1)) ≤ Pl * Pl * (4*(m+1)) := mul_le_mul_of_nonneg_right h₁ (by linarith)
    have h₃ : 4 * (Pl * Pl) ≤ Pl * Pl * (4*((m:ℝ)+1)) := by
      have : 0 ≤ Pl * Pl * m := by positivity
      linarith
    have h₄ : Pl * Pl * (8*((m:ℝ)+1)) ≤
        ((D:ℝ)+1)^(2*(D+1)) * ((m:ℝ)+1)^(2*(D+1)) * (8*(m+1)) :=
      mul_le_mul_of_nonneg_right hPl2 (by linarith)
    have h₅ : 64 * ((D:ℝ)+1)^(2*(D+1)) * ((m:ℝ)+1)^(2*(D+1)+1) =
        8 * (((D:ℝ)+1)^(2*(D+1)) * ((m:ℝ)+1)^(2*(D+1)) * (8*(m+1))) := by
      rw [pow_succ]; ring
    have h₆ : 0 ≤ ((D:ℝ)+1)^(2*(D+1)) * ((m:ℝ)+1)^(2*(D+1)) * (8*(m+1)) := by positivity
    linarith
  have c₃ : Pl * (4 * (m+1) * Real.exp (-(0.8*m)) + 4 * (Pl * Real.exp (-(0.302*m)))) ≤ E/4 := by
    have h₁ : Real.exp (-(0.8*m)) ≤ Real.exp (-(0.302*m)) := Real.exp_le_exp.mpr (by linarith)
    have h₂ : E = Real.exp (0.002*m) * Real.exp (-(0.302*m)) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    calc _ ≤ Pl * (4 * (m+1) * Real.exp (-(0.302*m)) + 4 * (Pl * Real.exp (-(0.302*m)))) := by gcongr
      _ = (Pl * (4*(m+1)) + 4 * (Pl * Pl)) * Real.exp (-(0.302*m)) := by ring
      _ ≤ Real.exp (0.002*m) / 4 * Real.exp (-(0.302*m)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = E/4 := by rw [h₂]; ring
  linarith

end FiniteMath.SecondTerm
end
