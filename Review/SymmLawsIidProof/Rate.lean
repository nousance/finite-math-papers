module

public import Review.SymmLawsIidProof.Upper
public import Review.SymmLawsIidProof.Obstruct

@[expose] public section

/-! # The probability rate at positive rank fractions, and necessity -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open FiniteMath.SymmCount (omega FreimanRuzsa scaleT scaleT_le one_le_scaleT inv_le_omega)
open scoped Classical

variable {k : ℕ}

theorem scale_cube {t : ℝ} (ht : 1 ≤ t) : scaleT t ≤ 14*t^((1:ℝ)/3) := by
  have l2 : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 := Real.log_le_rpow_div (x := t+2) (ε := 1/3) (by linarith) (by norm_num)
  have h2 : (t+2)^((1:ℝ)/3) ≤ (27/8*t+2)^((1:ℝ)/3) := by gcongr; linarith
  have h3 : (t+2)^((1:ℝ)/3) ≤ 3*t^((1:ℝ)/3) := by
    calc (t+2)^((1:ℝ)/3) ≤ (27*t)^((1:ℝ)/3) := by gcongr; linarith
      _ = (27:ℝ)^((1:ℝ)/3) * t^((1:ℝ)/3) := Real.mul_rpow (by norm_num) (by linarith)
      _ = 3*t^((1:ℝ)/3) := by
        rw [show (27:ℝ) = 3^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have p0 : 0 ≤ t^((1:ℝ)/3) := by positivity
  unfold scaleT Real.logb
  rw [div_le_iff₀ (by linarith)]
  calc Real.log (t+2) ≤ (t+2)^((1:ℝ)/3)/(1/3) := h1
    _ ≤ 9*t^((1:ℝ)/3) := by linarith
    _ ≤ 14*t^((1:ℝ)/3)*(2/3) := by linarith
    _ ≤ _ := by gcongr

/-- Errors of order `n^(5/3)` are absorbed. -/
theorem cube_absorb {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) : (n:ℝ)^((5:ℝ)/3) ≤ 14*((n:ℝ)^2*omega t) := by
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have tn : (t:ℝ) ≤ n := by exact_mod_cast htn
  have n0 : (0:ℝ) < n := by linarith
  have h1 := inv_le_omega (by linarith : (0:ℝ) ≤ t)
  have h3 := one_le_scaleT (by linarith : (0:ℝ) ≤ t)
  have h4 : 1 ≤ omega t * scaleT t := by rwa [div_le_iff₀ (by linarith)] at h1
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  have h5 : scaleT t ≤ 14*(n:ℝ)^((1:ℝ)/3) := (scale_cube t1).trans (by gcongr)
  have h6 : 1 ≤ omega t * (14*(n:ℝ)^((1:ℝ)/3)) := h4.trans (by gcongr)
  have h7 : (n:ℝ)^((5:ℝ)/3) * (n:ℝ)^((1:ℝ)/3) = (n:ℝ)^2 := by
    rw [← Real.rpow_add n0]; norm_num
  calc (n:ℝ)^((5:ℝ)/3) = (n:ℝ)^((5:ℝ)/3) * 1 := (mul_one _).symm
    _ ≤ (n:ℝ)^((5:ℝ)/3) * (omega t * (14*(n:ℝ)^((1:ℝ)/3))) := by gcongr
    _ = 14*((n:ℝ)^((5:ℝ)/3) * (n:ℝ)^((1:ℝ)/3)*omega t) := by ring
    _ = _ := by rw [h7]

theorem pow_absorb {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) : (n:ℝ) ≤ (n:ℝ)*Real.sqrt n ∧ (n:ℝ)*Real.sqrt n ≤ (n:ℝ)^((5:ℝ)/3) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast ht.trans htn
  have s1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact n1
  refine ⟨by nlinarith, ?_⟩
  calc (n:ℝ)*Real.sqrt n = (n:ℝ)^((3:ℝ)/2) := by
        rw [Real.sqrt_eq_rpow, show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)

theorem group_size (n t : ℕ) (T : Kind) (ex : Bool) (h : T = .alternating → ex = true → Even t) :
    ∃ h : ℕ, Nat.sqrt n + 2 ≤ h ∧ h ≤ Nat.sqrt n + 3 ∧ (ex = true → Even (t - h) ∨ t < h) ∧ (T = .alternating → Even h) := by
  set s := Nat.sqrt n + 2
  have two : ∀ e : ℕ, ∃ h, s ≤ h ∧ h ≤ s+1 ∧ (h + e) % 2 = 0 := fun e => by
    by_cases h : (s+e) % 2 = 0
    · exact ⟨s, le_rfl, by omega, h⟩
    · exact ⟨s+1, by omega, le_rfl, by omega⟩
  by_cases hT : T = .alternating
  · obtain ⟨h', a, b, c⟩ := two 0
    refine ⟨h', a, b, fun hx => ?_, fun _ => Nat.even_iff.2 (by omega)⟩
    have := Nat.even_iff.1 (h hT hx)
    by_cases hh : t < h'
    · exact Or.inr hh
    · exact Or.inl (Nat.even_iff.2 (by omega))
  · obtain ⟨h', a, b, c⟩ := two t
    refine ⟨h', a, b, fun _ => ?_, fun hh => absurd hh hT⟩
    by_cases hh : t < h'
    · exact Or.inr hh
    · exact Or.inl (Nat.even_iff.2 (by omega))

/-- The lower bound for the probability, in the three models. -/
theorem independent_lower (l : Fin k → ℂ) (hl : Function.Injective l) (hk : 2 ≤ k) {p : Fin k → ℝ} (hp : ∀ a, 0 < p a)
    (h1 : ∑ a, p a = 1) (c : Fin k) (hc : ∀ a, p a ≤ p c) (T : Kind)
    (hT : T = .free ∨ (∃ z, l z = 0) ∨ (T = .hollow ∧ ∃ z : Fin k → ℤ, ∑ s, z s = 1 ∧ ∑ s, (z s : ℂ) * l s = 0))
    {η : ℝ} (η0 : 0 < η) : ∃ (n₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (n t : ℕ) (ex : Bool), n₀ ≤ n → η*n ≤ t → t ≤ n →
      (T = .alternating → ex = true → Even t) → 2 ≤ t ∧ 0 < rankPr p l T n t ex ∧
      -lg (rankPr p l T n t ex) ≤ ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + K*((n:ℝ)^2*omega t) := by
  have big : ∀ B : ℝ, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → B ≤ η*Real.sqrt n ∧ B ≤ η*n := by
    intro B
    obtain ⟨N, hN⟩ := exists_nat_ge ((|B|/η)^2 + 1)
    refine ⟨N, by have : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
                  exact_mod_cast this, fun n hn => ?_⟩
    have h : (|B|/η)^2 ≤ n := by have : (N:ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
    have n1 : (1:ℝ) ≤ n := by have : (N:ℝ) ≤ n := by exact_mod_cast hn
                              nlinarith [sq_nonneg (|B|/η)]
    have h2 : |B|/η ≤ Real.sqrt n := Real.le_sqrt_of_sq_le h
    have h3 : |B| ≤ η*Real.sqrt n := by rw [div_le_iff₀ η0] at h2; linarith
    have h4 : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    exact ⟨(le_abs_self B).trans h3, (le_abs_self B).trans (h3.trans (by gcongr))⟩
  have two : ∀ n t : ℕ, η*n ≤ t → 2 ≤ η*n → 2 ≤ t := fun n t h h' => by exact_mod_cast h'.trans h
  by_cases h0 : T = .free ∨ l c = 0 ∨ ∃ z, l z = 0 ∧ p z = p c
  · obtain ⟨c', hc', hT'⟩ : ∃ c', p c' = p c ∧ (T = .free ∨ l c' = 0) := by
      rcases h0 with h | h | ⟨z, h, h'⟩
      · exact ⟨c, rfl, Or.inl h⟩
      · exact ⟨c, rfl, Or.inr h⟩
      · exact ⟨z, h', Or.inr h⟩
    obtain ⟨K, hK⟩ := group_free hp h1 l hl (by simpa using hk) T c' hT'
    obtain ⟨n₀, -, hn⟩ := big 2
    refine ⟨n₀, 14*max K 0, by positivity, fun n t ex h2 ht htn hx => ?_⟩
    have t2 := two n t ht (hn n h2).2
    obtain ⟨g1, g2⟩ := hK n t ex t2 htn hx
    rw [hc'] at g2
    refine ⟨t2, g1, g2.trans ?_⟩
    obtain ⟨b1, b2⟩ := pow_absorb (n := n) (t := t) (by omega) htn
    have b3 := cube_absorb (n := n) (t := t) (by omega) htn
    have : K*n ≤ max K 0*(14*((n:ℝ)^2*omega t)) := by
      calc K*n ≤ max K 0*n := by gcongr; exact le_max_left _ _
        _ ≤ _ := by have := le_max_right K 0; gcongr; linarith
    linarith
  · push Not at h0
    obtain ⟨hf, hc0, hz0⟩ := h0
    by_cases hz : ∃ z, l z = 0
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨K, hK⟩ := group_parts hp h1 l hl hf c z hz (lt_of_le_of_ne (hc z) (hz0 z hz))
      obtain ⟨n₀, n1, hn⟩ := big 4
      refine ⟨n₀, 70*max K 0, by positivity, fun n t ex h2 ht htn hx => ?_⟩
      obtain ⟨g3, g4⟩ := hn n h2
      have t2 := two n t ht (by linarith)
      obtain ⟨h, e1, e2, e3, e4⟩ := group_size n t T ex hx
      have nr : (1:ℝ) ≤ n := by exact_mod_cast n1.trans h2
      have s1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact nr
      have ss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
      have r1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
      have r2 : Real.sqrt n ≤ Nat.sqrt n + 1 := Real.real_sqrt_le_nat_sqrt_succ
      have h4 : (h:ℝ) ≤ 4*Real.sqrt n := by
        have : (h:ℝ) ≤ Nat.sqrt n + 3 := by exact_mod_cast e2
        linarith
      have h5 : Real.sqrt n ≤ h := by
        have : (Nat.sqrt n : ℝ) + 2 ≤ h := by exact_mod_cast e1
        linarith
      have hht : h ≤ t := by
        have : (h:ℝ) ≤ t := by nlinarith
        exact_mod_cast this
      obtain ⟨g1, g2⟩ := hK n t h ex (by omega) hht htn (fun hh => (e3 hh).resolve_right (by omega)) e4
      refine ⟨t2, g1, g2.trans ?_⟩
      obtain ⟨b1, b2⟩ := pow_absorb (n := n) (t := t) (by omega) htn
      have b3 := cube_absorb (n := n) (t := t) (by omega) htn
      have b4 : (n:ℝ)*h + (n:ℝ)^2/h ≤ 5*((n:ℝ)*Real.sqrt n) := by
        have a1 : (n:ℝ)*h ≤ n*(4*Real.sqrt n) := by gcongr
        have a2 : (n:ℝ)^2/h ≤ n*Real.sqrt n := by
          rw [div_le_iff₀ (by linarith)]
          calc (n:ℝ)^2 = n*Real.sqrt n*Real.sqrt n := by rw [mul_assoc, ss]; ring
            _ ≤ _ := by gcongr
        linarith
      have : K*((n:ℝ)*h + (n:ℝ)^2/h) ≤ max K 0*(5*(14*((n:ℝ)^2*omega t))) := by
        have b5 : (n:ℝ)*h + (n:ℝ)^2/h ≤ 5*(14*((n:ℝ)^2*omega t)) := by linarith
        calc _ ≤ max K 0*((n:ℝ)*h + (n:ℝ)^2/h) := by gcongr; exact le_max_left _ _
          _ ≤ _ := by have := le_max_right K 0; gcongr
      linarith
    · obtain ⟨rfl, z, z1, z0⟩ := (hT.resolve_left hf).resolve_left hz
      push Not at hz
      obtain ⟨CL, CL0, h⟩ := group_hollow l hl (by simpa using hk) hz z z1 z0 (e := 1/2) (by norm_num) le_rfl
      obtain ⟨K, hK⟩ := h p hp h1 c
      obtain ⟨n₀, n1, hn⟩ := big (max CL 2)
      refine ⟨n₀, max K 0*(1+1/η^2)*14, by positivity, fun n t ex h2 ht htn hx => ?_⟩
      obtain ⟨g3, g4⟩ := hn n h2
      have t2 := two n t ht ((le_max_right _ _).trans g4)
      have nr : (1:ℝ) ≤ n := by exact_mod_cast n1.trans h2
      have ss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
      have cl : CL*(n:ℝ)^((1:ℝ)-1/2) ≤ t := by
        rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
        calc CL*Real.sqrt n ≤ (η*Real.sqrt n)*Real.sqrt n := by gcongr; exact (le_max_left _ _).trans g3
          _ = η*n := by rw [mul_assoc, ss]
          _ ≤ t := ht
      obtain ⟨g1, g2⟩ := hK n t ex (n1.trans h2) cl htn
      refine ⟨t2, g1, g2.trans ?_⟩
      obtain ⟨b1, b2⟩ := pow_absorb (n := n) (t := t) (by omega) htn
      have b3 := cube_absorb (n := n) (t := t) (by omega) htn
      have t0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have b4 : (n:ℝ)*((n:ℝ)/t)^((1:ℝ)/(1/2)) ≤ 1/η^2*n := by
        rw [show (1:ℝ)/(1/2) = (2:ℕ) by norm_num, Real.rpow_natCast]
        have : (n:ℝ)/t ≤ 1/η := by rw [div_le_div_iff₀ t0 η0]; linarith
        calc (n:ℝ)*((n:ℝ)/t)^2 ≤ n*(1/η)^2 := by gcongr
          _ = _ := by ring
      have b5 : (n:ℝ)^(((2:ℝ)+1/2)/(1+1/2)) = (n:ℝ)^((5:ℝ)/3) := by norm_num
      rw [b5]
      set Y := (n:ℝ)^((5:ℝ)/3)
      have b6 : Y + n*((n:ℝ)/t)^((1:ℝ)/(1/2)) ≤ (1+1/η^2)*Y := by
        have : 1/η^2*n ≤ 1/η^2*Y := by gcongr; linarith
        linarith
      have : K*(Y + n*((n:ℝ)/t)^((1:ℝ)/(1/2))) ≤ max K 0*((1+1/η^2)*(14*((n:ℝ)^2*omega t))) := by
        calc _ ≤ max K 0*(Y + n*((n:ℝ)/t)^((1:ℝ)/(1/2))) := by gcongr; exact le_max_left _ _
          _ ≤ max K 0*((1+1/η^2)*Y) := by have := le_max_right K 0; gcongr
          _ ≤ _ := by have := le_max_right K 0; gcongr
      linarith

/-- Without a primitive relation there are no hollow matrices of small rank fraction. -/
theorem nothing (l : Fin k → ℂ) (h : ¬ ∃ z : Fin k → ℤ, ∑ s, z s = 1 ∧ ∑ s, (z s : ℂ) * l s = 0) (p : Fin k → ℝ) {n t : ℕ}
    (hn : k*t+1 < n) (ex : Bool) : rankPr p l .hollow n t ex = 0 := by
  unfold rankPr pr
  refine sum_eq_zero fun ω _ => ite_eq_right fun h' => h ?_
  refine obstruct l (matrixOf l .hollow ω) (fun i => by simp [matrixOf]) (fun i j hij => ?_) ?_ hn
  · rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_, matrixOf_upper l _ ω h⟩
    · exact ⟨_, by rw [hollow_symm]; exact matrixOf_upper l _ ω h⟩
  · cases ex
    · simpa using h'
    · simp only [ite_true] at h'; exact h'.le

end FiniteMath.SymmLaws
