module

public import Review.DiagonalFixedProof.OnePair
public import Review.DiagonalFixedProof.Rare

@[expose] public section

/-! # From matchings to the event F -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFixed
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog
open MarginMatch (av av_mono av_mul av_add av_sum pr_av kinds fill lists words Mat link)
open MarginPairs (ind ind_nonneg ind_pos ind_neg DenseEnumeration)
open scoped Classical

theorem pow_exp (j : ℕ) {κ : ℝ} (hκ : 0 < κ) (K : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (n : ℝ) ^ j ≤ Real.exp (κ * n) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K * (j + 1).factorial / κ ^ (j + 1))
  refine ⟨N, fun n hn => ?_⟩
  have h1 : K * (j + 1).factorial / κ ^ (j + 1) ≤ n := hN.trans (by exact_mod_cast hn)
  have h := Real.pow_div_factorial_le_exp (κ * n) (by positivity) (j + 1)
  refine le_trans ?_ h
  have f0 : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ f0, mul_pow]
  calc _ = (K * (j + 1).factorial) * (n : ℝ) ^ j := by ring
    _ ≤ (n * κ ^ (j + 1)) * (n : ℝ) ^ j := by gcongr
    _ = _ := by ring

section exact
variable {m n a c : ℕ}

theorem av_abs (f : (Fin m → Fin n → Bool) → ℝ) : |av m n a c f| ≤ av m n a c fun X => |f X| := by
  rw [av_def, av_def, abs_div, Nat.abs_cast]
  gcongr
  exact abs_sum_le_sum_abs _ _

theorem av_sub (f g : (Fin m → Fin n → Bool) → ℝ) : av m n a c (fun X => f X - g X) = av m n a c f - av m n a c g := by
  have : (fun X => f X - g X) = fun X => f X + (-1) * g X := by funext X; ring
  rw [this, av_add, av_mul]; ring

theorem pr_ind (F : (Fin m → Fin n → Bool) → Prop) : pr m n a c F = av m n a c fun X => ind (F X) := pr_av F

theorem assemble (g N : (Fin m → Fin n → Bool) → ℝ) {F B1 B2 : (Fin m → Fin n → Bool) → Prop} {M q t : ℝ}
    (h : ∀ X, Regular a c X → |ind (F X) - N X| ≤ M * ind (B1 X) + ind (B2 X))
    (h1 : |av m n a c (fun X => g X * N X) - q * av m n a c N| ≤ t * av m n a c N) :
    |av m n a c N - pr m n a c F| ≤ M * pr m n a c B1 + pr m n a c B2 ∧
    |av m n a c (fun X => g X * ind (F X)) - q * pr m n a c F| ≤ t * av m n a c N +
      (M * av m n a c (fun X => |g X| * ind (B1 X)) + av m n a c (fun X => |g X| * ind (B2 X))) + |q| * (M * pr m n a c B1 + pr m n a c B2) := by
  have e1 : |av m n a c N - pr m n a c F| ≤ M * pr m n a c B1 + pr m n a c B2 := by
    rw [abs_sub_comm, pr_ind F, ← av_sub]
    refine (av_abs _).trans ((av_mono h).trans (le_of_eq ?_))
    rw [av_add, av_mul, ← pr_ind, ← pr_ind]
  refine ⟨e1, ?_⟩
  have e2 : |av m n a c (fun X => g X * ind (F X)) - av m n a c (fun X => g X * N X)| ≤
      M * av m n a c (fun X => |g X| * ind (B1 X)) + av m n a c (fun X => |g X| * ind (B2 X)) := by
    rw [← av_sub]
    refine (av_abs _).trans ((av_mono (g := fun X => M * (|g X| * ind (B1 X)) + |g X| * ind (B2 X)) fun X hX => ?_).trans (le_of_eq ?_))
    · rw [← mul_sub, abs_mul]
      calc _ ≤ |g X| * (M * ind (B1 X) + ind (B2 X)) := by gcongr; exact h X hX
        _ = _ := by ring
    · rw [av_add, av_mul]
  have e3 : |q * av m n a c N - q * pr m n a c F| ≤ |q| * (M * pr m n a c B1 + pr m n a c B2) := by
    rw [← mul_sub, abs_mul]; gcongr
  have e4 : av m n a c (fun X => g X * ind (F X)) - q * pr m n a c F =
      (av m n a c (fun X => g X * N X) - q * av m n a c N) + (av m n a c (fun X => g X * ind (F X)) - av m n a c (fun X => g X * N X)) +
        (q * av m n a c N - q * pr m n a c F) := by ring
  rw [e4]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h1 e2) e3)

end exact

/-- The leading coefficient. -/
def kap (k : ℕ) (p : ℝ) : ℝ := k * ((1 - p) / p) ^ 2 / 2

set_option maxHeartbeats 1000000 in
/-- The deviation on F, when F is the disjoint union of matchings up to rare events. -/
theorem close_up (hw : HansonWrightStatement) {k : ℕ} (hk : 1 ≤ k) {L η ε θ D C₂ c₃ : ℝ} (hL : 0 < L) (hη : 0 < η) (hε : 0 < ε) (hθ : 0 < θ)
    (hD : 0 < D) (hC : 0 < C₂) (hc : 0 < c₃) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
      ∀ (N : (Fin m → Fin n → Bool) → ℝ) (F B1 B2 : (Fin m → Fin n → Bool) → Prop),
        (∀ X, Regular a c X → |ind (F X) - N X| ≤ 3 * (m : ℝ) ^ (2 * k) * ind (B1 X) + ind (B2 X)) →
        |av m n a c (fun X => dev c X a * N X) - kap k p / n ^ 2 * av m n a c N| ≤ ε / 4 / n ^ 2 * av m n a c N →
        pr m n a c B1 ≤ D * Real.exp (-(θ * n)) * ((m : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k) →
        pr m n a c B2 ≤ C₂ * ((m : ℝ) ^ (2 * k - 1) / (n.choose a : ℝ) ^ k) →
        c₃ * ((m : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k) ≤ pr m n a c F →
        0 < pr m n a c F ∧ |av m n a c (fun X => dev c X a * ind (F X)) - kap k p / n ^ 2 * pr m n a c F| ≤ ε / n ^ 2 * pr m n a c F := by
  obtain ⟨C, N₁, C0, hA⟩ := abs_small (η := η) (K := k + 1) hη hw (by positivity)
  set C₄ := 1 + C₂ / L with hC₄
  have C₄0 : 0 < C₄ := by positivity
  obtain ⟨N₂, h2⟩ := pow_exp (2 * k + 1) hθ (3 * D)
  obtain ⟨N₃, h3⟩ := pow_exp (2 * k + 1) one_pos 4
  obtain ⟨N₄, h4⟩ := exists_nat_ge (C₄ / c₃)
  obtain ⟨N₅, h5⟩ := exists_nat_ge ((C * (C₄ + 1) / (c₃ * ε / 4)) ^ 2)
  obtain ⟨N₆, h6⟩ := exists_nat_ge (k / η ^ 2 * C₄ / (c₃ * ε / 4))
  refine ⟨N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + 1, ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc' N F B1 B2 hF hN hB1 hB2 hlow
  have hn1 : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast m0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith
    exact_mod_cast this
  have b0 : (0 : ℝ) < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos an
  have dp : density n a = p := density_eq hn1 ha
  set b : ℝ := (n.choose a : ℝ) with hb
  set U := (m : ℝ) ^ (2 * k) / b ^ k with hU
  have mk1 : (1 : ℝ) ≤ (m : ℝ) ^ (2 * k) := one_le_pow₀ m1
  have mk2 : (m : ℝ) ^ (2 * k) ≤ (n : ℝ) ^ (2 * k) := by gcongr
  have U0 : 0 < U := by positivity
  set f := pr m n a c F with hf
  have f0 : 0 < f := lt_of_lt_of_le (by positivity) hlow
  have x1 : pr m n a c B2 ≤ C₂ / L * U / n := by
    refine hB2.trans ?_
    have : (m : ℝ) ^ (2 * k - 1) / b ^ k = U / m := by
      rw [hU, show 2 * k = 2 * k - 1 + 1 by omega, pow_succ]
      rw [show 2 * k - 1 + 1 - 1 = 2 * k - 1 by omega]; field_simp
    rw [this]
    calc C₂ * (U / m) ≤ C₂ * (U / (L * n)) := by gcongr
      _ = _ := by field_simp
  have x2 : 3 * (m : ℝ) ^ (2 * k) * pr m n a c B1 ≤ U / n := by
    calc _ ≤ 3 * (m : ℝ) ^ (2 * k) * (D * Real.exp (-(θ * n)) * U) := by gcongr
      _ ≤ 3 * (n : ℝ) ^ (2 * k) * (D * Real.exp (-(θ * n)) * U) := by gcongr
      _ = (3 * D * (n : ℝ) ^ (2 * k + 1)) * Real.exp (-(θ * n)) * (U / n) := by rw [pow_succ]; field_simp
      _ ≤ Real.exp (θ * n) * Real.exp (-(θ * n)) * (U / n) := by gcongr; exact h2 n (by omega)
      _ = _ := by rw [← Real.exp_add]; simp
  have x3 : (3 * (m : ℝ) ^ (2 * k) + 1) * Real.exp (-((k + 1 : ℝ) * n)) ≤ U / n := by
    have y1 : Real.exp (-((k + 1 : ℝ) * n)) ≤ Real.exp (-(1 * n)) * U := by
      have bb : b ^ k ≤ Real.exp (k * n) := by
        have z1 : b ≤ Real.exp n := by
          have h1 : b ≤ 2 ^ n := by rw [hb]; exact_mod_cast Nat.choose_le_two_pow n a
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
          calc _ ≤ (2 : ℝ) ^ n := h1
            _ ≤ Real.exp 1 ^ n := by gcongr
            _ = _ := by rw [← Real.exp_nat_mul]; simp
        calc b ^ k ≤ Real.exp n ^ k := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]
      have : Real.exp (-((k + 1 : ℝ) * n)) = Real.exp (-(1 * n)) * (1 / Real.exp (k * n)) := by
        rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      have u1 : 1 / Real.exp (k * n) ≤ U := by
        rw [hU]; exact div_le_div₀ (by positivity) mk1 (by positivity) bb
      rw [this]; gcongr
    calc _ ≤ (3 * (n : ℝ) ^ (2 * k) + (n : ℝ) ^ (2 * k)) * (Real.exp (-(1 * n)) * U) := by
          gcongr; exact one_le_pow₀ n1
      _ = (4 * (n : ℝ) ^ (2 * k + 1)) * Real.exp (-(1 * n)) * (U / n) := by rw [pow_succ]; field_simp; ring
      _ ≤ Real.exp (1 * n) * Real.exp (-(1 * n)) * (U / n) := by gcongr; exact h3 n (by omega)
      _ = _ := by rw [← Real.exp_add]; simp
  obtain ⟨S, hS⟩ : ∃ S, S = 3 * (m : ℝ) ^ (2 * k) * pr m n a c B1 + pr m n a c B2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    have := MarginPairs.pr_nonneg (m := m) (n := n) (a := a) (c := c) B1
    have := MarginPairs.pr_nonneg (m := m) (n := n) (a := a) (c := c) B2
    have a1 : 0 ≤ pr m n a c B1 := by assumption
    have a2 : 0 ≤ pr m n a c B2 := by assumption
    rw [hS]; positivity
  have S1 : S ≤ C₄ * U / n := by
    rw [hS, hC₄]
    calc _ ≤ U / n + C₂ / L * U / n := add_le_add x2 x1
      _ = _ := by ring
  have S2 : S ≤ f := by
    refine S1.trans (le_trans ?_ hlow)
    have : C₄ / c₃ ≤ n := h4.trans (by exact_mod_cast (by omega : N₄ ≤ n))
    rw [div_le_iff₀ hc] at this
    rw [div_le_iff₀ n0]; nlinarith
  obtain ⟨r1, r2⟩ := assemble (fun X => dev c X a) N hF hN
  rw [← hS] at r1 r2
  have Nf : av m n a c N ≤ 2 * f := by
    have := (abs_le.1 r1).2; linarith
  have g1 := hA m n a c (by omega) hm1 hmn (by rw [dp]; exact p1) (by rw [dp]; exact p2) B1
  have g2 := hA m n a c (by omega) hm1 hmn (by rw [dp]; exact p1) (by rw [dp]; exact p2) B2
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr n0
  set w := C / (n * Real.sqrt n) with hwd
  have w0 : 0 < w := by positivity
  have key1 : C * (C₄ + 1) / Real.sqrt n ≤ c₃ * ε / 4 := by
    have : (C * (C₄ + 1) / (c₃ * ε / 4)) ^ 2 ≤ n := h5.trans (by exact_mod_cast (by omega : N₅ ≤ n))
    have := Real.le_sqrt_of_sq_le this
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ s0]; linarith
  have t1 : 3 * (m : ℝ) ^ (2 * k) * av m n a c (fun X => |dev c X a| * ind (B1 X)) + av m n a c (fun X => |dev c X a| * ind (B2 X)) ≤
      ε / 4 / n ^ 2 * f := by
    calc _ ≤ 3 * (m : ℝ) ^ (2 * k) * (w * (pr m n a c B1 + Real.exp (-((k + 1 : ℝ) * n)))) + w * (pr m n a c B2 + Real.exp (-((k + 1 : ℝ) * n))) := by gcongr
      _ = w * (S + (3 * (m : ℝ) ^ (2 * k) + 1) * Real.exp (-((k + 1 : ℝ) * n))) := by rw [hS]; ring
      _ ≤ w * (C₄ * U / n + U / n) := by gcongr
      _ = C * (C₄ + 1) / Real.sqrt n * (1 / n ^ 2 * U) := by rw [hwd]; field_simp
      _ ≤ (c₃ * ε / 4) * (1 / n ^ 2 * U) := by
          exact mul_le_mul_of_nonneg_right key1 (by positivity)
      _ = ε / 4 / n ^ 2 * (c₃ * U) := by ring
      _ ≤ _ := by gcongr
  have kb : kap k p ≤ k / η ^ 2 := by
    unfold kap
    have : (1 - p) / p ≤ 1 / η := by
      rw [div_le_div_iff₀ p0 hη]; nlinarith
    have h' : ((1 - p) / p) ^ 2 ≤ (1 / η) ^ 2 := by gcongr
    calc _ ≤ (k : ℝ) * (1 / η) ^ 2 / 2 := by gcongr
      _ = k / η ^ 2 / 2 := by ring
      _ ≤ _ := by have : 0 ≤ (k : ℝ) / η ^ 2 := by positivity
                  linarith
  have kap0 : 0 ≤ kap k p := by unfold kap; positivity
  have t2 : |kap k p / n ^ 2| * S ≤ ε / 4 / n ^ 2 * f := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ k / η ^ 2 / n ^ 2 * (C₄ * U / n) := by gcongr
      _ = k / η ^ 2 * C₄ / n * (1 / n ^ 2 * U) := by field_simp
      _ ≤ (c₃ * ε / 4) * (1 / n ^ 2 * U) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : k / η ^ 2 * C₄ / (c₃ * ε / 4) ≤ n := h6.trans (by exact_mod_cast (by omega : N₆ ≤ n))
          rw [div_le_iff₀ (by positivity)] at this
          rw [div_le_iff₀ n0]; linarith
      _ = ε / 4 / n ^ 2 * (c₃ * U) := by ring
      _ ≤ _ := by gcongr
  refine ⟨f0, r2.trans ?_⟩
  have t3 : ε / 4 / n ^ 2 * av m n a c N ≤ ε / 4 / n ^ 2 * (2 * f) := by gcongr
  calc _ ≤ ε / 4 / n ^ 2 * (2 * f) + ε / 4 / n ^ 2 * f + ε / 4 / n ^ 2 * f := add_le_add (add_le_add t3 t1) t2
    _ = _ := by ring

end DiagonalFixed
