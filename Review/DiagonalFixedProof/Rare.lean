module

public import Review.MarginMatchProof.Answer

@[expose] public section

/-! # Exponential rates for the omitted events, relative to 1 / binom(n, a)^k -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFixed
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

/-- One more unit of deficiency. -/
theorem tail_exp (k : ℕ) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ (θ : ℝ) (n₀ : ℕ), 0 < θ ∧ ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        pr m n a c (fun X => k + 1 ≤ deficiency X) ≤ Real.exp (-(θ * n)) / (n.choose a : ℝ) ^ k := by
  obtain ⟨m₀, H⟩ := MarginLower.upper_rate hη hη1 (1 / (2 * (k + 1))) (by positivity)
  obtain ⟨κ, κ0, n₁, G⟩ := MarginLower.choose_growth hη hη1
  obtain ⟨n₂, h2⟩ := large hL m₀
  refine ⟨κ / 2, max n₁ n₂, by positivity, ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc
  have b1 := G n a (by omega) p p1 p2 ha
  have b0 : (0 : ℝ) < n.choose a := lt_of_lt_of_le (Real.exp_pos _) b1
  by_cases hk : k + 1 ≤ m - minRank m n a c
  swap
  · have : ∀ X : Fin m → Fin n → Bool, ¬ (Regular a c X ∧ k + 1 ≤ deficiency X) := by
      rintro X ⟨h, h'⟩
      apply hk
      refine h'.trans (Nat.sub_le_sub_left ?_ _)
      exact Nat.sInf_le ⟨X, h, rfl⟩
    unfold pr; simp only [this]; simp; positivity
  have mm : m₀ ≤ m := by
    have := (h2 n (by omega)).trans hm; exact_mod_cast this
  refine (H m n mm hmn p p1 p2 a c ha hc (k + 1) (by omega) hk).trans ?_
  have e : -((1 - 1 / (2 * ((k : ℝ) + 1))) * ((k + 1 : ℕ) : ℝ)) = -(k : ℝ) + -(1 / 2) := by
    push_cast; field_simp; ring
  rw [e, Real.rpow_add b0, Real.rpow_neg b0.le, Real.rpow_natCast, div_eq_inv_mul (Real.exp _)]
  gcongr
  calc (n.choose a : ℝ) ^ (-(1 / 2) : ℝ) ≤ (Real.exp (κ * n)) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) b1 (by norm_num)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

/-- The saving of the local gain. -/
theorem gain_exp (k : ℕ) {η C : ℝ} (hη : 0 < η) {n a : ℕ} {p : ℝ} (p1 : η ≤ p) (p2 : p ≤ 1 - η) (ha : (a : ℝ) = p * n) :
    Real.exp (-(k * n * Real.binEntropy p) - C * n) ≤ Real.exp (-(C * n)) / (n.choose a : ℝ) ^ k := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have bH : (n.choose a : ℝ) * Real.exp (-(n * Real.binEntropy p)) ≤ 1 := by
    rw [← MarginGood.weight_exp p0 (by linarith) ha]
    have h := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ))
      (fun _ _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le an)))
    unfold MarginLower.rowWeight; ring
  have b1 : Real.exp (-(k * n * Real.binEntropy p)) ≤ 1 / (n.choose a : ℝ) ^ k := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = ((n.choose a : ℝ) * Real.exp (-(n * Real.binEntropy p))) ^ k := by
          rw [mul_pow, ← Real.exp_natCast_mul, mul_comm]; congr 2; ring
      _ ≤ 1 := pow_le_one₀ (by positivity) bH
  calc _ = Real.exp (-(k * n * Real.binEntropy p)) * Real.exp (-(C * n)) := by rw [← Real.exp_add]; congr 1
    _ ≤ 1 / (n.choose a : ℝ) ^ k * Real.exp (-(C * n)) := by gcongr
    _ = _ := by ring

/-- Matchings on both sides of a square. -/
theorem both_exp (cgm : DenseEnumeration) {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ (θ : ℝ) (n₀ : ℕ), 0 < θ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => Matching p k X ∧ Matching p k (tr X)) ≤ Real.exp (-(θ * n)) * expected k n n a p := by
  obtain ⟨n₁, h1⟩ := facts cgm hk one_pos hη hη1 one_pos
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((2 ^ k * k.factorial : ℕ) : ℝ) := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; exact_mod_cast (by positivity : 0 < 2 ^ k * k.factorial)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n₂, h2⟩ := power_small (show 0 < η ^ 2 / 4 * Real.log 2 by positivity) (show 0 < 8 * N by positivity)
  obtain ⟨n₃, h3⟩ := large (show 0 < η ^ 2 / 2 by positivity) (2 * k + 2)
  refine ⟨η ^ 2 / 4 * Real.log 2, max n₁ (max n₂ (max n₃ 1)), by positivity, ?_⟩
  intro n hn p p1 p2 a ha
  have p0 : 0 < p := by linarith
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith
    exact_mod_cast this
  obtain ⟨-, A0, -, -, -, -, tot⟩ := h1 n n (by omega) (by rw [one_mul]) le_rfl p p1 p2 a a ha ha
  rw [← hN] at tot
  obtain ⟨A, hA⟩ : ∃ A, A = expected k n n a p := ⟨_, rfl⟩
  rw [← hA] at A0 tot ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊η ^ 2 / 2 * n⌋₊ := ⟨_, rfl⟩
  have r1 : (r : ℝ) ≤ η ^ 2 / 2 * n := by rw [hr]; exact Nat.floor_le (by positivity)
  have r2 : η ^ 2 / 2 * n < r + 1 := by rw [hr]; exact Nat.lt_floor_add_one _
  have room : n * (r + 2 * k) + a < a * (n - a) := by
    have q := h3 n (by omega)
    have aR : (a : ℝ) ≤ n := by exact_mod_cast an
    have sq1 : η ^ 2 * n ^ 2 ≤ (a : ℝ) * (n - a) := by
      have e1 : η * n ≤ a := by rw [ha]; gcongr
      have e2 : η * n ≤ (n : ℝ) - a := by rw [ha]; nlinarith
      calc _ = (η * n) * (η * n) := by ring
        _ ≤ _ := by gcongr
    have : ((n * (r + 2 * k) + a : ℕ) : ℝ) < ((a * (n - a) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub an]
      calc (n : ℝ) * (r + 2 * k) + a ≤ n * (η ^ 2 / 2 * n + 2 * k) + n := by gcongr
        _ < n * (η ^ 2 / 2 * n + η ^ 2 / 2 * n) := by nlinarith
        _ = η ^ 2 * n ^ 2 := by ring
        _ ≤ _ := sq1
    exact_mod_cast this
  have un : pr n n a a (fun X => Matching p k X ∧ Matching p k (tr X)) ≤ ∑ ρ : Fin k × Bool ↪ Fin n,
      pr n n a a (fun X => Mat (link p X) k ρ ∧ ∃ j j', j ≠ j' ∧ Linked p (fun j i => X i j) j j') := by
    simp only [pr_av]
    rw [← av_sum]
    refine av_mono fun X hX => ?_
    by_cases h : Matching p k X ∧ Matching p k (tr X)
    · rw [ind_pos h]
      obtain ⟨⟨ρ, h1⟩, ρ', h2⟩ := h
      have h3 : Mat (link p X) k ρ ∧ ∃ j j', j ≠ j' ∧ Linked p (fun j i => X i j) j j' :=
        ⟨h1, _, _, fun e => by simpa using ρ'.injective e, h2 ⟨0, hk⟩⟩
      exact le_trans (le_of_eq (ind_pos h3).symm) (single_le_sum (f := fun ρ : Fin k × Bool ↪ Fin n =>
          ind (Mat (link p X) k ρ ∧ ∃ j j', j ≠ j' ∧ Linked p (fun j i => X i j) j j')) (fun _ _ => ind_nonneg _) (mem_univ ρ))
    · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg _
  have each : ∀ ρ : Fin k × Bool ↪ Fin n,
      pr n n a a (fun X => Mat (link p X) k ρ ∧ ∃ j j', j ≠ j' ∧ Linked p (fun j i => X i j) j j') ≤
        2 * n ^ 3 / 2 ^ r * pr n n a a (fun X => Mat (link p X) k ρ) := by
    intro ρ
    have cU : #(univ.map ρ) = 2 * k := by rw [card_map, card_univ]; simp [mul_comm]
    refine columns_rare (univ.map ρ) (fun X => Mat (link p X) k ρ) ?_ (by rw [cU]; exact room)
    intro X Y h hX i
    have h1 := h _ (mem_map_of_mem ρ (mem_univ (i, false)))
    have h2 := h _ (mem_map_of_mem ρ (mem_univ (i, true)))
    have := hX i
    show Linked p Y _ _
    have : Linked p X (ρ (i, false)) (ρ (i, true)) := this
    unfold Linked MarginGain.Answer.Linked at this ⊢
    rw [← h1, ← h2]; exact this
  refine un.trans ((sum_le_sum fun ρ _ => each ρ).trans ?_)
  rw [← mul_sum]
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (η ^ 2 / 4 * Real.log 2 * n) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact Real.exp_pos _
  have pw : 4 * N * n ^ 3 * g ≤ 2 ^ r := by
    have q := h2 n (by omega)
    rw [← hg] at q
    have e1 : g * g ≤ 2 * 2 ^ r := by
      calc _ = Real.exp (η ^ 2 / 2 * Real.log 2 * n) := by rw [hg, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (Real.log 2 * ((r : ℝ) + 1)) := Real.exp_le_exp.2 (by nlinarith)
        _ = _ := by
            rw [← Real.rpow_def_of_pos (by norm_num)]
            rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast, mul_comm]
    have e2 : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ n1 (by norm_num)
    have e3 : 8 * N * n ^ 3 * g ≤ g * g := by gcongr; exact le_trans (by gcongr) q
    linarith
  have ge : Real.exp (-(η ^ 2 / 4 * Real.log 2 * n)) = 1 / g := by rw [hg, Real.exp_neg, one_div]
  rw [ge]
  calc _ ≤ 2 * n ^ 3 / 2 ^ r * ((1 + 1) * (N * A)) := by
        gcongr; exact tot
    _ = (4 * N * n ^ 3) / 2 ^ r * A := by ring
    _ ≤ 1 / g * A := by
        refine mul_le_mul_of_nonneg_right ?_ A0.le
        rw [div_le_div_iff₀ (by positivity) g0, one_mul]
        exact pw

end DiagonalFixed
