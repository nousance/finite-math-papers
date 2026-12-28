module

public import Review.MarginMatchProof.Union
public import Review.MarginMatchProof.Columns
public import Review.MarginMatchProof.Minor
public import Review.MarginPairsProof.Answer

@[expose] public section

/-! # The bounds behind Theorem 14.1, all relative to A_k -/

noncomputable section
namespace MarginMatch
open Finset MarginLowRank.Answer MarginPairs
open scoped Classical

/-- Every quantity that tends to infinity is large in the end. -/
lemma large {κ : ℝ} (hκ : 0 < κ) (K : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ κ * n := by
  obtain ⟨n₀, h⟩ := exists_nat_ge (K / κ)
  refine ⟨n₀, fun n hn => ?_⟩
  have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have := h.trans this
  rw [div_le_iff₀ hκ] at this; linarith

/-- One more unit of deficiency costs more than any constant. -/
lemma tail_small (k : ℕ) {L η t : ℝ} (hL : 0 < L) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (ht : 0 < t) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        pr m n a c (fun X => k + 1 ≤ deficiency X) ≤ t / (n.choose a : ℝ) ^ k := by
  obtain ⟨m₀, H⟩ := MarginLower.upper_rate hη hη1 (1 / (2 * (k + 1))) (by positivity)
  obtain ⟨κ, κ0, n₁, G⟩ := MarginLower.choose_growth hη hη1
  obtain ⟨n₂, h2⟩ := large hL m₀
  obtain ⟨n₃, h3⟩ := large κ0 (1 / t ^ 2)
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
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
  rw [e, Real.rpow_add b0, Real.rpow_neg b0.le, Real.rpow_natCast, div_eq_inv_mul t]
  gcongr
  rw [Real.rpow_neg b0.le, ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.2 b0) ht]
  apply Real.le_sqrt_of_sq_le
  have := h3 n (by omega)
  rw [inv_pow, ← one_div]
  linarith [Real.add_one_le_exp (κ * n)]

set_option maxHeartbeats 1000000 in
/-- The estimates for the union of the row matchings. -/
theorem facts (cgm : DenseEnumeration) {k : ℕ} (hk : 1 ≤ k) {L η e : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (he : 0 < e) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        2 * k + 4 ≤ m ∧ 0 < expected k m n a p ∧
        (1 - e) * expected k m n a p ≤ pr m n a c (Matching p k) ∧
        pr m n a c (Matching p k) ≤ (1 + e) * expected k m n a p ∧
        pr m n a c (fun X => k + 1 ≤ deficiency X) ≤ e * expected k m n a p ∧
        pr m n a c (fun X => MarginGain.Answer.LinkForest p k X ∧ ¬ Matching p k X) ≤ e * expected k m n a p ∧
        total m n a c k p ≤ (1 + e) * ((2 ^ k * k.factorial : ℕ) * expected k m n a p) := by
  obtain ⟨κ, κ0, low⟩ := expected_low k hL
  obtain ⟨n₁, h1⟩ := mat_prob cgm k hL hη (show 0 < e / 2 by positivity)
  obtain ⟨n₂, h2⟩ := tail_small k hL hη hη1 (show 0 < κ * (e / 2) by positivity)
  obtain ⟨C, C0, n₃, h3⟩ := overlap cgm hk hL hη
  obtain ⟨n₄, h4⟩ := large hL (4 * k + 4)
  obtain ⟨n₅, h5⟩ := large hL (C / (κ * e))
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ 1)))), ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc
  have m4 : 4 * k + 4 ≤ m := by
    have := (h4 n (by omega)).trans hm; exact_mod_cast this
  have m0 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have A1 := low m n a p (by omega) an (by omega) hm
  obtain ⟨A, hA⟩ : ∃ A, A = expected k m n a p := ⟨_, rfl⟩
  rw [← hA] at A1 ⊢
  have mk1 : (1 : ℝ) ≤ (m : ℝ) ^ (2 * k) := one_le_pow₀ m0
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) A1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((2 ^ k * k.factorial : ℕ) : ℝ) := ⟨_, rfl⟩
  have N1 : 1 ≤ N := by
    rw [hN]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have NA : (m.descFactorial (2 * k) : ℝ) * (lam p m n ^ k / (n.choose a : ℝ) ^ k) = N * A := by
    rw [hA, hN]; unfold expected; push_cast; field_simp
  have cE : (Fintype.card (Fin k × Bool ↪ Fin m) : ℝ) = m.descFactorial (2 * k) := by
    rw [Fintype.card_embedding_eq]; simp [mul_comm]
  have one := h1 m n (by omega) hm hmn p p1 p2 a c ha hc
  have S1 : (1 - e / 2) * (N * A) ≤ total m n a c k p := by
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ _ fun ρ _ => (one ρ).1)
    rw [card_univ, nsmul_eq_mul, cE, ← NA]; ring
  have S2 : total m n a c k p ≤ (1 + e / 2) * (N * A) := by
    refine le_trans (sum_le_card_nsmul _ _ _ fun ρ _ => (one ρ).2) (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul, cE, ← NA]; ring
  have T := h2 m n (by omega) hm hmn p p1 p2 a c ha hc
  have T1 : (m : ℝ) ^ (2 * k) * pr m n a c (fun X => k + 1 ≤ deficiency X) ≤ e / 2 * A := by
    calc _ ≤ (m : ℝ) ^ (2 * k) * (κ * (e / 2) / (n.choose a : ℝ) ^ k) := by gcongr
      _ = e / 2 * (κ * (m : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k) := by ring
      _ ≤ _ := by gcongr
  have T0 := pr_nonneg (m := m) (n := n) (a := a) (c := c) (fun X => k + 1 ≤ deficiency X)
  have U1 := union_low m n a c k p
  have U2 := union_high (n := n) (a := a) (k := k) (p := p) hc (by omega)
  rw [← hN] at U1 U2
  have NAp : 0 < N * A := by positivity
  have AN : A ≤ N * A := le_mul_of_one_le_left A0.le N1
  refine ⟨by omega, A0, ?_, ?_, ?_, ?_, ?_⟩
  · have : N * ((1 - e) * A) ≤ N * pr m n a c (Matching p k) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  · have : N * pr m n a c (Matching p k) ≤ N * ((1 + e) * A) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  · have : pr m n a c (fun X => k + 1 ≤ deficiency X) ≤ (m : ℝ) ^ (2 * k) * pr m n a c (fun X => k + 1 ≤ deficiency X) :=
      le_mul_of_one_le_left T0 mk1
    nlinarith
  · refine (h3 m n (by omega) (by omega) hm hmn p p1 p2 a c ha hc).trans ?_
    have q := (h5 n (by omega)).trans hm
    rw [div_le_iff₀ (by positivity)] at q
    calc _ ≤ (m * (κ * e)) * (m : ℝ) ^ (2 * k - 1) / (n.choose a : ℝ) ^ k := by gcongr
      _ = e * (κ * ((m : ℝ) ^ (2 * k - 1) * m) / (n.choose a : ℝ) ^ k) := by ring
      _ = e * (κ * (m : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k) := by
          rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
      _ ≤ _ := by gcongr
  · rw [← hN]; nlinarith

/-- The saving of the local gain is small against A_k. -/
lemma gain_small (k : ℕ) {L η e C : ℝ} (hL : 0 < L) (hη : 0 < η) (he : 0 < e) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      Real.exp (-(k * n * Real.binEntropy p) - C * n) ≤ e * expected k m n a p := by
  obtain ⟨κ, κ0, low⟩ := expected_low k hL
  obtain ⟨n₁, h1⟩ := large hL (4 * k + 1)
  obtain ⟨n₂, h2⟩ := large hC (1 / (κ * e))
  refine ⟨max n₁ (max n₂ 1), ?_⟩
  intro m n hn hm p p1 p2 a ha
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have m4 : 4 * k + 1 ≤ m := by
    have := (h1 n (by omega)).trans hm; exact_mod_cast this
  have m0 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have A1 := low m n a p (by omega) an (by omega) hm
  have mk1 : (1 : ℝ) ≤ (m : ℝ) ^ (2 * k) := one_le_pow₀ m0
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
  have b2 : Real.exp (-(C * n)) ≤ κ * e := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), ← one_div]
    linarith [h2 n (by omega), Real.add_one_le_exp (C * n)]
  calc _ = Real.exp (-(k * n * Real.binEntropy p)) * Real.exp (-(C * n)) := by rw [← Real.exp_add]; congr 1
    _ ≤ 1 / (n.choose a : ℝ) ^ k * (κ * e) := by gcongr
    _ = e * (κ * 1 / (n.choose a : ℝ) ^ k) := by ring
    _ ≤ e * (κ * (m : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k) := by gcongr
    _ ≤ _ := by gcongr

/-- Matchings on both sides of a square. -/
theorem both_small (cgm : DenseEnumeration) {k : ℕ} (hk : 1 ≤ k) {η e : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (he : 0 < e) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => Matching p k X ∧ Matching p k (tr X)) ≤ e * expected k n n a p := by
  obtain ⟨n₁, h1⟩ := facts cgm hk one_pos hη hη1 one_pos
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((2 ^ k * k.factorial : ℕ) : ℝ) := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; exact_mod_cast (by positivity : 0 < 2 ^ k * k.factorial)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n₂, h2⟩ := power_small (show 0 < η ^ 2 / 2 * Real.log 2 by positivity) (show 0 < 8 * N / e by positivity)
  obtain ⟨n₃, h3⟩ := large (show 0 < η ^ 2 / 2 by positivity) (2 * k + 2)
  refine ⟨max n₁ (max n₂ (max n₃ 1)), ?_⟩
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
  have pw : 4 * N * n ^ 3 ≤ e * 2 ^ r := by
    have q := h2 n (by omega)
    have e1 : Real.exp (η ^ 2 / 2 * Real.log 2 * n) ≤ 2 * 2 ^ r := by
      calc _ ≤ Real.exp (Real.log 2 * ((r : ℝ) + 1)) := Real.exp_le_exp.2 (by nlinarith)
        _ = _ := by
            rw [← Real.rpow_def_of_pos (by norm_num)]
            rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast, mul_comm]
    have e2 : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ n1 (by norm_num)
    have e3 : 8 * N / e * n ^ 3 ≤ 2 * 2 ^ r := le_trans (by gcongr) (q.trans e1)
    rw [div_mul_eq_mul_div, div_le_iff₀ he] at e3
    linarith
  calc _ ≤ 2 * n ^ 3 / 2 ^ r * ((1 + 1) * (N * A)) := by
        gcongr; exact tot
    _ = (4 * N * n ^ 3) / 2 ^ r * A := by ring
    _ ≤ e * A := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        exact pw

end MarginMatch
