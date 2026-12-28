module

public import Review.MarginLowerProof.Repeat

@[expose] public section

/-! # The lower bound for exact deficiency beyond the square of the logarithm -/

noncomputable section
namespace MarginLower
open Finset Filter MarginLowRank MarginLowRank.Answer
open scoped Real Topology Classical

lemma sq_le_pow (l : ℕ) : l ^ 2 ≤ 4 * 2 ^ l := by
  have h : ∀ l, 2 * l + 1 ≤ 4 * 2 ^ l := by
    intro l
    induction l with
    | zero => norm_num
    | succ l ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
  induction l with
  | zero => norm_num
  | succ l ih => rw [pow_succ 2 l]; have := h l; nlinarith

lemma log_two_le (N : ℕ) : (Nat.log 2 N : ℝ) ≤ 2 * Real.sqrt N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 h.ne'
  have h2 := sq_le_pow (Nat.log 2 N)
  have h3 : ((Nat.log 2 N ^ 2 : ℕ) : ℝ) ≤ (4 * N : ℕ) := by exact_mod_cast h2.trans (by omega)
  push_cast at h3
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith

/-- The buffer is a small fraction of the height. -/
lemma buffer_small {η ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (bufferSize η (2 * k) : ℝ) ≤ ε * k := by
  set C := ⌈2 / η⌉₊ with hC
  set A : ℝ := 3 * C + 4 * (C + 1) with hA
  have A0 : 0 < A := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge ((A / ε) ^ 2)
  refine ⟨max K 1, fun k hk => ?_⟩
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have k0 : (0 : ℝ) < k := by linarith
  have s1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 k1
  have ss : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt k0.le
  have big : A / ε ≤ Real.sqrt k := by
    apply Real.le_sqrt_of_sq_le
    exact hK.trans (by exact_mod_cast (by omega : K ≤ k))
  rw [div_le_iff₀ hε] at big
  have lg := log_two_le (2 * k)
  have sq2 : Real.sqrt ((2 * k : ℕ) : ℝ) ≤ 2 * Real.sqrt k := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt k0.le]; push_cast; linarith
  unfold bufferSize
  push_cast
  have C0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (3 * C + (C + 1) * (Nat.log 2 (2 * k) : ℝ) : ℝ)
      ≤ 3 * C * Real.sqrt k + (C + 1) * (4 * Real.sqrt k) := by
        have : 3 * (C : ℝ) ≤ 3 * C * Real.sqrt k := le_mul_of_one_le_right (by positivity) s1
        have : (Nat.log 2 (2 * k) : ℝ) ≤ 4 * Real.sqrt k := by linarith
        gcongr
    _ = A * Real.sqrt k := by rw [hA]; ring
    _ ≤ (Real.sqrt k * ε) * Real.sqrt k := by gcongr
    _ = ε * k := by rw [mul_comm _ ε, mul_assoc, ss]

theorem exact_large {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ k : ℕ, k ≤ m - minRank m n a c →
        Real.log m ^ 2 ≤ k →
          (n.choose a : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n a c (fun Y => deficiency Y = k) := by
  obtain ⟨κ, κ0, n₀, hκ⟩ := choose_growth hη hη1
  obtain ⟨K, hK⟩ := buffer_small (η := η) (show 0 < min 1 (ε / 2) by positivity)
  have lg : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((lg.eventually_ge_atTop (max 1 K)).and
    (lg.eventually_ge_atTop (10 / (κ * ε))))
  refine ⟨max N (max n₀ 5), ?_⟩
  intro m n hm hmn p p1 p2 a c ha hc k hk kl
  obtain ⟨L1, L2⟩ := hN m (by omega)
  have l1 : 1 ≤ Real.log m := (le_max_left _ _).trans L1
  have lK : (K : ℝ) ≤ Real.log m := (le_max_right _ _).trans L1
  have m0 : 0 < m := by omega
  have mr : (0 : ℝ) < m := by exact_mod_cast m0
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have kk : K ≤ k := by
    have : (K : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have k1 : (1 : ℝ) ≤ k := by nlinarith
  have k1' : 1 ≤ k := by exact_mod_cast k1
  have B := hK k kk
  have B1 : bufferSize η (2 * k) ≤ k := by
    have : (bufferSize η (2 * k) : ℝ) ≤ 1 * k := B.trans (by gcongr; exact min_le_left _ _)
    rw [one_mul] at this; exact_mod_cast this
  have B2 : (bufferSize η (2 * k) : ℝ) ≤ ε / 2 * k := B.trans (by gcongr; exact min_le_right _ _)
  have Cp : 0 < ⌈2 / η⌉₊ := Nat.ceil_pos.2 (by positivity)
  have Bp : 0 < bufferSize η (2 * k) := by unfold bufferSize; omega
  set M := k + bufferSize η (2 * k) with hM
  have mono : bufferSize η M ≤ bufferSize η (2 * k) := by
    unfold bufferSize
    have := Nat.log_mono_right (b := 2) (show M ≤ 2 * k by omega)
    gcongr
  have F := (finite_lower hη hη1 p1 p2 m0 hmn ha hc hk (M := M) (by omega) (by omega)
    (by rintro ⟨h, -⟩; omega)).2
  refine le_trans ?_ F
  have an := weight_pos hη p1 p2 (by omega : 0 < n) ha
  have G := hκ n a (by omega) p p1 p2 ha
  set C : ℝ := (n.choose a : ℝ) with hC
  have C0 : 0 < C := (Real.exp_pos _).trans_le G
  have C1 : 1 ≤ C := (Real.one_le_exp (by positivity)).trans G
  have a1 : C ^ min m M ≤ C ^ ((1 + ε / 2) * k) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le C1
    calc ((min m M : ℕ) : ℝ) ≤ (M : ℕ) := by exact_mod_cast min_le_right _ _
      _ = k + bufferSize η (2 * k) := by rw [hM]; push_cast; ring
      _ ≤ _ := by linarith
  -- the cost of recording the switches
  have a2 : ((m : ℝ) + 1) * (m * n) ^ (2 * m) ≤ C ^ (ε / 2 * k) := by
    have h1 : (m : ℝ) + 1 ≤ Real.exp m := Real.add_one_le_exp _
    have h2 : ((m : ℝ) * n) ^ (2 * m) = Real.exp ((2 * m) * (Real.log m + Real.log n)) := by
      rw [← Real.log_mul mr.ne' nr.ne', ← Real.exp_log (by positivity : 0 < (m : ℝ) * n),
        ← Real.exp_natCast_mul, Real.log_exp]
      push_cast; rfl
    have h3 : m * Real.log n ≤ n * Real.log m := by
      have e3 : Real.exp 1 ≤ 5 := by linarith [Real.exp_one_lt_three]
      have m5 : (5 : ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
      have h := Real.log_div_self_antitoneOn (a := (m : ℝ)) (b := n)
        (show Real.exp 1 ≤ (m : ℝ) by linarith) (show Real.exp 1 ≤ (n : ℝ) by linarith) mn
      simp only at h
      rw [div_le_div_iff₀ nr mr] at h
      linarith
    have h4 : m * Real.log m ≤ n * Real.log m := by gcongr
    have h5 : (m : ℝ) ≤ n * Real.log m := by nlinarith
    calc _ ≤ Real.exp m * Real.exp ((2 * m) * (Real.log m + Real.log n)) := by
          rw [h2]; gcongr
      _ = Real.exp (m + (2 * m) * (Real.log m + Real.log n)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (κ * n * (ε / 2 * k)) := by
          apply Real.exp_le_exp.2
          rw [div_le_iff₀ (by positivity)] at L2
          have : 10 * (n * Real.log m) ≤ κ * n * (ε * k) := by
            calc 10 * (n * Real.log m) ≤ (Real.log m * (κ * ε)) * (n * Real.log m) := by gcongr
              _ = κ * n * (ε * Real.log m ^ 2) := by ring
              _ ≤ _ := by gcongr
          linarith
      _ = Real.exp (κ * n) ^ (ε / 2 * k) := Real.exp_mul _ _
      _ ≤ _ := by gcongr
  rw [show -((1 + ε) * (k : ℝ)) = -((1 + ε / 2) * k + ε / 2 * k) by ring, Real.rpow_neg C0.le,
    Real.rpow_add C0, mul_inv]
  have z1 : 0 < C ^ min m M := pow_pos C0 _
  have z2 : 0 < ((m : ℝ) + 1) * (m * n) ^ (2 * m) := by positivity
  calc _ ≤ (C ^ min m M)⁻¹ * (((m : ℝ) + 1) * (m * n) ^ (2 * m))⁻¹ :=
        mul_le_mul (inv_anti₀ z1 a1) (inv_anti₀ z2 a2)
          (inv_nonneg.2 (Real.rpow_nonneg C0.le _)) (inv_nonneg.2 z1.le)
    _ = _ := (div_eq_mul_inv _ _).symm

/-- The tail over the whole attainable range. -/
theorem tail_all {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ k : ℕ, 1 ≤ k → k ≤ m - minRank m n a c →
          (n.choose a : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n a c (fun Y => k ≤ deficiency Y) := by
  obtain ⟨m₁, h1⟩ := tail_small hη hη1 hε
  obtain ⟨m₂, h2⟩ := exact_large hη hη1 hε
  refine ⟨max m₁ m₂, fun m n hm hmn p p1 p2 a c ha hc k k1 hk => ?_⟩
  rcases le_total (k : ℝ) (Real.log m ^ 2) with h | h
  · exact h1 m n (by omega) hmn p p1 p2 a c ha hc k k1 h
  · refine (h2 m n (by omega) hmn p p1 p2 a c ha hc k hk h).trans ?_
    unfold pr
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card ?_)) (Nat.cast_nonneg _)
    intro Y hY
    simp only [mem_filter, mem_univ, true_and] at hY ⊢
    exact ⟨hY.1, hY.2.ge⟩

end MarginLower
