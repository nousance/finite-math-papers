module

public import Review.DiagonalOrdersProof.Count
public import Review.DiagonalExpansionProof.Resolvent
public import Review.DiagonalExpansionProof.Eval

@[expose] public section

/-! # Display (excess): R_j has norm at most (m/n) (C j / n)^j -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalOrders
open Finset DiagonalExpansion DiagonalFormal
open scoped Nat Classical

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {A r : ℝ} {l : ℝ}

theorem nrm_prod {K : ℕ} (l0 : 0 ≤ l) {κ : Type*} (s : Finset κ) (f : κ → PowerSeries ℝ) : nrm K l (∏ u ∈ s, f u) ≤ ∏ u ∈ s, nrm K l (f u) := by
  induction s using Finset.induction_on with
  | empty => simp [nrm_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (nrm_mul l0 _ _).trans (mul_le_mul_of_nonneg_left ih (nrm_nonneg l0 _))

theorem pairs_card {p : ℕ} {μ : Equiv.Perm (Fin (2 * p))} (hμ : ∀ u, μ u ≠ u ∧ μ (μ u) = u) : #(univ.filter fun u => u < μ u) = p := by
  have h1 : #(univ.filter fun u => u < μ u) = #(univ.filter fun u => ¬ u < μ u) := by
    refine card_bij (fun u _ => μ u) ?_ (fun _ _ _ _ h => μ.injective h) ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [(hμ u).2]; exact hu.not_gt
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨μ u, by simp only [mem_filter, mem_univ, true_and]; rw [(hμ u).2]; exact lt_of_le_of_ne (not_lt.mp hu) (hμ u).1, (hμ u).2⟩
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * p)))) (fun u => u < μ u)
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-- One entry with its weight. -/
theorem B_wt (H : Good T m A r) (l1 : 1 ≤ l) (lr : l * r < 1) (K : ℕ) (a b : Fin n ⊕ Fin n) :
    nrm K l (B (blk T) a b) ≤ cst A r l / n * (wt T m a + wt T m b) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hA := H.A0; have hr := H.r0
  have l0 : 0 < l := by linarith
  have d0 : 0 < 1 - l * r := by linarith
  set d := l ^ 2 / (1 - l * r) with hd
  have dp : 0 < d := by positivity
  have hc : cst A r l = A * l + 2 * A ^ 2 * d + 1 := by rw [cst, hd]; ring
  have wa := wt0 H a; have wb := wt0 H b
  have h1 : |blk T a b| ≤ A / n * (wt T m a + wt T m b) := by
    have key : ∀ i j, |T i j| ≤ A / n * (wt T m (Sum.inl i) + wt T m (Sum.inr j)) := by
      intro i j
      have w2 := wt0 H (Sum.inr j)
      by_cases h : ∃ j, T i j ≠ 0
      · have : wt T m (Sum.inl i) = 1 := by simp only [wt]; rw [if_pos h]
        rw [this]
        calc _ ≤ A / n * 1 := by rw [mul_one]; exact H.ent i j
          _ ≤ _ := by gcongr; linarith
      · push Not at h
        rw [h j, abs_zero]
        have w1 := wt0 H (Sum.inl i)
        positivity
    rcases a with i | i <;> rcases b with j | j
    · simp only [blk, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, abs_zero]; positivity
    · exact key i j
    · rw [add_comm]; exact key j i
    · simp only [blk, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero]; positivity
  have h2 : √(wt T m a) * √(wt T m b) ≤ wt T m a + wt T m b := by
    nlinarith [Real.sq_sqrt wa, Real.sq_sqrt wb, sq_nonneg (√(wt T m a) - √(wt T m b)), Real.sqrt_nonneg (wt T m a), Real.sqrt_nonneg (wt T m b)]
  refine (B_nrm H l1 lr K a b).trans ?_
  calc _ ≤ A / n * (wt T m a + wt T m b) * l + (wt T m a + wt T m b) * (A ^ 2 / n) * d := by gcongr
    _ = (A * l + A ^ 2 * d) / n * (wt T m a + wt T m b) := by ring
    _ ≤ _ := by
      gcongr
      rw [hc]
      have : 0 < A ^ 2 * d := by positivity
      linarith

/-- The norm of one part through the numbers of permutations and matchings. -/
theorem part_nrm (H : Good T m A r) (l1 : 1 ≤ l) (lr : l * r < 1) (K : ℕ) (p h : ℕ) (hp : 1 ≤ p) :
    nrm K l (part (B (blk T)) p h) ≤ ((2 * p)! : ℝ)⁻¹ * (#(univ.filter fun π : Equiv.Perm (Fin (2 * p)) => π.partition.parts.card = h ∧ ∀ a ∈ π.partition.parts, 3 ≤ a)
      * (#(univ.filter (fun μ : Equiv.Perm (Fin (2 * p)) => ∀ u, μ u ≠ u ∧ μ (μ u) = u)) * ((cst A r l / n) ^ p * (4 * m * (2 * n) ^ h / (2 * n))))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have l0 : 0 ≤ l := by linarith
  have PR := pre H l1 lr K
  have C0 : 0 < cst A r l := PR.C0
  rw [part, nrm_smul]
  have e1 : |((-1 : ℝ) ^ h / (2 * p)!)| = ((2 * p)! : ℝ)⁻¹ := by rw [abs_div, abs_pow]; simp
  rw [e1]
  gcongr
  refine (nrm_sum l0 _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun π hπ => ?_
  refine (nrm_sum l0 _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun μ hμ => ?_
  have hμ' := (mem_filter.mp hμ).2
  obtain ⟨u0, hu0⟩ : (univ.filter fun u => u < μ u).Nonempty := card_pos.mp (by rw [pairs_card hμ']; exact hp)
  refine (nrm_sum l0 _ _).trans ?_
  have key : ∀ i : Fin (2 * p) → Fin n ⊕ Fin n, nrm K l (∏ u ∈ univ.filter (fun u => u < μ u), B (blk T) (i u) (i (μ u))) ≤
      (cst A r l / n) ^ p * (wt T m (i u0) + wt T m (i (μ u0))) := by
    intro i
    refine (nrm_prod l0 _ _).trans ?_
    rw [← mul_prod_erase _ _ hu0]
    have h1 : ∏ u ∈ (univ.filter fun u => u < μ u).erase u0, nrm K l (B (blk T) (i u) (i (μ u))) ≤ (cst A r l / n) ^ (p - 1) := by
      refine (prod_le_prod₀ (fun _ _ => nrm_nonneg l0 _) (fun u _ => PR.ent _ _)).trans ?_
      rw [prod_const, card_erase_of_mem hu0, pairs_card hμ']
    calc _ ≤ cst A r l / n * (wt T m (i u0) + wt T m (i (μ u0))) * (cst A r l / n) ^ (p - 1) :=
          mul_le_mul (B_wt H l1 lr K _ _) h1 (prod_nonneg fun _ _ => nrm_nonneg l0 _)
            (mul_nonneg (by positivity) (add_nonneg (wt0 H _) (wt0 H _)))
      _ = _ := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
        rw [Nat.add_sub_cancel, pow_succ]; ring
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [← mul_sum, sum_add_distrib]
  gcongr
  have cV : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n := by simp; ring
  have s1 : ∀ u : Fin (2 * p), ∑ i ∈ univ.filter (fun i : Fin (2 * p) → Fin n ⊕ Fin n => ∀ u, i (π u) = i u), wt T m (i u) ≤ (2 * n) ^ h * (2 * m) / (2 * n) := by
    intro u
    have h2 := sum_index π u (wt T m)
    rw [cV, (mem_filter.mp hπ).2.1] at h2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq (by convert h2)) (mul_le_mul_of_nonneg_left (wt_sum H) (by positivity))
  have s2 := add_le_add (s1 u0) (s1 (μ u0))
  have e3 : (2 * (n : ℝ)) ^ h * (2 * m) / (2 * n) + (2 * n) ^ h * (2 * m) / (2 * n) = 4 * m * (2 * n) ^ h / (2 * n) := by ring
  rw [e3] at s2
  convert s2

theorem part_nrm' (H : Good T m A r) (l1 : 1 ≤ l) (lr : l * r < 1) (K : ℕ) (p h : ℕ) (hp : 1 ≤ p) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    a * (h : ℝ) ^ h ≤ (2 * p)! * (2 ^ (2 * p) * Real.exp h) ∧ b * (2 ^ p * p !) = (2 * p)! ∧
    nrm K l (part (B (blk T)) p h) ≤ ((2 * p)! : ℝ)⁻¹ * (a * (b * ((cst A r l / n) ^ p * (4 * m * (2 * n) ^ h / (2 * n))))) := by
  refine ⟨_, _, Nat.cast_nonneg _, Nat.cast_nonneg _, ?_, ?_, part_nrm H l1 lr K p h hp⟩
  · have := card_cycles (2 * p) h (fun π => ∀ a ∈ π.partition.parts, 3 ≤ a)
    convert this
  · have := card_matchings p
    convert this

/-- The arithmetic of the bound. -/
theorem arith {a b C n m : ℝ} {j h : ℕ} (hj : 1 ≤ j) (h1 : 1 ≤ h) (h2 : h ≤ 2 * j) (hC : 1 ≤ C) (hn : 0 < n) (hm : 0 ≤ m) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ha : a * (h : ℝ) ^ h ≤ (2 * (h + j))! * (2 ^ (2 * (h + j)) * Real.exp h)) (hb : b * (2 ^ (h + j) * (h + j)!) = (2 * (h + j))!) :
    ((2 * (h + j))! : ℝ)⁻¹ * (a * (b * ((C / n) ^ (h + j) * (4 * m * (2 * n) ^ h / (2 * n))))) ≤ m / n * (2 * (20736 * C ^ 3 * j / n) ^ j) := by
  have e3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hh : (0 : ℝ) < h := by exact_mod_cast h1
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hh2 : (h : ℝ) ≤ 2 * j := by exact_mod_cast h2
  have f0 : (0 : ℝ) < (2 * (h + j))! := by positivity
  -- the permutations
  have a1 : ((2 * (h + j))! : ℝ)⁻¹ * a ≤ 4 ^ (h + j) * 3 ^ h / (h : ℝ) ^ h := by
    rw [le_div_iff₀ (by positivity), mul_assoc, inv_mul_le_iff₀ f0]
    refine ha.trans ?_
    have : Real.exp h ≤ 3 ^ h := by
      rw [← mul_one (h : ℝ), Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le e3 _
    rw [pow_mul]
    gcongr; norm_num
  -- the matchings
  have b1 : b ≤ ((h : ℝ) + j) ^ (h + j) := by
    have h3 := Nat.factorial_mul_descFactorial (n := 2 * (h + j)) (k := h + j) (by omega)
    have h4 := Nat.descFactorial_le_pow (2 * (h + j)) (h + j)
    rw [show 2 * (h + j) - (h + j) = h + j by omega] at h3
    have h5 : ((2 * (h + j))! : ℝ) ≤ (h + j)! * (2 * ((h : ℝ) + j)) ^ (h + j) := by
      rw [← h3]; push_cast
      gcongr
      exact_mod_cast h4
    rw [← hb, mul_pow] at h5
    have p1 : (0 : ℝ) < 2 ^ (h + j) * (h + j)! := by positivity
    refine le_of_mul_le_mul_right (h5.trans (le_of_eq ?_)) p1
    ring
  have p2 : ((h : ℝ) + j) ^ (h + j) ≤ (h : ℝ) ^ h * (9 ^ j * j ^ j) := by
    rw [pow_add]
    have q1 : ((h : ℝ) + j) ^ h ≤ (h : ℝ) ^ h * 3 ^ j := by
      have : ((h : ℝ) + j) ≤ h * Real.exp (j / h) := by
        have := Real.add_one_le_exp ((j : ℝ) / h)
        calc (h : ℝ) + j = h * (j / h + 1) := by field_simp; ring
          _ ≤ _ := by gcongr
      calc _ ≤ (h * Real.exp (j / h)) ^ h := by gcongr
        _ = (h : ℝ) ^ h * Real.exp j := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp
        _ ≤ _ := by
          gcongr
          rw [← mul_one (j : ℝ), Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le e3 _
    have q2 : ((h : ℝ) + j) ^ j ≤ (3 * j) ^ j := by gcongr; linarith
    calc _ ≤ ((h : ℝ) ^ h * 3 ^ j) * (3 * j) ^ j := by gcongr
      _ = _ := by rw [mul_pow, show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]; ring
  have c1 : ((2 * (h + j))! : ℝ)⁻¹ * a * b ≤ 4 ^ (h + j) * 3 ^ h * (9 ^ j * j ^ j) := by
    calc _ ≤ 4 ^ (h + j) * 3 ^ h / (h : ℝ) ^ h * ((h : ℝ) ^ h * (9 ^ j * j ^ j)) := mul_le_mul a1 (b1.trans p2) b0 (by positivity)
      _ = _ := by field_simp
  have c2 : (C / n) ^ (h + j) * (4 * m * (2 * n) ^ h / (2 * n)) = m / n * (2 * (C ^ (h + j) * 2 ^ h) / n ^ j) := by
    rw [div_pow, mul_pow, pow_add n]; field_simp; ring
  have c3 : (4 : ℝ) ^ (h + j) * 3 ^ h * (C ^ (h + j) * 2 ^ h) ≤ (64 * 9 * (C ^ 3) * 4) ^ j := by
    have r1 : (4 : ℝ) ^ (h + j) ≤ 4 ^ (3 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
    have r2 : (3 : ℝ) ^ h ≤ 3 ^ (2 * j) := pow_le_pow_right₀ (by norm_num) h2
    have r3 : C ^ (h + j) ≤ C ^ (3 * j) := pow_le_pow_right₀ hC (by omega)
    have r4 : (2 : ℝ) ^ h ≤ 2 ^ (2 * j) := pow_le_pow_right₀ (by norm_num) h2
    calc _ ≤ (4 : ℝ) ^ (3 * j) * 3 ^ (2 * j) * (C ^ (3 * j) * 2 ^ (2 * j)) := by gcongr
      _ = _ := by rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; norm_num; ring
  calc _ = ((2 * (h + j))! : ℝ)⁻¹ * a * b * ((C / n) ^ (h + j) * (4 * m * (2 * n) ^ h / (2 * n))) := by ring
    _ ≤ 4 ^ (h + j) * 3 ^ h * (9 ^ j * j ^ j) * (m / n * (2 * (C ^ (h + j) * 2 ^ h) / n ^ j)) := by
        rw [c2]; gcongr
    _ = m / n * (2 * ((4 ^ (h + j) * 3 ^ h * (C ^ (h + j) * 2 ^ h)) * (9 ^ j * j ^ j) / n ^ j)) := by ring
    _ ≤ m / n * (2 * ((64 * 9 * (C ^ 3) * 4) ^ j * (9 ^ j * j ^ j) / n ^ j)) := by gcongr
    _ = _ := by rw [← mul_pow, ← mul_pow, ← div_pow]; congr 3; ring

/-- Display (excess). -/
theorem excess (H : Good T m A r) (l1 : 1 ≤ l) (lr : l * r < 1) (j : ℕ) (hj : 1 ≤ j) :
    Bd l (Rj (B (blk T)) j) (m / n * (82944 * cst A r l ^ 3 * j / n) ^ j) := by
  intro K
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have l0 : 0 ≤ l := by linarith
  have PR := pre H l1 lr K
  have C1 : 1 ≤ cst A r l := PR.C1
  have C0 : 0 < cst A r l := PR.C0
  rw [Rj, if_neg (by omega)]
  refine (nrm_sum l0 _ _).trans ?_
  have h1 : ∀ h ∈ Icc 1 (2 * j), nrm K l (part (B (blk T)) (h + j) h) ≤ m / n * (2 * (20736 * cst A r l ^ 3 * j / n) ^ j) := by
    intro h hh
    obtain ⟨h2, h3⟩ := mem_Icc.mp hh
    obtain ⟨a, b, a0, b0, ha, hb, hN⟩ := part_nrm' H l1 lr K (h + j) h (by omega)
    exact hN.trans (arith hj h2 h3 C1 hn (Nat.cast_nonneg m) a0 b0 ha hb)
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have h4 : ((2 * j : ℕ) : ℝ) * 2 ≤ 4 ^ j := by
    have : ∀ j : ℕ, 1 ≤ j → 2 * j * 2 ≤ 4 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j hj ih => rw [pow_succ]; omega
    exact_mod_cast this j hj
  calc _ = m / n * (((2 * j : ℕ) : ℝ) * 2 * (20736 * cst A r l ^ 3 * j / n) ^ j) := by ring
    _ ≤ m / n * (4 ^ j * (20736 * cst A r l ^ 3 * j / n) ^ j) := by gcongr
    _ = _ := by rw [← mul_pow]; congr 2; ring

end DiagonalOrders
