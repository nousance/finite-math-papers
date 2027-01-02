module

public import Review.DiagonalFormalProof.Rule
public import Review.DiagonalExpansionProof.Divide
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # The number of permutations and matchings in the rule -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalOrders
open Finset DiagonalExpansion DiagonalFormal
open scoped Nat Classical

/-- 2^p p! perfect matchings of 2p ends make (2p)!. -/
theorem Hf_one {ι : Type*} [Fintype ι] [LinearOrder ι] (p : ℕ) : ∀ s : Finset ι, #s = 2 * p → Hf (fun _ _ => (1 : ℝ)) s * (2 ^ p * p !) = (2 * p)! := by
  induction p with
  | zero => intro s hs; rw [card_eq_zero.mp hs, Hf_empty]; simp
  | succ p ih =>
    intro s hs
    obtain ⟨a, ha⟩ : s.Nonempty := card_pos.mp (by omega)
    have h1 : ∀ c ∈ s.erase a, (1 : ℝ) * Hf (fun _ _ => (1 : ℝ)) ((s.erase a).erase c) * (2 ^ p * p !) = (2 * p)! := by
      intro c hc
      rw [one_mul]; exact ih _ (by rw [card_erase_of_mem hc, card_erase_of_mem ha]; omega)
    have h2 : (∑ c ∈ s.erase a, (1 : ℝ) * Hf (fun _ _ => (1 : ℝ)) ((s.erase a).erase c)) * (2 ^ p * p !) = (2 * p + 1 : ℕ) * (2 * p)! := by
      rw [sum_mul, sum_congr rfl h1, sum_const, card_erase_of_mem ha, hs, nsmul_eq_mul]; congr 2
    rw [Hf_rec _ (fun _ _ => rfl) s a ha, show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Nat.factorial_succ (2 * p + 1), Nat.factorial_succ (2 * p),
      Nat.factorial_succ p, pow_succ]
    push_cast at h2 ⊢
    calc _ = (∑ c ∈ s.erase a, (1 : ℝ) * Hf (fun _ _ => (1 : ℝ)) ((s.erase a).erase c)) * (2 ^ p * p !) * (2 * (p + 1)) := by ring
      _ = _ := by rw [h2]; ring

theorem card_matchings (p : ℕ) : (#(univ.filter (fun μ : Equiv.Perm (Fin (2 * p)) => ∀ u, μ u ≠ u ∧ μ (μ u) = u)) : ℝ) * (2 ^ p * p !) = (2 * p)! := by
  rw [← Hf_one p (univ : Finset (Fin (2 * p))) (by simp), PM_univ, Hf]; simp

theorem prod_const_map (y : ℝ) (m : Multiset ℕ) : (m.map fun _ => y).prod = y ^ (Multiset.card m) := by simp

theorem nrm_Ek (y : ℝ) (hy : 0 ≤ y) (K k : ℕ) (hk : 1 ≤ k) : nrm K (1 / 2) (Ek (fun _ => y) k) ≤ Real.exp (y * (1 / 2) ^ k) := by
  have h1 : nrm K (1 / 2) (Ek (fun _ => y) k) ≤ ∑ b ∈ range (K + 1), (y * (1 / 2) ^ k) ^ b / b ! := by
    rw [nrm, ← sum_filter_add_sum_filter_not (range (K + 1)) (fun s => k ∣ s),
      sum_eq_zero (s := (range (K + 1)).filter (fun s => ¬ k ∣ s)) (fun s hs => by rw [coeff_Ek, if_neg (mem_filter.mp hs).2]; simp), add_zero]
    calc _ = ∑ b ∈ ((range (K + 1)).filter (fun s => k ∣ s)).image (fun s => s / k), |PowerSeries.coeff (k * b) (Ek (fun _ => y) k)| * (1 / 2) ^ (k * b) := by
          rw [sum_image]
          · refine sum_congr rfl fun s hs => ?_
            rw [Nat.mul_div_cancel' (mem_filter.mp hs).2]
          · intro s hs t ht h
            have h1 := (mem_filter.mp hs).2; have h2 := (mem_filter.mp ht).2
            rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, show s / k = t / k from h]
      _ ≤ ∑ b ∈ range (K + 1), |PowerSeries.coeff (k * b) (Ek (fun _ => y) k)| * (1 / 2) ^ (k * b) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro b hb
          obtain ⟨s, hs, rfl⟩ := mem_image.mp hb
          have := mem_range.mp (mem_filter.mp hs).1
          exact mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) this)
      _ ≤ _ := by
          refine sum_le_sum fun b _ => ?_
          rw [coeff_Ek_mul _ _ _ hk, smul_eq_mul, abs_of_nonneg (by positivity), mul_pow, ← pow_mul]
          have h3 : (((k ^ b * b ! : ℕ) : ℝ))⁻¹ ≤ (b ! : ℝ)⁻¹ := by
            apply inv_anti₀ (by positivity)
            have : b ! ≤ k ^ b * b ! := Nat.le_mul_of_pos_left _ (by positivity)
            exact_mod_cast this
          calc _ ≤ (b ! : ℝ)⁻¹ * y ^ b * (1 / 2) ^ (k * b) := by gcongr
            _ = _ := by ring
  exact h1.trans (Real.sum_le_exp_of_nonneg (by positivity) _)

theorem nrm_Psi_top (y : ℝ) (K : ℕ) : nrm K (1 / 2) (Psi (fun _ => y) (K + 1)) = 1 := by
  rw [nrm, sum_eq_single_of_mem 0 (by simp)]
  · rw [coeff_Psi]
    have : Ms (K + 1) 0 = {0} := by
      ext m; rw [mem_Ms (by omega), mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
        have h3 := Multiset.le_sum_of_mem ha
        have := h2 a ha; omega
      · rintro rfl; simp
    rw [this]; simp [cf]
  · intro s hs h0
    rw [coeff_Psi, sum_eq_zero]
    · simp
    · intro m hm
      obtain ⟨h1, h2⟩ := (mem_Ms (by omega) m).mp hm
      exfalso
      have hm0 : m ≠ 0 := by rintro rfl; simp at h1; omega
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm0
      have h3 := Multiset.le_sum_of_mem ha
      have := h2 a ha; have := mem_range.mp hs; omega

theorem nrm_Psi (y : ℝ) (hy : 0 ≤ y) (K : ℕ) : nrm K (1 / 2) (Psi (fun _ => y) 1) ≤ Real.exp y := by
  have h : ∀ M : ℕ, nrm K (1 / 2) (Psi (fun _ => y) 1) ≤ Real.exp (y * (1 - (1 / 2) ^ M)) * nrm K (1 / 2) (Psi (fun _ => y) (M + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      refine ih.trans ?_
      have h1 : nrm K (1 / 2) (Psi (fun _ => y) (M + 1)) ≤ Real.exp (y * (1 / 2) ^ (M + 1)) * nrm K (1 / 2) (Psi (fun _ => y) (M + 1 + 1)) := by
        rw [Psi_step _ (M + 1) (by omega)]
        exact (nrm_mul (by norm_num) _ _).trans (mul_le_mul_of_nonneg_right (nrm_Ek y hy K _ (by omega)) (nrm_nonneg (by norm_num) _))
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; rw [pow_succ]; ring
  have h2 := h K
  rw [nrm_Psi_top, mul_one] at h2
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  have : 0 ≤ y * (1 / 2) ^ K := by positivity
  linarith

/-- The number of permutations of N labels with h cycles. -/
theorem card_cycles (N h : ℕ) (P : Equiv.Perm (Fin N) → Prop) :
    (#(univ.filter fun π : Equiv.Perm (Fin N) => π.partition.parts.card = h ∧ P π) : ℝ) * (h : ℝ) ^ h ≤ N ! * (2 ^ N * Real.exp h) := by
  have h1 := sum_perms (A := ℝ) N (fun m => (m.map fun _ => (h : ℝ)).prod)
  have h2 : ∑ m ∈ Ms 1 N, cf m • (m.map fun _ => (h : ℝ)).prod ≤ 2 ^ N * Real.exp h := by
    have h3 := nrm_Psi h (by positivity) N
    have h4 : |PowerSeries.coeff N (Psi (fun _ => (h : ℝ)) 1)| * (1 / 2) ^ N ≤ nrm N (1 / 2) (Psi (fun _ => (h : ℝ)) 1) :=
      single_le_sum (f := fun k => |PowerSeries.coeff k (Psi (fun _ => (h : ℝ)) 1)| * (1 / 2) ^ k) (fun _ _ => by positivity) (mem_range.mpr (by omega))
    rw [← coeff_Psi (fun _ => (h : ℝ)) 1 N]
    refine (le_abs_self _).trans ?_
    have h5 := h4.trans h3
    have h6 : (1 / 2 : ℝ) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
    calc _ = |PowerSeries.coeff N (Psi (fun _ => (h : ℝ)) 1)| * (1 / 2) ^ N * 2 ^ N := by rw [mul_assoc, h6, mul_one]
      _ ≤ Real.exp h * 2 ^ N := by gcongr
      _ = _ := mul_comm _ _
  calc _ = ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π.partition.parts.card = h ∧ P π), (π.partition.parts.map fun _ => (h : ℝ)).prod := by
        rw [sum_congr rfl fun π hπ => by rw [prod_const_map, (mem_filter.mp hπ).2.1], sum_const, nsmul_eq_mul]
    _ ≤ ∑ π : Equiv.Perm (Fin N), (π.partition.parts.map fun _ => (h : ℝ)).prod :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun π _ _ => by rw [prod_const_map]; positivity)
    _ ≤ _ := by rw [h1, smul_eq_mul]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The mean of a function of one index. -/
theorem sum_index {V : Type*} [Fintype V] {N : ℕ} (π : Equiv.Perm (Fin N)) (u : Fin N) (f : V → ℝ) :
    (∑ i ∈ univ.filter (fun i : Fin N → V => ∀ u, i (π u) = i u), f (i u)) * Fintype.card V =
      (Fintype.card V : ℝ) ^ (Multiset.card π.partition.parts) * ∑ v, f v := by
  set I := univ.filter (fun i : Fin N → V => ∀ u, i (π u) = i u) with hI
  have h1 : ∀ v v' : V, #(I.filter fun i => i u = v) = #(I.filter fun i => i u = v') := by
    intro v v'
    refine card_bij' (fun i _ => Equiv.swap v v' ∘ i) (fun i _ => Equiv.swap v v' ∘ i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [hI, mem_filter, mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact ⟨fun w => by rw [hi.1], by rw [hi.2, Equiv.swap_apply_left]⟩
    · intro i hi
      simp only [hI, mem_filter, mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact ⟨fun w => by rw [hi.1], by rw [hi.2, Equiv.swap_apply_right]⟩
    · intro i _; funext w; simp
    · intro i _; funext w; simp
  have h2 : (#I : ℝ) = (Fintype.card V : ℝ) ^ (Multiset.card π.partition.parts) := by
    have h3 := sum_cyc (fun _ : V => (1 : ℝ)) π
    simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h3
    rw [hI, h3]
    have : pw (fun _ : V => (1 : ℝ)) = fun _ => (Fintype.card V : ℝ) := by funext r; simp [pw]
    rw [this, prod_const_map]
  have h4 : ∀ v, (#(I.filter fun i => i u = v) : ℝ) * Fintype.card V = #I := by
    intro v
    rw [card_eq_sum_card_fiberwise (s := I) (f := fun i => i u) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _)), sum_congr rfl fun v' _ => h1 v' v, sum_const, smul_eq_mul, card_univ]
    push_cast; ring
  rw [← sum_fiberwise I (fun i => i u), sum_mul, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, nsmul_eq_mul, ← h2, ← h4 v]; ring

end DiagonalOrders
