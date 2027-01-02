module

public import Review.SquaresSharpProof.AtomRate

@[expose] public section

/-! # Primes above e^A have no class of l^20 positions -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt
open scoped Classical

/-- The least size of a class. -/
def r0 (n : ℕ) : ℕ := ⌈Real.log n ^ 20⌉₊

lemma sharp_numbers {n r : ℕ} {l A : ℝ} (n0 : 0 < n) (hl : l = Real.log n) (l0 : 1000 ≤ l) (hA : A = n / l ^ 10) (ln : 10 * l ^ 100 ≤ n) (h1 : l ^ 20 ≤ r) (rn : r ≤ n) (r2 : 2 ≤ r) :
    Real.exp (n * l + 2 * n) * (((n ^ (n - r)) * (n ^ (n - r) * n) : ℕ) * ((n.factorial : ℝ) ^ 2 * (2 * Real.exp (-A)) ^ (n - (n - r + 1)))) ≤ Real.exp (-(4 / 5 * n)) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have l1 : 1 ≤ l := by linarith
  have np : ∀ k : ℕ, (n : ℝ) ^ k = Real.exp (k * l) := by intro k; rw [Real.exp_nat_mul, hl, Real.exp_log nr]
  have A10 : 10 ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    have : l ^ 10 ≤ l ^ 100 := pow_le_pow_right₀ l1 (by norm_num)
    linarith
  have e1 : ((n ^ (n - r)) * (n ^ (n - r) * n) : ℕ) ≤ n ^ (2 * n) := by
    calc _ = n ^ (2 * (n - r) + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right n0 (by omega)
  have e1' : (((n ^ (n - r)) * (n ^ (n - r) * n) : ℕ) : ℝ) ≤ Real.exp ((2 * n : ℕ) * l) := by
    rw [← np]; exact_mod_cast e1
  have e2 : (n.factorial : ℝ) ^ 2 ≤ Real.exp ((2 * n : ℕ) * l) := by
    rw [← np]
    calc (n.factorial : ℝ) ^ 2 ≤ ((n : ℝ) ^ n) ^ 2 := by gcongr; exact_mod_cast Nat.factorial_le_pow n
      _ = _ := by ring
  have e3 : 2 * Real.exp (-A) ≤ Real.exp (1 - A) := by
    rw [sub_eq_add_neg, Real.exp_add]; gcongr; linarith [Real.exp_one_gt_d9]
  rw [show n - (n - r + 1) = r - 1 by omega]
  calc _ ≤ Real.exp (n * l + 2 * n) * (Real.exp ((2 * n : ℕ) * l) * (Real.exp ((2 * n : ℕ) * l) * Real.exp (1 - A) ^ (r - 1))) := by gcongr
    _ = Real.exp (n * l + 2 * n + ((2 * n : ℕ) * l + ((2 * n : ℕ) * l + (r - 1 : ℕ) * (1 - A)))) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
        have r2' : (2 : ℝ) ≤ r := by exact_mod_cast r2
        have a3 : l ^ 20 / 2 * (A / 2) ≤ (r - 1) * (A - 1) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have a5 : l ^ 20 / 2 * (A / 2) = n * (l ^ 10 / 4) := by rw [hA]; field_simp; ring
        have a4 : (n : ℝ) * (10 * l) ≤ n * (l ^ 10 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ nr.le
          have : l ^ 2 ≤ l ^ 10 := pow_le_pow_right₀ l1 (by norm_num)
          nlinarith
        nlinarith

theorem class_sharp {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ ∃ P : ℕ, P.Prime ∧ Real.exp (AA n) < P ∧
    ∃ c : ℤ, r0 n ≤ #{i | (P : ℤ) ∣ u i - c} := by
  obtain ⟨n₁, H1⟩ := ratio hη
  obtain ⟨n₂, H2⟩ := sizes 1000 (by norm_num)
  let β : ℕ → ℝ := fun n => 2 * Real.exp (-(AA n))
  let R : ℕ → ℕ := r0
  have facts : ∀ n : ℕ, n₂ ≤ n → 1 ≤ n → 1000 ≤ Real.log n ∧ 10 * Real.log n ^ 100 ≤ n ∧ R n ≤ n ∧ 2 ≤ R n := by
    intro n hn n1
    obtain ⟨a1, -, a2, -⟩ := H2 n hn
    have l1 : 1 ≤ Real.log n := by linarith
    have p1 : 1 ≤ Real.log n ^ 100 := one_le_pow₀ l1
    have p2 : Real.log n ^ 20 ≤ Real.log n ^ 100 := pow_le_pow_right₀ l1 (by norm_num)
    have p3 : Real.log n ≤ Real.log n ^ 20 := le_self_pow₀ l1 (by norm_num)
    refine ⟨a1, by linarith, Nat.ceil_le.2 (by linarith), ?_⟩
    have : 1 < R n := Nat.lt_ceil.2 (by push_cast; linarith)
    omega
  have A0 : ∀ n, n₂ ≤ n → 1 ≤ n → 10 ≤ AA n := by
    intro n hn n1
    obtain ⟨a1, a2, -, -⟩ := facts n hn n1
    unfold AA
    have l1 : 1 ≤ Real.log n := by linarith
    rw [le_div_iff₀ (by positivity)]
    have : Real.log n ^ 10 ≤ Real.log n ^ 100 := pow_le_pow_right₀ l1 (by norm_num)
    linarith
  have cnt : Negl η fun n _ _ X => ∃ z : (Fin (n - R n) → Fin n) × (Fin (n - R n) → Fin n) × Fin n, Cls (η / 8) (β n) z.1 z.2.1 z.2.2 (SquaresLn.tr X) := by
    refine negl_count _ (max n₁ (max n₂ 1)) fun n hn p p1 p2 a ha => ?_
    obtain ⟨l1, hL, rn, r2⟩ := facts n (by omega) (by omega)
    have A1 := A0 n (by omega) (by omega)
    refine (H1 n (by omega) p p1 p2 a ha fun c => ∃ z : (Fin (n - R n) → Fin n) × (Fin (n - R n) → Fin n) × Fin n, Cls (η / 8) (β n) z.1 z.2.1 z.2.2 c).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (sharp_numbers (by omega) rfl l1 rfl hL (Nat.le_ceil _) rn r2)
    have β1 : β n ≤ 1 := by
      have : Real.exp (-(AA n)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
      show 2 * Real.exp (-(AA n)) ≤ 1
      linarith
    refine (pay_exists (by linarith) (by linarith) a univ _ (fun z c => Cls (η / 8) (β n) z.1 z.2.1 z.2.2 c) fun c ⟨z, hz⟩ => ⟨z, mem_univ _, hz⟩).trans ?_
    refine (sum_le_sum fun z _ => class_one (by omega) z.1 z.2.1 z.2.2 hη hη1 p1 p2 (by positivity) β1).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, card_univ]
    congr 2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rfl
  refine negl_mono (negl_or (atom_rare hη hη1) cnt) (max n₂ 1) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨u, hu, P, hP, big, c, hc⟩ := hE
  obtain ⟨l1, hL, rn, r2⟩ := facts n (by omega) (by omega)
  have A1 := A0 n (by omega) (by omega)
  haveI : NeZero P := ⟨hP.ne_zero⟩
  by_cases hv : 2 / (P : ℝ) < T (η / 8) (fun i => (u i : ZMod P)) ∧ Real.exp (-(2 * AA n)) < T (η / 8) (fun i => (u i : ZMod P))
  · exact Or.inl ⟨u, hu, P, inferInstance, hv⟩
  right
  have hT : T (η / 8) (fun i => (u i : ZMod P)) ≤ β n := by
    by_contra h
    apply hv
    have h := not_le.1 h
    refine ⟨lt_of_le_of_lt ?_ h, lt_of_le_of_lt ?_ h⟩
    · show 2 / (P : ℝ) ≤ 2 * Real.exp (-(AA n))
      rw [Real.exp_neg, div_eq_mul_inv]; gcongr
    · show _ ≤ 2 * Real.exp (-(AA n))
      have : Real.exp (-(2 * AA n)) ≤ Real.exp (-(AA n)) := Real.exp_le_exp.2 (by linarith)
      linarith [Real.exp_pos (-(AA n))]
  obtain ⟨ρ, f, h⟩ := class_event hP ha reg core hu c r2 rn (hc.trans (le_of_eq (by congr!))) ⟨0, by omega⟩ hT
  exact ⟨(ρ, f, ⟨0, by omega⟩), h⟩

end SquaresSh
