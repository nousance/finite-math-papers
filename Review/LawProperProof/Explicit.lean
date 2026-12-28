module

public import Review.LawProperProof.Uniform

/-! The expected number of patterns as an explicit sum over the number of zero
rows and the numbers of blocks of each size, and its lower bound. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Finset JSS.Moving
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {a : ι → F} {w : ι → ℝ}

theorem total_explicit (K k m : ℕ) (hkK : k ≤ K) (Z : ℝ) (W : ℕ → ℝ) :
    Count.total (blockSize K) (blockLoss K) (blockWeight K Z W) m k =
      ∑ z ∈ range (k+1), ∑ l ∈ Fintype.piFinset (fun _ : Fin K => range (k+1)),
        if z + ∑ j, (j.val+1) * l j = k then
          (m.descFactorial (z + ∑ j, (j.val+2) * l j) : ℝ) /
            (z.factorial * ∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) *
            Z ^ z * ∏ j, W (j.val+1) ^ l j
        else 0 := by
  unfold Count.total Count.coeffs
  rw [sum_filter,← sum_product']
  let inst : DecidableEq (Option (Fin K)) := fun x y => Classical.propDecidable (x = y)
  refine sum_bij' (fun c _ => (c none,fun j => c (some j))) (fun p _ => fun u => u.elim p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [Fintype.mem_piFinset] at hc
    exact mem_product.mpr ⟨hc none,Fintype.mem_piFinset.mpr fun j => hc (some j)⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    rw [Fintype.mem_piFinset] at h2 ⊢
    rintro (_|j)
    · exact h1
    · exact h2 j
  · intro c _
    funext u
    cases u <;> rfl
  · intro p _
    rfl
  · intro c _
    simp only [Fintype.sum_option,blockLoss,Option.elim,one_mul]
    split
    · unfold Count.term
      simp only [Fintype.sum_option,Fintype.prod_option,blockSize,blockWeight,Option.elim,one_mul,
        Nat.factorial_one,Nat.cast_one,div_one]
      simp_rw [div_pow,div_div]
      rw [prod_div_distrib]
      ring
    · rfl

theorem expected_explicit (a : ι → F) (w : ι → ℝ) (k m n : ℕ) :
    expected a w k m n = ∑ z ∈ range (k+1), ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
        if z + ∑ j, (j.val+1) * l j = k then
          (m.descFactorial (z + ∑ j, (j.val+2) * l j) : ℝ) /
            (z.factorial * ∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) *
            (atom a w 0 ^ n) ^ z * ∏ j, blockSum a w n (j.val+1) ^ l j
        else 0 := total_explicit k k m le_rfl _ _

theorem atom_nonneg (hw : ∀ i, 0 ≤ w i) (y : F) : 0 ≤ atom a w y :=
  sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl

theorem pattern_nonneg (hw : ∀ i, 0 ≤ w i) {j : ℕ} (g : Fin j → ratios a) : 0 ≤ pattern a w g :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (prod_nonneg fun _ _ => atom_nonneg hw _)

theorem blockSum_nonneg (hw : ∀ i, 0 ≤ w i) (n j : ℕ) : 0 ≤ blockSum a w n j :=
  sum_nonneg fun g _ => pow_nonneg (pattern_nonneg hw g) n

theorem atom_letter (ha : Function.Injective a) (i : ι) : atom a w (a i) = w i := by
  unfold atom
  simp [ha.eq_iff]

theorem term_nonneg {K : ℕ} {Z : ℝ} {W : ℕ → ℝ} (hZ : 0 ≤ Z) (hW : ∀ j, 0 ≤ W j) (m : ℕ)
    (c : Option (Fin K) → ℕ) : 0 ≤ Count.term (blockSize K) (blockWeight K Z W) m c := by
  unfold Count.term
  refine mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun u _ => ?_)
  have : 0 ≤ blockWeight K Z W u := by
    rcases u with _ | j
    · exact hZ
    · exact hW _
  positivity

theorem expected_lower (ha : Function.Injective a) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : k < m) (n : ℕ) :
    max (atom a w 0 ^ k) (∑ i, w i ^ (k+1)) ^ n ≤ expected a w k m n := by
  have hd : ∀ u, 1 ≤ blockLoss k u := by rintro (_|j) <;> simp [blockLoss]
  have hterm (c : Option (Fin k) → ℕ) (hc : ∑ u, blockLoss k u * c u = k) :
      Count.term (blockSize k) (blockWeight k (atom a w 0 ^ n) (blockSum a w n)) m c ≤
        expected a w k m n :=
    single_le_sum (fun c _ => term_nonneg (pow_nonneg (atom_nonneg hw 0) n)
      (fun j => blockSum_nonneg hw n j) m c) ((Count.mem_coeffs hd).mpr hc)
  have zero : (atom a w 0 ^ k) ^ n ≤ expected a w k m n := by
    refine le_trans ?_ (hterm (fun u => u.elim k (fun _ => 0)) (by
      simp [Fintype.sum_option,blockLoss]))
    unfold Count.term
    simp only [Fintype.sum_option,Fintype.prod_option,blockSize,blockWeight,Option.elim,one_mul,
      Nat.factorial_one,Nat.cast_one,div_one,mul_zero,sum_const_zero,add_zero,pow_zero,
      Nat.factorial_zero,prod_const_one,mul_one]
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    have h1 : (1:ℝ) ≤ m.choose k := by exact_mod_cast Nat.choose_pos hm.le
    have h2 : (0:ℝ) < k.factorial := by positivity
    have h3 : 0 ≤ (atom a w 0 ^ n) ^ k := pow_nonneg (pow_nonneg (atom_nonneg hw 0) n) k
    rw [show (k.factorial:ℝ) * m.choose k * ((atom a w 0 ^ n) ^ k / k.factorial) =
      m.choose k * (atom a w 0 ^ n) ^ k by field_simp,← pow_mul,← pow_mul,Nat.mul_comm k n]
    rw [← pow_mul] at h3
    exact le_mul_of_one_le_left h3 h1
  have block (hne : ∃ x, a x ≠ 0) : (∑ i, w i ^ (k+1)) ^ n ≤ expected a w k m n := by
    let j₀ : Fin k := ⟨k-1,by omega⟩
    refine le_trans ?_ (hterm (fun u => u.elim 0 (fun j => if j = j₀ then 1 else 0)) (by
      simp [Fintype.sum_option,blockLoss,j₀]
      omega))
    unfold Count.term
    have hsize : (∑ u, blockSize k u * u.elim 0 (fun j => if j = j₀ then 1 else 0)) = k+1 := by
      simp [Fintype.sum_option,blockSize,j₀]
      omega
    rw [hsize]
    have hprod : (∏ u, (blockWeight k (atom a w 0 ^ n) (blockSum a w n) u / (blockSize k u).factorial) ^
        (u.elim 0 (fun j => if j = j₀ then 1 else 0) : ℕ) /
        ((u.elim 0 (fun j => if j = j₀ then 1 else 0) : ℕ).factorial : ℝ)) =
        blockSum a w n k / (k+1).factorial := by
      rw [Fintype.prod_option]
      simp only [Option.elim,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
      rw [prod_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
      have e1 : j₀.val + 1 = k := by simp only [j₀]; omega
      have e2 : j₀.val + 2 = k + 1 := by omega
      simp [blockWeight,blockSize,e1,e2]
    rw [hprod,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    have h1 : (1:ℝ) ≤ m.choose (k+1) := by exact_mod_cast Nat.choose_pos hm
    have h2 : (0:ℝ) < (k+1).factorial := by positivity
    rw [show ((k+1).factorial:ℝ) * m.choose (k+1) * (blockSum a w n k / (k+1).factorial) =
      m.choose (k+1) * blockSum a w n k by field_simp]
    refine le_trans ?_ (le_mul_of_one_le_left (blockSum_nonneg hw n k) h1)
    obtain ⟨x,hx⟩ := hne
    let one : ratios a := ⟨1,mem_ratios.mpr ⟨x,x,hx,hx,div_self hx⟩⟩
    have hone : pattern a w (fun _ : Fin k => one) = ∑ i, w i ^ (k+1) := by
      unfold pattern
      apply sum_congr rfl
      intro i _
      simp only [one,one_mul,atom_letter ha,prod_const,card_univ,Fintype.card_fin]
      ring
    rw [← hone]
    exact single_le_sum (f := fun g : Fin k → ratios a => pattern a w g ^ n)
      (fun g _ => pow_nonneg (pattern_nonneg hw g) n) (mem_univ _)
  by_cases hne : ∃ x, a x ≠ 0
  · rcases le_total (atom a w 0 ^ k) (∑ i, w i ^ (k+1)) with h | h
    · rw [max_eq_right h]; exact block hne
    · rw [max_eq_left h]; exact zero
  · push Not at hne
    have h0 : atom a w 0 = 1 := by simp [atom,hne,hs]
    have h1 : ∑ i, w i ^ (k+1) ≤ 1 := by
      rw [← hs]
      apply sum_le_sum
      intro i _
      have : w i ≤ 1 := by
        rw [← hs]
        exact single_le_sum (fun j _ => hw j) (mem_univ i)
      exact pow_le_of_le_one (hw i) this (by omega)
    rw [max_eq_left (by rw [h0,one_pow]; exact h1)]
    exact zero

end JSS.Proper
