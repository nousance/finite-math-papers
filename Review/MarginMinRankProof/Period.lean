module

public import Review.MarginMinRankProof.Hadamard
public import Review.MarginEntropyProof.Pivot
public import Review.MarginLowRankProof.Answer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The denominator of the density and the least rank -/

noncomputable section
namespace MarginMinRank
open Finset Matrix Module MarginLowRank MarginLowRank.Answer
open scoped Classical

/-- r rows that span all rows. -/
lemma spanning_rows {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : A.rank = r) :
    ∃ ρ : Fin r → Fin m, ∀ i, A i ∈ Submodule.span ℝ (Set.range fun k => A (ρ k)) := by
  obtain ⟨I, -, h1, -, h2⟩ := MarginEntropy.extend_rows A (Finset.subset_univ (∅ : Finset (Fin m))) (fun i hi => absurd (mem_univ i) hi)
  let e : Fin r ≃ I := (I.equivFinOfCardEq (h1.trans h)).symm
  refine ⟨fun k => e k, fun i => ?_⟩
  have : (Set.range fun k => A (e k : Fin m)) = A '' (I : Set (Fin m)) := by
    ext x; constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, (e k).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨e.symm ⟨i, hi⟩, by simp⟩
  rw [this]; exact h2 i

/-- The sum of the entries of the inverse pivot square. -/
lemma pivot_sum {m n r a c : ℕ} (hm : 0 < m) (a0 : 0 < a) {Y : Table m n} (reg : Reg a c Y) (h : (real Y).rank = r) :
    ∃ (ρ : Fin r → Fin m) (γ : Fin r → Fin n), IsUnit ((real Y).submatrix ρ γ) ∧
      (m : ℝ) = c * ∑ i, ∑ j, ((real Y).submatrix ρ γ)⁻¹ i j := by
  obtain ⟨ρ, hρ⟩ := spanning_rows (real Y) h
  obtain ⟨γ, hγ⟩ := spanning_rows (real Y)ᵀ ((rank_transpose _).trans h)
  obtain ⟨u, id'⟩ := MarginEntropy.pivot_identity (real Y) ρ γ h hρ hγ
  refine ⟨ρ, γ, u, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ((real Y).submatrix ρ γ)⁻¹ := ⟨_, rfl⟩
  rw [← hT] at id' ⊢
  have rows : ∀ i, ∑ j, real Y i j = a := by
    intro i; simp only [real_entry]; exact_mod_cast reg.1 i
  have cols : ∀ j, ∑ i, real Y i j = c := by
    intro j; simp only [real_entry]; exact_mod_cast reg.2 j
  have tot : ∑ i, ∑ j, real Y i j = m * a := by simp only [rows]; simp
  have tot2 : ∑ i, ∑ j, real Y i j = c * a * ∑ x, ∑ y, T x y := by
    have e : ∀ i j, real Y i j = ∑ y, ∑ x, real Y i (γ x) * T x y * real Y (ρ y) j := by
      intro i j
      refine (congrFun (congrFun id' i) j).trans ?_
      rw [Matrix.mul_apply]
      apply sum_congr rfl; intro y _
      rw [Matrix.mul_apply, sum_mul]
      rfl
    calc _ = ∑ i, ∑ j, ∑ y, ∑ x, real Y i (γ x) * T x y * real Y (ρ y) j := by simp only [← e]
      _ = ∑ y, ∑ x, (∑ i, real Y i (γ x)) * T x y * ∑ j, real Y (ρ y) j := by
          have s1 : ∀ i, ∑ j, ∑ y, ∑ x, real Y i (γ x) * T x y * real Y (ρ y) j =
              ∑ y, ∑ x, real Y i (γ x) * T x y * ∑ j, real Y (ρ y) j := by
            intro i
            rw [sum_comm]; apply sum_congr rfl; intro y _
            rw [sum_comm]; apply sum_congr rfl; intro x _
            rw [mul_sum]
          simp only [s1]
          rw [sum_comm]; apply sum_congr rfl; intro y _
          rw [sum_comm]; apply sum_congr rfl; intro x _
          rw [sum_mul, sum_mul]
      _ = _ := by
          simp only [rows, cols]
          rw [sum_comm, mul_sum]; apply sum_congr rfl; intro x _
          rw [mul_sum]; apply sum_congr rfl; intro y _; ring
  have a0' : (0 : ℝ) < a := by exact_mod_cast a0
  apply mul_right_cancel₀ a0'.ne'
  rw [← tot, tot2]; ring

/-- Corollary 12.2, second inequality. -/
theorem denominator {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {m n a c s b : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hb : 0 < b)
    (cop : s.Coprime b) (hp : p = s / b) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) :
    (b : ℝ) ≤ 2 ^ (1 - (minRank m n a c : ℝ)) * √(minRank m n a c) *
      ((minRank m n a c : ℝ) + 1) ^ ((minRank m n a c : ℝ) / 2) := by
  have ne : {r | ∃ Y : Fin m → Fin n → Bool, Regular a c Y ∧
      (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank = r}.Nonempty := by
    obtain ⟨Y, h, -⟩ := exists_few (η := min p (1 - p)) (lt_min p0 (by linarith))
      (by rcases le_total p (1 / 2) with h | h
          · exact (min_le_left _ _).trans h
          · exact (min_le_right _ _).trans (by linarith)) (min_le_left _ _) (by linarith [min_le_right p (1 - p)]) (m := m) hn ha hc
    exact ⟨_, Y, (reg_same _ _ _).2 h, rfl⟩
  obtain ⟨Y, reg', hr⟩ := Nat.sInf_mem ne
  have reg := (reg_same _ _ _).1 reg'
  change (real Y).rank = minRank m n a c at hr
  obtain ⟨r, hrr⟩ : ∃ r, r = minRank m n a c := ⟨_, rfl⟩
  rw [← hrr] at hr ⊢
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have a0 : 0 < a := by
    have : (0 : ℝ) < a := by rw [ha]; positivity
    exact_mod_cast this
  have br : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨ρ, γ, u, sum⟩ := pivot_sum hm a0 reg hr
  obtain ⟨U, hU⟩ : ∃ U, U = (real Y).submatrix ρ γ := ⟨_, rfl⟩
  rw [← hU] at u sum
  have ent : ∀ i j, U i j = 0 ∨ U i j = 1 := by
    intro i j; rw [hU]; simp only [submatrix_apply, real, of_apply]; split_ifs <;> simp
  have det := border_det U u
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ∑ j, U⁻¹ i j := ⟨_, rfl⟩
  rw [← hS] at sum det
  have sS : (s : ℝ) * S = b := by
    have : p * S = 1 := by
      apply mul_left_cancel₀ mr.ne'
      rw [hc] at sum; linarith
    rw [hp] at this; field_simp at this; exact this
  -- integers
  let Uz : Matrix (Fin r) (Fin r) ℤ := of fun i j => if Y (ρ i) (γ j) then 1 else 0
  have Ue : U = Uz.map (Int.cast : ℤ → ℝ) := by
    rw [hU]; ext i j; simp only [submatrix_apply, real, of_apply, map_apply, Uz]; split_ifs <;> simp
  have d1 : U.det = (Uz.det : ℤ) := by rw [Ue]; exact (Int.cast_det Uz).symm
  have d2 : (border U).det = ((border Uz).det : ℤ) := by
    rw [Int.cast_det]; congr 1
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [border, Ue]
  have key : (s : ℤ) * (border Uz).det = -(Uz.det * b) := by
    have : (s : ℝ) * ((border Uz).det : ℤ) = -(((Uz.det : ℤ) : ℝ) * b) := by
      rw [← d2, ← d1, det, ← sS]; ring
    exact_mod_cast this
  have dvd : (b : ℤ) ∣ (border Uz).det := by
    have : (b : ℤ) ∣ s * (border Uz).det := ⟨-Uz.det, by rw [key]; ring⟩
    exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa using cop.symm)).dvd_of_dvd_mul_left this
  have nz : (border Uz).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    have : Uz.det * (b : ℤ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · have : U.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 u).ne_zero
      rw [d1, h] at this; exact this (by simp)
    · omega
  have ble : (b : ℝ) ≤ |(border U).det| := by
    have := Int.le_of_dvd (abs_pos.2 nz) ((dvd_abs _ _).2 dvd)
    rw [d2, ← Int.cast_abs]; exact_mod_cast this
  have bound := border_bound U ent
  have e1 : (2 : ℝ) ^ (1 - (r : ℝ)) = 2 / 2 ^ r := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
  have e2 : ((r : ℝ) + 1) ^ ((r : ℝ) / 2) = √(r + 1) ^ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [e1, e2, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (b : ℝ) * 2 ^ r ≤ 2 ^ r * |(border U).det| := by rw [mul_comm]; gcongr
    _ ≤ _ := by rw [mul_assoc]; exact bound

end MarginMinRank
