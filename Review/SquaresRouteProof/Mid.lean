module

public import Review.SquaresRouteProof.Expose
public import Review.SquaresRouteProof.AntiRate
public import Review.SquaresRouteProof.Negl

@[expose] public section

/-! # Sparse relations modulo odd primes, supported on more than a constant number of rows -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt
open scoped Classical

lemma few_sets (n H : ℕ) (n0 : 0 < n) : #((univ : Finset (Finset (Fin n))).filter fun U => #U ≤ H) ≤ (H + 1) * n ^ H := by
  calc _ ≤ #((range (H + 1)).biUnion fun h => powersetCard h (univ : Finset (Fin n))) := by
        refine card_le_card fun U hU => mem_biUnion.2 ⟨#U, mem_range.2 (by have := (mem_filter.1 hU).2; omega), mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
    _ ≤ ∑ h ∈ range (H + 1), #(powersetCard h (univ : Finset (Fin n))) := card_biUnion_le
    _ ≤ ∑ _h ∈ range (H + 1), n ^ H := by
        refine sum_le_sum fun h hh => ?_
        rw [card_powersetCard, card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow n h).trans (Nat.pow_le_pow_right n0 (by have := mem_range.1 hh; omega))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

def Mid (h₀ : ℕ) {n : ℕ} (X : Table n n) : Prop :=
  ∃ (U : Finset (Fin n)) (P : ℕ), P.Prime ∧ 3 ≤ P ∧ (P : ℝ) ≤ Real.exp (6 * ell n ^ 6) ∧ h₀ ≤ #U ∧ (#U : ℝ) ≤ ell n ^ 5 ∧ Rl U P X

lemma mid_numbers {n H Q : ℕ} {L : ℝ} (n0 : 0 < n) (L0 : 10000 ≤ L) (PW : L ^ 20 = n) (LN : Real.log n = 20 * Real.log L) (h1 : (H : ℝ) ≤ L ^ 5)
    (hQ : (Q : ℝ) ≤ Real.exp (6 * L ^ 6)) {u P : ℕ} (hu : (u : ℝ) ≤ L ^ 5) (hP : (P : ℝ) ≤ Real.exp (6 * L ^ 6)) :
    ((H + 1) * n ^ H * Q : ℝ) * ((P : ℝ) ^ (u + 1) * (5 / 12) ^ n * (Real.exp (2 * (1 / 1000) * n) * (Real.exp (2 * u) * (n : ℝ) ^ u))) ≤ Real.exp (-(4 / 5 * n)) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have l1 : Real.log n ≤ 20 * L := by rw [LN]; linarith [Real.log_le_sub_one_of_pos (show 0 < L by linarith)]
  have np : ∀ k : ℕ, (k : ℝ) ≤ L ^ 5 → (n : ℝ) ^ k ≤ Real.exp (20 * L ^ 6) := by
    intro k hk
    calc (n : ℝ) ^ k = Real.exp (k * Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log nr]
      _ ≤ Real.exp (L ^ 5 * (20 * L)) := by gcongr
      _ = _ := by congr 1; ring
  have b : (5 / 12 : ℝ) ≤ Real.exp (-(43 / 50)) + 0 := by
    rw [add_zero, ← Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log (5 / 6 : ℝ) ≤ -(18 / 100) := by
      have e : (5 / 6 : ℝ) ^ 100 ≤ (1 / 2) ^ 26 := by norm_num
      have := Real.log_le_log (by positivity) e
      rw [Real.log_pow, Real.log_pow, one_div, Real.log_inv] at this
      push_cast at this; linarith
    have : Real.log (5 / 12 : ℝ) = Real.log (5 / 6) - Real.log 2 := by rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  have h2 : ((H + 1 : ℕ) : ℝ) ≤ Real.exp (L ^ 5) := by push_cast; linarith [Real.add_one_le_exp (L ^ 5)]
  push_cast at h2
  calc _ ≤ (Real.exp (L ^ 5) * Real.exp (20 * L ^ 6) * Real.exp (6 * L ^ 6)) * (Real.exp (6 * L ^ 6) ^ (u + 1) * Real.exp (-(43 / 50)) ^ n * (Real.exp (2 * (1 / 1000) * n) * (Real.exp (2 * L ^ 5) * Real.exp (20 * L ^ 6)))) := by
        rw [add_zero] at b
        gcongr
        · exact np H h1
        · exact np u hu
    _ = Real.exp (L ^ 5 + 20 * L ^ 6 + 6 * L ^ 6 + (((u + 1 : ℕ) : ℝ) * (6 * L ^ 6) + n * (-(43 / 50)) + (2 * (1 / 1000) * n + (2 * L ^ 5 + 20 * L ^ 6)))) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        push_cast
        have a0 : (u : ℝ) * L ^ 6 ≤ L ^ 5 * L ^ 6 := by gcongr
        have o1 : (1 : ℝ) ≤ L := by linarith
        have a1 : L ^ 5 ≤ L ^ 11 := pow_le_pow_right₀ o1 (by norm_num)
        have a2 : L ^ 6 ≤ L ^ 11 := pow_le_pow_right₀ o1 (by norm_num)
        have a3 : 10000 * L ^ 11 ≤ n := by
          calc 10000 * L ^ 11 ≤ L * L ^ 11 := by gcongr
            _ = L ^ 12 := by ring
            _ ≤ L ^ 20 := pow_le_pow_right₀ o1 (by norm_num)
            _ = n := PW
        have a4 : L ^ 5 * L ^ 6 = L ^ 11 := by ring
        nlinarith

theorem negl_mid {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∃ h₀ : ℕ, 1 ≤ h₀ ∧ Negl η fun _ _ _ X => Mid h₀ X := by
  obtain ⟨h₀, h1, HA⟩ := atom_small hη hη1
  obtain ⟨n₁, HE⟩ := expose_rel hη (show (0 : ℝ) < 1 / 1000 by norm_num) (show (0 : ℝ) ≤ 5 / 12 by norm_num)
  obtain ⟨n₂, HL⟩ := ell_large 10000
  refine ⟨h₀, h1, negl_count _ (max n₁ (max n₂ 1)) fun n hn p p1 p2 a ha => ?_⟩
  have n0 : 0 < n := by omega
  have L0 := HL n (by omega)
  have PW := ell_pow n
  have LN := ell_log n0
  obtain ⟨L, hL⟩ : ∃ L, L = ell n := ⟨_, rfl⟩
  rw [← hL] at L0 PW LN
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = ⌊L ^ 5⌋₊ := ⟨_, rfl⟩
  have H1 : (H : ℝ) ≤ L ^ 5 := hH ▸ Nat.floor_le (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌊Real.exp (6 * L ^ 6)⌋₊ := ⟨_, rfl⟩
  have Q1 : (Q : ℝ) ≤ Real.exp (6 * L ^ 6) := hQ ▸ Nat.floor_le (Real.exp_pos _).le
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = #{X : Table n n | Reg a a X} := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  let I : Finset (Finset (Fin n) × ℕ) := (univ.filter fun U => #U ≤ H) ×ˢ Icc 1 Q
  let J := I.filter fun q => q.2.Prime ∧ 3 ≤ q.2 ∧ h₀ ≤ #q.1
  have cI : (#J : ℝ) ≤ (H + 1) * n ^ H * Q := by
    have : #J ≤ (H + 1) * n ^ H * Q := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.mul_le_mul_right _ (few_sets n H n0)
    exact_mod_cast this
  have sub : ({X : Table n n | Reg a a X ∧ Mid h₀ X} : Finset _) ⊆ J.biUnion fun q => univ.filter fun X => Reg a a X ∧ Rl q.1 q.2 X := by
    intro X hX
    obtain ⟨-, reg, U, P, hP, P3, hPe, hU, hU', rl⟩ := mem_filter.1 hX
    rw [← hL] at hPe hU'
    refine mem_biUnion.2 ⟨(U, P), mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hH ▸ Nat.le_floor hU'⟩, mem_Icc.2 ⟨hP.pos, hQ ▸ Nat.le_floor hPe⟩⟩, hP, P3, hU⟩, mem_filter.2 ⟨mem_univ _, reg, rl⟩⟩
  have each : ∀ q ∈ J, ((#J : ℝ) * #{X : Table n n | Reg a a X ∧ Rl q.1 q.2 X} : ℝ) ≤ R * Real.exp (-(4 / 5 * n)) := by
    rintro ⟨U, P⟩ hq
    obtain ⟨hq1, hP, P3, hU⟩ := mem_filter.1 hq
    obtain ⟨hU1, hP1⟩ := mem_product.1 hq1
    have uH : #U ≤ H := (mem_filter.1 hU1).2
    have uL : (#U : ℝ) ≤ L ^ 5 := le_trans (by exact_mod_cast uH) H1
    have PQ : (P : ℝ) ≤ Real.exp (6 * L ^ 6) := le_trans (by exact_mod_cast (mem_Icc.1 hP1).2) Q1
    have small : 2 * #U ≤ n := by
      have : (2 * #U : ℝ) ≤ n := by
        rw [← PW]
        calc (2 * #U : ℝ) ≤ L * L ^ 5 := by gcongr; linarith
          _ = L ^ 6 := by ring
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
      exact_mod_cast this
    have b := HE n (by omega) p p1 p2 a ha U P hP small (HA _ hU p p1 p2 P hP P3)
    rw [← hR] at b
    calc _ ≤ ((H + 1) * n ^ H * Q : ℝ) * (R * ((P : ℝ) ^ (#U + 1) * (5 / 12) ^ n * (Real.exp (2 * (1 / 1000) * n) * (Real.exp (2 * #U) * (n : ℝ) ^ #U)))) := by gcongr
      _ = R * (((H + 1) * n ^ H * Q : ℝ) * ((P : ℝ) ^ (#U + 1) * (5 / 12) ^ n * (Real.exp (2 * (1 / 1000) * n) * (Real.exp (2 * #U) * (n : ℝ) ^ #U)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mid_numbers n0 L0 PW LN H1 Q1 uL PQ) R0
  rw [← hR]
  rcases J.eq_empty_or_nonempty with e | ne
  · rw [e, biUnion_empty, subset_empty] at sub
    rw [sub, card_empty, Nat.cast_zero]; positivity
  · have J0 : (0 : ℝ) < #J := by exact_mod_cast ne.card_pos
    calc _ ≤ ∑ q ∈ J, (#{X : Table n n | Reg a a X ∧ Rl q.1 q.2 X} : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _q ∈ J, (R * Real.exp (-(4 / 5 * n))) / #J := sum_le_sum fun q hq => by rw [le_div_iff₀ J0, mul_comm]; exact each q hq
      _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp

end SquaresRt
