module

public import Review.SquaresSharpProof.Pivot
public import Review.SquaresSharpProof.AtomRate
public import Review.SquaresRouteProof.Expose

@[expose] public section

/-! # Keeping a large coefficient difference (Section A.2) -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt
open scoped Classical

/-- Exposing the rows in U. -/
theorem expose_set {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    ∀ (U : Finset (Fin n)) (Ev : Finset ({i // i ∈ U} → Fin n → Bool)), 2 * #U ≤ n →
      (#{X : Table n n | Reg a a X ∧ (fun i : {i // i ∈ U} => X i) ∈ Ev} : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) *
        ((#Ev * MarginLower.rowWeight p n a ^ #U) * (Real.exp (2 * ε * n) * (Real.exp (2 * #U) * (n : ℝ) ^ #U))) := by
  obtain ⟨M₁, H1⟩ := expose hη hε
  obtain ⟨M₂, H2⟩ := rest_any hη hε
  refine ⟨2 * max (max M₁ M₂) 1, fun n hn p p1 p2 a ha U Ev hU => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n - #U := ⟨_, rfl⟩
  have ms : M + #U = n := by omega
  have cardM : Fintype.card {i // i ∉ U} = M := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hM]
  let σ : Fin M ≃ {i // i ∉ U} := (Fintype.equivFinOfCardEq cardM).symm
  have main := H1 n M #U n ms (by omega) le_rfl p p1 p2 a a ha ha U σ Ev (fun _ _ => True) (Real.exp (ε * n)) (Real.exp_pos _).le
    (fun A _ _ => H2 M n (by omega) (by omega) p p1 p2 a _ _)
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have ω0 : 0 < MarginLower.rowWeight p n a := by unfold MarginLower.rowWeight; positivity
  refine le_trans ?_ (main.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · refine Nat.cast_le.2 (card_le_card fun X hX => ?_)
    obtain ⟨-, reg, h⟩ := mem_flt.1 hX
    exact mem_flt.2 ⟨mem_univ _, reg, h, trivial⟩
  · have s : Real.exp (n * (#U / M : ℝ)) ≤ Real.exp (2 * #U) := by
      apply Real.exp_le_exp.2
      have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have h2 : (n : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : n ≤ 2 * M)
      rw [← mul_div_assoc, div_le_iff₀ this]
      calc (n : ℝ) * #U ≤ 2 * M * #U := by gcongr
        _ = _ := by ring
    calc _ ≤ (#Ev * MarginLower.rowWeight p n a ^ #U) * Real.exp (ε * n) * (Real.exp (ε * n) * (Real.exp (2 * #U) * (n : ℝ) ^ #U)) := by gcongr
      _ = _ := by
        rw [show 2 * ε * n = ε * n + ε * n by ring, Real.exp_add]; ring

/-- The coefficients rounded to the mesh n^(-5). -/
def rc {n : ℕ} (m : Fin n → ℤ) (i : Fin n) : ℝ := m i / (n : ℝ) ^ 5

/-- Three marked rows in S with coefficients one, large and large, and small sums in all columns. -/
def Small {n : ℕ} (p : ℝ) (S : Finset (Fin n)) (m : Fin n → ℤ) (X : Table n n) : Prop :=
  (∃ i₀ ∈ S, ∃ i₁ ∈ S, ∃ i₂ ∈ S, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧ rc m i₀ = 1 ∧ 1 / (n : ℝ) ^ 2 ≤ |rc m i₁| ∧ 1 / (n : ℝ) ^ 2 ≤ |rc m i₂|) ∧
    ∀ k, |∑ i ∈ S, rc m i * ((if X i k then 1 else 0) - p)| ≤ 1 / (n : ℝ) ^ 3

/-- The rounding, for a table of the core with a small middle range. -/
theorem rounded {n a : ℕ} (hn : 5 ≤ n) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X)
    {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (S : Finset (Fin n)) (hS : #S < n) {D : ℝ} (hD : ∃ k l, D ≤ |(u k : ℝ) - u l|) (D0 : 0 < D)
    (mid : ∀ i ∉ S, ∀ j ∉ S, (n : ℝ) ^ 5 * |(u i : ℝ) - u j| ≤ D) :
    ∃ m : Fin n → ℤ, (∀ i, |m i| ≤ (n : ℤ) ^ 5) ∧ (∀ i ∉ S, m i = 0) ∧ Small p S m X := by
  have nr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have N5 : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra hc
    push Not at hc
    have : #(univ : Finset (Fin n)) ≤ #S := card_le_card fun i _ => hc i
    rw [card_univ, Fintype.card_fin] at this; omega
  have : Nonempty (Fin n) := ⟨b⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => |(u i : ℝ) - u b|
  obtain ⟨N, hN⟩ : ∃ N, N = (u i₀ : ℝ) - u b := ⟨_, rfl⟩
  rw [← hN] at hi₀
  have ND : D ≤ 2 * |N| := by
    obtain ⟨k, l, h⟩ := hD
    have h1 := abs_sub_le (u k : ℝ) (u b) (u l)
    rw [abs_sub_comm (u b : ℝ)] at h1
    linarith [hi₀ k, hi₀ l]
  have Np : 0 < |N| := by linarith
  have N0 : N ≠ 0 := abs_pos.1 Np
  let w : Fin n → ℝ := fun i => ((u i : ℝ) - u b) / N
  have w1 : ∀ i, |w i| ≤ 1 := fun i => by simp only [w]; rw [abs_div, div_le_one Np]; exact hi₀ i
  have w0 : w i₀ = 1 := by simp only [w]; rw [← hN, div_self N0]
  have wS : ∀ i ∉ S, |w i| ≤ 2 / (n : ℝ) ^ 5 := by
    intro i hi
    simp only [w]
    rw [abs_div, div_le_div_iff₀ Np N5]
    linarith [mid i hi b hb]
  have iS : i₀ ∈ S := by
    by_contra h
    have := wS i₀ h
    rw [w0, abs_one, le_div_iff₀ N5] at this
    have : (5 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := by gcongr
    linarith
  -- the exact relation
  have rel : ∀ k, ∑ i, w i * ((if X i k then 1 else 0) - p) = 0 := by
    obtain ⟨⟨c, hc⟩, -⟩ := hu
    have s1 : ∀ k, ∑ i, ((u i : ℝ) - u b) * ((if X i k then 1 else 0) - p) = c - u b * a - p * ∑ i, ((u i : ℝ) - u b) := by
      intro k
      have h1 : ∑ i, (u i : ℝ) * (if X i k then 1 else 0) = c := by
        rw [← hc k]; push_cast
        exact sum_congr rfl fun i _ => by unfold SquaresLn.bi; split_ifs <;> simp
      have h2 : ∑ i, (if X i k then (1 : ℝ) else 0) = a := by
        have := SquaresLn.col_int (d := a) reg k
        have := congrArg (Int.cast : ℤ → ℝ) this
        push_cast at this
        rw [← this]; exact sum_congr rfl fun i _ => by unfold SquaresLn.bi; split_ifs <;> simp
      simp only [mul_sub, sub_mul, sum_sub_distrib, h1, ← mul_sum, h2, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    obtain ⟨t, ht⟩ : ∃ t, t = (c : ℝ) - u b * a - p * ∑ i, ((u i : ℝ) - u b) := ⟨_, rfl⟩
    simp only [← ht] at s1
    have s2 : ∑ k : Fin n, ∑ i, ((u i : ℝ) - u b) * ((if X i k then 1 else 0) - p) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      rw [← mul_sum, sum_sub_distrib]
      have : ∑ k, (if X i k then (1 : ℝ) else 0) = a := by
        have := SquaresLn.row_int (d := a) reg i
        have := congrArg (Int.cast : ℤ → ℝ) this
        push_cast at this
        rw [← this]; exact sum_congr rfl fun k _ => by unfold SquaresLn.bi; split_ifs <;> simp
      rw [this, ha]; simp; right; ring
    simp only [s1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s2
    have t0 : t = 0 := (mul_eq_zero.1 s2).resolve_left n0.ne'
    intro k
    have : ∑ i, w i * ((if X i k then 1 else 0) - p) = (∑ i, ((u i : ℝ) - u b) * ((if X i k then 1 else 0) - p)) / N := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by simp only [w]; ring
    rw [this, s1, t0, zero_div]
  let m : Fin n → ℤ := fun i => if i ∈ S then round (w i * (n : ℝ) ^ 5) else 0
  have mr : ∀ i ∈ S, |rc m i - w i| ≤ 1 / (n : ℝ) ^ 5 := by
    intro i hi
    have h := abs_sub_round (w i * (n : ℝ) ^ 5)
    simp only [rc, m, ite_eq_left hi]
    have : (round (w i * (n : ℝ) ^ 5) : ℝ) / (n : ℝ) ^ 5 - w i = -(w i * (n : ℝ) ^ 5 - round (w i * (n : ℝ) ^ 5)) / (n : ℝ) ^ 5 := by field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos N5]
    gcongr; linarith
  have z1 : ∀ i k, |(if X i k then (1 : ℝ) else 0) - p| ≤ 1 := by
    intro i k; rw [abs_le]; split_ifs <;> constructor <;> linarith
  have small : ∀ k, |∑ i ∈ S, rc m i * ((if X i k then 1 else 0) - p)| ≤ 1 / (n : ℝ) ^ 3 := by
    intro k
    have e : ∑ i ∈ S, rc m i * ((if X i k then 1 else 0) - p) = ∑ i, (if i ∈ S then rc m i - w i else -w i) * ((if X i k then (1 : ℝ) else 0) - p) := by
      have h1 : ∑ i ∈ S, rc m i * ((if X i k then 1 else 0) - p) = ∑ i, (if i ∈ S then rc m i else 0) * ((if X i k then (1 : ℝ) else 0) - p) := by
        simp only [ite_mul, zero_mul]; rw [sum_ite_mem, univ_inter]
      have h5 : ∑ i, (if i ∈ S then rc m i else 0) * ((if X i k then (1 : ℝ) else 0) - p) = ∑ i, (if i ∈ S then rc m i else 0) * ((if X i k then (1 : ℝ) else 0) - p) - ∑ i, w i * ((if X i k then 1 else 0) - p) := by
        rw [rel k, sub_zero]
      rw [h1, h5, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp only [h, ite_true, ite_false] <;> ring
    rw [e]
    calc _ ≤ ∑ i, |(if i ∈ S then rc m i - w i else -w i) * ((if X i k then (1 : ℝ) else 0) - p)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 2 / (n : ℝ) ^ 5 := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) (z1 i k)).trans ?_
          split_ifs with h
          · exact (mr i h).trans (by gcongr; norm_num)
          · rw [abs_neg]; exact wS i h
      _ = 2 / (n : ℝ) ^ 4 := by simp; field_simp
      _ ≤ _ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
          nlinarith
  refine ⟨m, fun i => ?_, fun i hi => ite_eq_right hi, ?_, small⟩
  · simp only [m]
    split_ifs
    · have h := abs_le.1 (w1 i)
      have g := abs_le.1 (abs_sub_round (w i * (n : ℝ) ^ 5))
      have b1 : w i * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := mul_le_of_le_one_left N5.le h.2
      have b2 : -((n : ℝ) ^ 5) ≤ w i * (n : ℝ) ^ 5 := by
        have := mul_le_mul_of_nonneg_right h.1 N5.le
        linarith
      rw [abs_le]
      constructor
      · by_contra hc
        have : (round (w i * (n : ℝ) ^ 5) : ℤ) + 1 ≤ -(n : ℤ) ^ 5 := not_le.1 hc
        have : ((round (w i * (n : ℝ) ^ 5) : ℤ) : ℝ) + 1 ≤ -(n : ℝ) ^ 5 := by exact_mod_cast this
        linarith [g.1, g.2]
      · by_contra hc
        have : (n : ℤ) ^ 5 + 1 ≤ round (w i * (n : ℝ) ^ 5) := not_le.1 hc
        have : (n : ℝ) ^ 5 + 1 ≤ ((round (w i * (n : ℝ) ^ 5) : ℤ) : ℝ) := by exact_mod_cast this
        linarith [g.1, g.2]
    · simp
  -- two further large coefficients
  have r1 : rc m i₀ = 1 := by
    simp only [rc, m, ite_eq_left iS, w0, one_mul]
    have : ((n : ℝ) ^ 5) = (((n : ℤ) ^ 5 : ℤ) : ℝ) := by push_cast; rfl
    rw [this, round_intCast, div_self]; rw [← this]; exact N5.ne'
  by_contra hc
  push Not at hc
  obtain ⟨i₁, h01, hi₁⟩ : ∃ i₁, i₀ ≠ i₁ ∧ ∀ i ∈ S, i ≠ i₀ → i ≠ i₁ → |rc m i| < 1 / (n : ℝ) ^ 2 := by
    by_cases h : ∃ i₁ ∈ S, i₀ ≠ i₁ ∧ 1 / (n : ℝ) ^ 2 ≤ |rc m i₁|
    · obtain ⟨i₁, s1, n1, l1⟩ := h
      exact ⟨i₁, n1, fun i hi h0 h1 => hc i₀ iS i₁ s1 i hi n1 h0.symm h1.symm r1 l1⟩
    · push Not at h
      exact ⟨b, fun h => hb (h ▸ iS), fun i hi h0 _ => h i hi h0.symm⟩
  have two : ∀ k, |((if X i₀ k then (1 : ℝ) else 0) - p) + (if i₁ ∈ S then rc m i₁ else 0) * ((if X i₁ k then (1 : ℝ) else 0) - p)| ≤ 2 / n := by
    intro k
    have e : ((if X i₀ k then (1 : ℝ) else 0) - p) + (if i₁ ∈ S then rc m i₁ else 0) * ((if X i₁ k then (1 : ℝ) else 0) - p) =
        ∑ i ∈ S, rc m i * ((if X i k then 1 else 0) - p) - ∑ i ∈ (S.erase i₀).erase i₁, rc m i * ((if X i k then 1 else 0) - p) := by
      rw [← add_sum_erase S _ iS, r1, one_mul]
      by_cases h : i₁ ∈ S
      · rw [ite_eq_left h, ← add_sum_erase (S.erase i₀) _ (mem_erase.2 ⟨h01.symm, h⟩)]; ring
      · rw [ite_eq_right h, erase_eq_of_notMem (fun h' => h (mem_of_mem_erase h'))]; ring
    rw [e]
    have h2 : |∑ i ∈ (S.erase i₀).erase i₁, rc m i * ((if X i k then 1 else 0) - p)| ≤ 1 / n := by
      calc _ ≤ ∑ i ∈ (S.erase i₀).erase i₁, |rc m i * ((if X i k then 1 else 0) - p)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ (S.erase i₀).erase i₁, 1 / (n : ℝ) ^ 2 := by
            refine sum_le_sum fun i hi => ?_
            obtain ⟨h1, hi⟩ := mem_erase.1 hi
            obtain ⟨h0, hi⟩ := mem_erase.1 hi
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (z1 i k)).trans (hi₁ i hi h0 h1).le
        _ ≤ n * (1 / (n : ℝ) ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
            gcongr
            exact (card_le_univ _).trans (by simp)
        _ = _ := by field_simp
    have h3 : 1 / (n : ℝ) ^ 3 ≤ 1 / n := one_div_le_one_div_of_le n0 (le_self_pow₀ (by linarith) (by norm_num))
    have t1 := abs_le.1 ((small k).trans h3)
    have t2 := abs_le.1 h2
    have t3 : (2 : ℝ) / n = 1 / n + 1 / n := by ring
    rw [t3, abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  have det : ∀ k k', X i₁ k = X i₁ k' → X i₀ k = X i₀ k' := by
    intro k k' h
    have a1 := abs_le.1 (two k)
    have a2 := abs_le.1 (two k')
    rw [h] at a1
    have : 2 / (n : ℝ) ≤ 2 / 5 := by gcongr
    by_contra hne
    rcases h1 : X i₀ k <;> rcases h2 : X i₀ k' <;> rw [h1] at a1 hne <;> rw [h2] at a2 hne <;> simp at hne a1 a2 <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have row : ∀ i, ∑ k, (if X i k then (1 : ℝ) else 0) = p * n := by
    intro i
    have := SquaresLn.row_int (d := a) reg i
    have := congrArg (Int.cast : ℤ → ℝ) this
    push_cast at this
    rw [← ha, ← this]; exact sum_congr rfl fun k _ => by unfold SquaresLn.bi; split_ifs <;> simp
  have both : ∀ i v, ∃ k, X i k = v := by
    intro i v
    by_contra hc
    push Not at hc
    have h := row i
    cases v with
    | true => 
      have : ∀ k, X i k = false := fun k => by simpa using hc k
      simp only [this] at h; simp at h; rcases h with h | h <;> linarith
    | false =>
      have : ∀ k, X i k = true := fun k => by simpa using hc k
      simp only [this] at h; simp at h; nlinarith
  apply core_link (by omega) hX h01
  obtain ⟨kt, hkt⟩ := both i₁ true
  obtain ⟨kf, hkf⟩ := both i₁ false
  have at_t : ∀ k, X i₁ k = true → X i₀ k = X i₀ kt := fun k h => det k kt (h.trans hkt.symm)
  have at_f : ∀ k, X i₁ k = false → X i₀ k = X i₀ kf := fun k h => det k kf (h.trans hkf.symm)
  rcases h1 : X i₀ kt <;> rcases h2 : X i₀ kf
  · obtain ⟨k, hk⟩ := both i₀ true
    rcases h : X i₁ k
    · rw [at_f k h, h2] at hk; simp at hk
    · rw [at_t k h, h1] at hk; simp at hk
  · have neg : ∀ k, X i₀ k = !X i₁ k := by
      intro k
      rcases h : X i₁ k
      · rw [at_f k h, h2]; rfl
      · rw [at_t k h, h1]; rfl
    refine Or.inr ⟨?_, neg⟩
    have s : ∑ k, ((if X i₀ k then (1 : ℝ) else 0) + (if X i₁ k then (1 : ℝ) else 0)) = n := by
      rw [sum_congr rfl fun k _ => show ((if X i₀ k then (1 : ℝ) else 0) + (if X i₁ k then (1 : ℝ) else 0)) = 1 by rw [neg k]; cases X i₁ k <;> simp]
      simp
    rw [sum_add_distrib, row, row] at s
    have : (2 * p - 1) * n = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · refine Or.inl (funext fun k => ?_)
    rcases h : X i₁ k
    · rw [at_f k h, h2]
    · rw [at_t k h, h1]
  · obtain ⟨k, hk⟩ := both i₀ false
    rcases h : X i₁ k
    · rw [at_f k h, h2] at hk; simp at hk
    · rw [at_t k h, h1] at hk; simp at hk

end SquaresSh
