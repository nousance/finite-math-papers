module

public import Review.ExpansionSecondProof.Moment

@[expose] public section

/-! # Few vectors with a large sum over frequencies of large order -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Filter Topology
open scoped Classical

variable {q m : ℕ} [NeZero q]

/-- The sum of the bounding products over the frequencies of order at least K. -/
def highSum (K : ℕ) (v : Fin m → ZMod q) (I : Finset (Fin m)) : ℝ :=
  ∑ g ∈ univ.filter (fun g : ZMod q => K ≤ addOrderOf g), ∏ i ∈ I, fm (g * v i)

/-- The sum is large for some large set of coordinates. -/
def Fail (b : ℝ) (K : ℕ) (v : Fin m → ZMod q) : Prop :=
  ∃ I : Finset (Fin m), 0.99 * (m : ℝ) ≤ I.card ∧ Real.exp (-(b * m)) < highSum K v I

theorem highSum_nonneg (K : ℕ) (v : Fin m → ZMod q) (I : Finset (Fin m)) : 0 ≤ highSum K v I :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => fm_nonneg _

/-- The tuples whose frequencies all have order at least K. -/
def highTuples (q K k : ℕ) [NeZero q] : Finset (Fin k → ZMod q) :=
  Fintype.piFinset fun _ => univ.filter fun g : ZMod q => K ≤ addOrderOf g

theorem moment_identity (K k : ℕ) (I : Finset (Fin m)) :
    ∑ v : Fin m → ZMod q, highSum K v I ^ k =
      (q : ℝ)^m * ∑ g ∈ highTuples q K k, joint g ^ I.card := by
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h₁ (v : Fin m → ZMod q) : highSum K v I ^ k =
      ∑ g ∈ highTuples q K k, ∏ j, ∏ i ∈ I, fm (g j * v i) := by
    have := prod_univ_sum (fun _ : Fin k => univ.filter fun g : ZMod q => K ≤ addOrderOf g)
      (fun _ g => ∏ i ∈ I, fm (g * v i))
    rw [prod_const, card_univ, Fintype.card_fin] at this
    exact this
  simp only [h₁]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have h₂ (v : Fin m → ZMod q) : ∏ j, ∏ i ∈ I, fm (g j * v i) =
      ∏ i, if i ∈ I then ∏ j, fm (v i * g j) else 1 := by
    rw [Finset.prod_comm, prod_ite_mem, univ_inter]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [mul_comm]
  simp only [h₂]
  have h₃ := Fintype.prod_sum fun (i : Fin m) (x : ZMod q) =>
    if i ∈ I then ∏ j, fm (x * g j) else 1
  rw [← h₃]
  have h₄ (i : Fin m) : (∑ x : ZMod q, if i ∈ I then ∏ j, fm (x * g j) else 1) =
      q * if i ∈ I then joint g else 1 := by
    split
    · unfold joint; field_simp
    · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  simp only [h₄]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem, univ_inter,
    prod_const]

/-- The number of vectors failing at a fixed set, by Markov's inequality. -/
theorem card_fail_at_le (K : ℕ) {k : ℕ} (I : Finset (Fin m)) {s : ℝ} (hs : 0 < s) :
    ((univ.filter fun v : Fin m → ZMod q => s < highSum K v I).card : ℝ) * s ^ k ≤
      (q : ℝ)^m * ∑ g ∈ highTuples q K k, joint g ^ I.card := by
  rw [← moment_identity, ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ (fun v => highSum K v I ^ k) _ fun v hv => ?_).trans ?_
  · exact pow_le_pow_left₀ hs.le (mem_filter.mp hv).2.le k
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ =>
      pow_nonneg (highSum_nonneg K v I) k

theorem few_failures {A : ℝ} (hA : 0 < A) : ∃ K : ℕ, 3 ≤ K ∧ ∃ b > 0, ∀ᶠ m : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.exp (0.32 * m) →
      ((univ.filter fun v : Fin m → ZMod q => Fail b K v).card : ℝ) ≤
        Real.exp (-(A * m)) * (q : ℝ)^m := by
  let r₀ := ⌈(A + 4) / 0.013⌉₊
  have hr₀ : A + 4 ≤ 0.013 * r₀ := by
    have : (A + 4) / 0.013 ≤ r₀ := Nat.le_ceil _
    rwa [div_le_iff₀' (by norm_num)] at this
  let W : ℝ := (0.32 * r₀ + A + 4) / 0.99
  have hW : 0.99 * W = 0.32 * r₀ + A + 4 := by simp only [W]; field_simp
  have hW₀ : 0 < W := by
    have : (0:ℝ) ≤ r₀ := Nat.cast_nonneg _
    simp only [W]; positivity
  -- the order bound and the moment
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (show (0:ℝ) < Real.exp (-W) / 2 by positivity)
  let K := max 3 (K₁ + 1)
  have hK : 1 / (K : ℝ) ≤ Real.exp (-W) / 2 := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hK₁.le
    have : K₁ + 1 ≤ K := le_max_right _ _
    exact_mod_cast this
  let k := ⌈(4 * Real.exp W)^2 / 0.49⌉₊
  have hk₀ : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkge : (4 * Real.exp W)^2 ≤ 0.49 * k := by
    have : (4 * Real.exp W)^2 / 0.49 ≤ k := Nat.le_ceil _
    rwa [div_le_iff₀' (by norm_num)] at this
  have hω : 1 / (K : ℝ) + 2 / Real.sqrt (0.49 * k) ≤ Real.exp (-W) := by
    have h₁ : 4 * Real.exp W ≤ Real.sqrt (0.49 * k) := Real.le_sqrt_of_sq_le hkge
    have h₂ : 2 / Real.sqrt (0.49 * k) ≤ 2 / (4 * Real.exp W) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h₁
    have h₃ : 2 / (4 * Real.exp W) = Real.exp (-W) / 2 := by
      rw [Real.exp_neg]; field_simp; norm_num
    linarith
  have hk₁ : (0:ℝ) < k := by exact_mod_cast hk₀
  let C : ℝ := 2^k * (5^k)^k
  refine ⟨K, le_max_left _ _, 1/k, by positivity, ?_⟩
  filter_upwards [eventually_poly_le C 0 (show (0:ℝ) < 1 by norm_num)] with m hC q _ hq
  simp only [pow_zero, mul_one, one_mul] at hC
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hq₀ : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqpow (r : ℕ) : (q:ℝ)^r ≤ Real.exp (0.32 * r * m) := by
    calc (q:ℝ)^r ≤ Real.exp (0.32*m) ^ r := pow_le_pow_left₀ hq₀.le hq r
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  -- the sum over tuples
  have htuple (I : Finset (Fin m)) (hI : 0.99 * (m:ℝ) ≤ I.card) :
      ∑ g ∈ highTuples q K k, joint g ^ I.card ≤ C * Real.exp (-((A+4)*m)) := by
    have hterm (S : Finset (Fin k)) :
        ∑ g ∈ (highTuples q K k).filter (fun g => core g = S), joint g ^ I.card ≤
          (5^k)^k * Real.exp (-((A+4)*m)) := by
      have hcard : (((highTuples q K k).filter fun g => core g = S).card : ℝ) ≤
          (5^k)^k * (q:ℝ)^S.card := by
        have h₁ := (card_le_card (filter_subset_filter _ (subset_univ (highTuples q K k)))).trans
          (card_core_le (q := q) S)
        exact_mod_cast h₁
      rcases le_or_gt r₀ S.card with hS | hS
      · have hpt : ∀ g ∈ (highTuples q K k).filter (fun g => core g = S),
            joint g ^ I.card ≤ Real.exp (-(0.333 * S.card * m)) := by
          intro g hg
          have hg := (mem_filter.mp hg).2
          have h₁ := joint_le_core g (core_dis g)
          rw [hg] at h₁
          calc joint g ^ I.card ≤ Real.exp (-(0.3365 * S.card)) ^ I.card :=
                pow_le_pow_left₀ (joint_nonneg g) h₁ _
            _ = Real.exp (I.card * -(0.3365 * S.card)) := (Real.exp_natCast_mul _ _).symm
            _ ≤ _ := by
              apply Real.exp_le_exp.mpr
              have h₂ : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
              have h₃ := mul_le_mul_of_nonneg_left hI h₂
              nlinarith [mul_nonneg h₂ hm₀]
        refine (sum_le_card_nsmul _ _ _ hpt).trans ?_
        rw [nsmul_eq_mul]
        calc _ ≤ (5^k)^k * (q:ℝ)^S.card * Real.exp (-(0.333 * S.card * m)) :=
              mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
          _ ≤ (5^k)^k * Real.exp (0.32 * S.card * m) * Real.exp (-(0.333 * S.card * m)) := by
              gcongr; exact hqpow _
          _ = (5^k)^k * Real.exp (0.32 * S.card * m + -(0.333 * S.card * m)) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              have h₁ : (r₀:ℝ) ≤ S.card := by exact_mod_cast hS
              have h₂ : (A+4) * m ≤ 0.013 * S.card * m :=
                mul_le_mul_of_nonneg_right (by linarith) hm₀
              linarith
      · have hpt : ∀ g ∈ (highTuples q K k).filter (fun g => core g = S),
            joint g ^ I.card ≤ Real.exp (-((0.32 * r₀ + A + 4) * m)) := by
          intro g hg
          have hg := (mem_filter.mp hg).1
          have h₁ : joint g ≤ Real.exp (-W) := (joint_le_order hk₀ (by omega) g fun j =>
            (mem_filter.mp (Fintype.mem_piFinset.mp hg j)).2).trans hω
          calc joint g ^ I.card ≤ Real.exp (-W) ^ I.card :=
                pow_le_pow_left₀ (joint_nonneg g) h₁ _
            _ = Real.exp (I.card * -W) := (Real.exp_natCast_mul _ _).symm
            _ ≤ _ := by
              apply Real.exp_le_exp.mpr
              have h₂ := mul_le_mul_of_nonneg_right hI hW₀.le
              have h₃ : 0.99 * (m:ℝ) * W = (0.32 * r₀ + A + 4) * m := by
                rw [← hW]; ring
              linarith
        refine (sum_le_card_nsmul _ _ _ hpt).trans ?_
        rw [nsmul_eq_mul]
        calc _ ≤ (5^k)^k * (q:ℝ)^S.card * Real.exp (-((0.32 * r₀ + A + 4) * m)) :=
              mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
          _ ≤ (5^k)^k * Real.exp (0.32 * S.card * m) * Real.exp (-((0.32 * r₀ + A + 4) * m)) := by
              gcongr; exact hqpow _
          _ = (5^k)^k * Real.exp (0.32 * S.card * m + -((0.32 * r₀ + A + 4) * m)) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              have h₁ : (S.card:ℝ) ≤ r₀ := by exact_mod_cast hS.le
              have h₂ : 0.32 * (S.card:ℝ) * m ≤ 0.32 * r₀ * m :=
                mul_le_mul_of_nonneg_right (by linarith) hm₀
              linarith
    rw [← sum_fiberwise (highTuples q K k) core]
    refine (sum_le_sum fun S _ => hterm S).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    simp only [C]; push_cast; ring
  -- the union over the sets of coordinates
  have hI₁ (I : Finset (Fin m)) (hI : 0.99 * (m:ℝ) ≤ I.card) :
      ((univ.filter fun v : Fin m → ZMod q => Real.exp (-(1/k*m)) < highSum K v I).card : ℝ) ≤
        (q:ℝ)^m * (C * Real.exp (-((A+3)*m))) := by
    have h₁ := (card_fail_at_le (q := q) K (k := k) I (Real.exp_pos (-(1/k*m)))).trans
      (mul_le_mul_of_nonneg_left (htuple I hI) (by positivity))
    have h₂ : Real.exp (-(1/k*m)) ^ k = Real.exp (-m) := by
      rw [← Real.exp_natCast_mul]; congr 1; field_simp
    rw [h₂] at h₁
    have h₃ : Real.exp (-((A+4)*m)) = Real.exp (-((A+3)*m)) * Real.exp (-m) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h₃] at h₁
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-(m:ℝ)))
    linarith
  have hsub : (univ.filter fun v : Fin m → ZMod q => Fail (1/k) K v) ⊆
      (univ.filter fun I : Finset (Fin m) => 0.99 * (m:ℝ) ≤ I.card).biUnion fun I =>
        univ.filter fun v : Fin m → ZMod q => Real.exp (-(1/k*m)) < highSum K v I := by
    intro v hv
    obtain ⟨I, hI, hv⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨mem_univ _, hI⟩, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hcount : ((univ.filter fun v : Fin m → ZMod q => Fail (1/k) K v).card : ℝ) ≤
      2^m * ((q:ℝ)^m * (C * Real.exp (-((A+3)*m)))) := by
    calc _ ≤ ((∑ I ∈ univ.filter (fun I : Finset (Fin m) => 0.99 * (m:ℝ) ≤ I.card),
          (univ.filter fun v : Fin m → ZMod q =>
            Real.exp (-(1/k*m)) < highSum K v I).card : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ I ∈ univ.filter (fun I : Finset (Fin m) => 0.99 * (m:ℝ) ≤ I.card),
            (q:ℝ)^m * (C * Real.exp (-((A+3)*m))) := by
          push_cast
          exact sum_le_sum fun I hI => hI₁ I (mem_filter.mp hI).2
      _ = (univ.filter fun I : Finset (Fin m) => 0.99 * (m:ℝ) ≤ I.card).card *
            ((q:ℝ)^m * (C * Real.exp (-((A+3)*m)))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := card_filter_le (univ : Finset (Finset (Fin m))) fun I => 0.99 * (m:ℝ) ≤ I.card
          rw [card_univ, Fintype.card_finset, Fintype.card_fin] at this
          exact_mod_cast this
  refine hcount.trans ?_
  have h2 : (2:ℝ)^m ≤ Real.exp m := by
    calc (2:ℝ)^m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (1:ℝ)]) m
      _ = _ := by rw [← Real.exp_natCast_mul, mul_one]
  calc 2^m * ((q:ℝ)^m * (C * Real.exp (-((A+3)*m))))
      ≤ Real.exp m * ((q:ℝ)^m * (Real.exp m * Real.exp (-((A+3)*m)))) := by gcongr
    _ = Real.exp (m + m + -((A+3)*m)) * (q:ℝ)^m := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.exp_le_exp.mpr (by linarith)

end FiniteMath.SecondTerm
end
