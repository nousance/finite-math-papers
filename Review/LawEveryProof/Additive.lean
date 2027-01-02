module

public import Review.LawEveryProof.Base
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Proposition 16.5: the error of the logarithm is at least of order `n`

The paper counts the sets `S'` with `|S' \ S| = i`. Here the sum over `S'` is bounded by the sum over all subsets, with
the square root of `p` to the power of the size of the symmetric difference. This gives `(1 + √p^n)^n`, which tends to
one. The second-order inclusion bound is used in the form `2 t - t^2 ≤ 1` for `t ≥ 1` events.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Filter Matrix
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The second-order bound for the probability of a union. The pairs include those with `S = S'`. -/
theorem mass_exists_ge {I J T : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (w : ι → ℝ)
    (hw : ∀ s, 0 ≤ w s) (Q : Finset T) (E : T → Matrix I J ι → Prop) :
    2 * ∑ S ∈ Q, mass w (E S) - ∑ S ∈ Q, ∑ S' ∈ Q, mass w (fun X => E S X ∧ E S' X) ≤
      mass w fun X => ∃ S ∈ Q, E S X := by
  have h1 : ∑ S ∈ Q, mass w (E S) =
      ∑ X : Matrix I J ι, ∑ S ∈ Q, if E S X then ∏ i, ∏ j, w (X i j) else 0 := sum_comm
  have h2 : (∑ S ∈ Q, ∑ S' ∈ Q, mass w fun X => E S X ∧ E S' X) =
      ∑ X : Matrix I J ι, ∑ S ∈ Q, ∑ S' ∈ Q, if E S X ∧ E S' X then ∏ i, ∏ j, w (X i j) else 0 := by
    refine (sum_congr rfl fun S _ => sum_comm).trans (sum_comm.trans ?_)
    exact Fintype.sum_congr _ _ fun X => sum_congr rfl fun S _ => sum_congr rfl fun S' _ => ite_iff Iff.rfl _
  rw [h1, h2, mul_sum, ← sum_sub_distrib]
  clear h1 h2
  refine sum_le_sum fun X _ => ?_
  beta_reduce
  set u := ∏ i, ∏ j, w (X i j)
  have hu : 0 ≤ u := prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _
  set R := Q.filter fun S => E S X
  have h2 : (∑ S ∈ Q, if E S X then u else 0) = R.card * u := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h3 : (∑ S ∈ Q, ∑ S' ∈ Q, if E S X ∧ E S' X then u else 0) = R.card * (R.card * u) := by
    have h4 : ∀ S ∈ Q, (∑ S' ∈ Q, if E S X ∧ E S' X then u else 0) = if E S X then R.card * u else 0 := by
      intro S _
      by_cases h : E S X
      · simp only [h, true_and, ite_true]
        exact h2
      · simp only [h, false_and, ite_false, sum_const_zero]
    rw [sum_congr rfl h4, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [h2, h3]
  by_cases h : ∃ S ∈ Q, E S X
  · rw [ite_eq_left h]
    nlinarith [mul_nonneg (sq_nonneg ((R.card : ℝ) - 1)) hu]
  · rw [ite_eq_right h]
    have h5 : R.card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun S hS hE => h ⟨S, hS, hE⟩
    simp [h5]

/-- The sum over all sets of a power of the distance to a fixed set. -/
theorem sum_symmDiff {m : ℕ} (S : Finset (Fin m)) (r : ℝ) :
    ∑ S' : Finset (Fin m), r ^ (symmDiff S' S).card = (1 + r) ^ m := by
  have h := Fintype.sum_pow_mul_eq_add_pow (Fin m) r 1
  simp only [one_pow, mul_one, Fintype.card_fin] at h
  rw [add_comm, ← h]
  exact Fintype.sum_equiv (symmDiff_left_involutive S).toPerm _ _ fun _ => rfl

/-- If the events for sets of `d` rows have probability `A` and each further row costs a factor `p^n`, then some
event occurs with probability about `binom(m,d) A`. -/
theorem mass_exists_set_ge {m n d : ℕ} (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (E : Finset (Fin m) → Matrix (Fin m) (Fin n) ι → Prop) (A p : ℝ) (hA : 0 ≤ A) (hp : 0 ≤ p)
    (h1 : ∀ S, S.card = d → mass w (E S) = A)
    (h2 : ∀ S S', S.card = d → S'.card = d → mass w (fun X => E S X ∧ E S' X) ≤ A * (p ^ n) ^ (S' \ S).card) :
    m.choose d * A * (2 - (1 + √p ^ n) ^ m) ≤ mass w fun X => ∃ S : Finset (Fin m), S.card = d ∧ E S X := by
  have h3 := mass_exists_ge w hw (powersetCard d (univ : Finset (Fin m))) E
  have h4 : ∑ S ∈ powersetCard d (univ : Finset (Fin m)), mass w (E S) = m.choose d * A := by
    rw [sum_congr rfl fun S hS => h1 S (mem_powersetCard.1 hS).2, sum_const, card_powersetCard, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have h5 : ∀ S ∈ powersetCard d (univ : Finset (Fin m)),
      ∑ S' ∈ powersetCard d (univ : Finset (Fin m)), mass w (fun X => E S X ∧ E S' X) ≤
        A * (1 + √p ^ n) ^ m := by
    intro S hS
    have hS' := (mem_powersetCard.1 hS).2
    rw [← sum_symmDiff S, mul_sum]
    refine (sum_le_sum fun S' h' => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S' _ _ =>
      mul_nonneg hA (pow_nonneg (pow_nonneg (Real.sqrt_nonneg p) n) _))
    have h6 := (mem_powersetCard.1 h').2
    refine (h2 S S' hS' h6).trans_eq ?_
    have h7 : (symmDiff S' S).card = 2 * (S' \ S).card := by
      rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff,
        card_sdiff_comm (hS'.trans h6.symm)]
      ring
    rw [h7, pow_mul, ← pow_mul (√p) n 2, mul_comm n 2, pow_mul (√p) 2 n, Real.sq_sqrt hp]
  have h6 := sum_le_sum h5
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
  rw [h4] at h3
  have h7 : (mass w fun X => ∃ S ∈ powersetCard d (univ : Finset (Fin m)), E S X) ≤
      mass w fun X => ∃ S : Finset (Fin m), S.card = d ∧ E S X :=
    mass_mono w hw fun X ⟨S, hS, h⟩ => ⟨S, (mem_powersetCard.1 hS).2, h⟩
  linarith

theorem card_union_eq {m : ℕ} (S S' : Finset (Fin m)) : (S ∪ S').card = S.card + (S' \ S).card := by
  rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]

/-- Zero rows, for every number of rows. -/
theorem tail_ge_zero_rows (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (m n k : ℕ) :
    m.choose k * (zeroMass a w ^ k) ^ n * (2 - (1 + √(largest w) ^ n) ^ m) ≤ tail a w m n k := by
  have hw' := fun s => (hw s).le
  have hz := zeroMass_nonneg a w hw'
  have hzp := zeroMass_le a ha w hw'
  refine (mass_exists_set_ge w hw' (fun S (X : Matrix (Fin m) (Fin n) ι) => ∀ i ∈ S, ∀ j, a (X i j) = 0)
    ((zeroMass a w ^ k) ^ n) (largest w) (by positivity) (hz.trans hzp) ?_ ?_).trans ?_
  · intro S hS
    rw [mass_zero_rows a w hs S, hS, Fintype.card_fin]
  · intro S S' hS _
    have h : (mass w fun X : Matrix (Fin m) (Fin n) ι =>
        (∀ i ∈ S, ∀ j, a (X i j) = 0) ∧ ∀ i ∈ S', ∀ j, a (X i j) = 0) ≤
        mass w fun X : Matrix (Fin m) (Fin n) ι => ∀ i ∈ S ∪ S', ∀ j, a (X i j) = 0 :=
      mass_mono w hw' fun X h i hi => (mem_union.1 hi).elim (h.1 i) (h.2 i)
    refine h.trans ?_
    rw [mass_zero_rows a w hs, Fintype.card_fin, card_union_eq, hS, pow_add, mul_pow, ← pow_mul (largest w),
      mul_comm n, pow_mul (largest w)]
    gcongr
  · rw [tail_eq_mass]
    refine mass_mono w hw' fun X ⟨S, hS, h⟩ => ?_
    rw [← hS]
    exact rank_of_zero_rows a X S h

/-- Equal rows. Two sets of more than half of the rows meet. -/
theorem tail_ge_equal_rows (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (m n k : ℕ) (hk : m < 2 * (k + 1)) :
    m.choose (k + 1) * (∑ s, w s ^ (k + 1)) ^ n * (2 - (1 + √(largest w) ^ n) ^ m) ≤ tail a w m n k := by
  have hw' := fun s => (hw s).le
  have hc : ∀ d, 0 ≤ ∑ s, w s ^ d := fun d => sum_nonneg fun s _ => pow_nonneg (hw' s) d
  have hl : 0 ≤ largest w := Real.iSup_nonneg hw'
  refine (mass_exists_set_ge w hw' (fun S (X : Matrix (Fin m) (Fin n) ι) => ∀ i ∈ S, ∀ i' ∈ S, X i = X i')
    ((∑ s, w s ^ (k + 1)) ^ n) (largest w) (pow_nonneg (hc _) n) hl ?_ ?_).trans ?_
  · intro S hS
    obtain ⟨i₀, hi⟩ := card_pos.1 (by omega : 0 < S.card)
    rw [← hS]
    have h := mass_equal_rows (J := Fin n) w hs S i₀ hi
    rw [Fintype.card_fin] at h
    rw [← h]
    congr 1
    funext X
    exact propext ⟨fun h i hi' => h i hi' i₀ hi, fun h i h1 i' h2 => (h i h1).trans (h i' h2).symm⟩
  · intro S S' hS hS'
    have h0 : (S ∩ S').Nonempty := by
      rw [← card_pos]
      have h1 := card_union_add_card_inter S S'
      have h2 : (S ∪ S').card ≤ m := by simpa using (S ∪ S').card_le_univ
      omega
    obtain ⟨i₀, hi⟩ := h0
    obtain ⟨hi1, hi2⟩ := mem_inter.1 hi
    have h : (mass w fun X : Matrix (Fin m) (Fin n) ι =>
        (∀ i ∈ S, ∀ i' ∈ S, X i = X i') ∧ ∀ i ∈ S', ∀ i' ∈ S', X i = X i') ≤
        mass w fun X : Matrix (Fin m) (Fin n) ι => ∀ i ∈ S ∪ S', X i = X i₀ :=
      mass_mono w hw' fun X h i hi => (mem_union.1 hi).elim (fun h' => h.1 i h' i₀ hi1) fun h' => h.2 i h' i₀ hi2
    refine h.trans ?_
    rw [mass_equal_rows w hs _ i₀ (mem_union_left _ hi1), Fintype.card_fin, card_union_eq, hS, ← pow_mul (largest w),
      mul_comm n, pow_mul (largest w), ← mul_pow, mul_comm (∑ s, w s ^ (k + 1))]
    exact pow_le_pow_left₀ (hc _) (collision_add_le w hw' (k + 1) _) n
  · rw [tail_eq_mass]
    refine mass_mono w hw' fun X ⟨S, hS, h⟩ => ?_
    obtain ⟨i₀, hi⟩ := card_pos.1 (by omega : 0 < S.card)
    have := rank_of_equal_rows a X S i₀ hi fun i h' => h i h' i₀ hi
    omega

/-- Both binomial coefficients are at least `2^n / (2 (n+1))`. -/
theorem half_choose (n : ℕ) (hn : 2 ≤ n) :
    2 ^ n ≤ 2 * (n + 1) * n.choose (n / 2) ∧ 2 ^ n ≤ 2 * (n + 1) * n.choose (n / 2 + 1) := by
  have h1 : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
    rw [← Nat.sum_range_choose n]
    exact (sum_le_sum fun i _ => Nat.choose_le_middle i n).trans_eq (by simp)
  have h2 := Nat.choose_succ_right_eq n (n / 2)
  have h3 : n.choose (n / 2) ≤ 2 * n.choose (n / 2 + 1) := by
    have h4 : n.choose (n / 2) * (n / 2 + 1) ≤ (2 * n.choose (n / 2 + 1)) * (n / 2 + 1) := by
      rw [mul_assoc, h2, ← mul_assoc, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right h4 (by omega)
  constructor <;> nlinarith

/-- The factor `(1 + √p^n)^n` tends to one. Here is all that is needed. -/
theorem eventually_factor (p : ℝ) (hp' : p < 1) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ 2 - (1 + √p ^ n) ^ n := by
  have h0 := Real.sqrt_nonneg p
  have h1 : √p < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hp'
  have h2 := tendsto_self_mul_const_pow_of_lt_one h0 h1
  have h3 : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  filter_upwards [h2.eventually_lt_const h3] with n hn
  have h4 : (1 + √p ^ n) ^ n ≤ Real.exp (n * √p ^ n) := by
    rw [Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h5 : Real.exp (n * √p ^ n) ≤ 3 / 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    exact hn.le
  linarith

/-- The bound of Proposition 16.5 without logarithms. -/
theorem half_corank_mul [Nontrivial ι] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) :
    ∀ᶠ n : ℕ in atTop, 2 ^ n * base a w (n / 2) ^ n ≤ 4 * (n + 1) * tail a w n n (n / 2) := by
  filter_upwards [eventually_factor (largest w) (largest_lt_one w hw hs),
    eventually_ge_atTop 2] with n hn hn2
  have hz := zeroMass_nonneg a w fun s => (hw s).le
  have h1 := tail_ge_zero_rows a ha w hw hs n n (n / 2)
  have h2 := tail_ge_equal_rows a w hw hs n n (n / 2) (by omega)
  obtain ⟨h3, h4⟩ := half_choose n hn2
  have key : ∀ A c : ℝ, 0 ≤ A → (2 : ℝ) ^ n ≤ 2 * (n + 1) * c →
      c * A * (2 - (1 + √(largest w) ^ n) ^ n) ≤ tail a w n n (n / 2) →
      2 ^ n * A ≤ 4 * (n + 1) * tail a w n n (n / 2) := by
    intro A c hA h5 h6
    have hc : 0 ≤ c := by
      by_contra hc
      have : (0 : ℝ) < 2 ^ n := by positivity
      have : 2 * ((n : ℝ) + 1) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    have h7 : c * A * (1 / 2) ≤ tail a w n n (n / 2) := (mul_le_mul_of_nonneg_left hn (mul_nonneg hc hA)).trans h6
    calc 2 ^ n * A ≤ 2 * (n + 1) * c * A := mul_le_mul_of_nonneg_right h5 hA
      _ = 4 * (n + 1) * (c * A * (1 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  rcases max_cases (zeroMass a w ^ (n / 2)) (∑ s, w s ^ (n / 2 + 1)) with h | h
  · rw [base, h.1]
    exact key _ _ (by positivity) (by exact_mod_cast h3) h1
  · rw [base, h.1]
    exact key _ _ (pow_nonneg (collision_pos w hw _).le n) (by exact_mod_cast h4) h2

/-- The first assertion of Proposition 16.5. -/
theorem half_corank [Nontrivial ι] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      n * Real.log (base a w (n / 2)) + n * Real.log 2 - C * Real.log n ≤ Real.log (tail a w n n (n / 2)) := by
  refine ⟨3, ?_⟩
  filter_upwards [half_corank_mul a ha w hw hs, eventually_ge_atTop 4] with n hn hn4
  have hb := base_pos a w hw (n / 2)
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have h0 : 0 < 2 ^ n * base a w (n / 2) ^ n := by positivity
  have ht : 0 < tail a w n n (n / 2) := pos_of_mul_pos_right (h0.trans_le hn) (by positivity)
  have h1 : 2 ^ n * base a w (n / 2) ^ n ≤ (n : ℝ) ^ 3 * tail a w n n (n / 2) := by
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ ht.le)
    have h16 : (16 : ℝ) ≤ n * n := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h16 (by linarith : (0 : ℝ) ≤ n)]
  have h2 := Real.log_le_log h0 h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ht.ne', Real.log_pow, Real.log_pow,
    Real.log_pow] at h2
  push_cast at h2
  linarith

/-- The second assertion of Proposition 16.5. -/
theorem no_common_error [Nontrivial ι] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) :
    ¬∃ r : ℕ → ℝ, Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ n - 1 →
        |Real.log (tail a w n n k) - n * Real.log (base a w k)| ≤ r n := by
  rintro ⟨r, hr, h⟩
  obtain ⟨C, hC⟩ := half_corank a ha w hw hs
  have h1 : Tendsto (fun n : ℕ => r n / n + C * (Real.log n / n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    simpa using hr.add (h2.const_mul C)
  have h3 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, h4, h5, h6, h7⟩ := (h.and (hC.and ((h1.eventually_lt_const h3).and (eventually_ge_atTop 2)))).exists
  have h8 := (le_abs_self _).trans (h4 (n / 2) (by omega) (by omega))
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h9 : n * Real.log 2 ≤ r n + C * Real.log n := by linarith
  have h10 : Real.log 2 ≤ r n / n + C * (Real.log n / n) := by
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ hn]
    linarith
  linarith

end FiniteMath.LawEvery
