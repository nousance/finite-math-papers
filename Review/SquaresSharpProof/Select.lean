module

public import Review.SquaresSharpProof.Crowd

@[expose] public section

/-! # The third row in the paper's strength -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt MarginMatch
open scoped Classical

/-- The positions k distinct from i and j whose common divisor is too large. -/
def Few {n : ℕ} (u : Fin n → ℤ) : Prop := ∀ i j, i ≠ j →
  (#{k | k ≠ i ∧ k ≠ j ∧ Real.sqrt n < Real.log (Int.gcd (u i - u j) (u i - u k))} : ℝ) ≤ 5 * (Real.sqrt n * Real.log n ^ 21)

theorem few_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun _ _ _ X => ∃ u, SquaresLn.Rel X u ∧ ¬ Few u := by
  obtain ⟨n₂, H2⟩ := sizes 1000 (by norm_num)
  refine negl_mono (crowd_rare hη hη1) (max n₂ 2) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨u, hu, hF⟩ := hE
  refine ⟨u, hu, ?_⟩
  by_contra hc
  push Not at hc
  apply hF
  intro i j ij
  obtain ⟨l0, -, l2, -⟩ := H2 n (by omega)
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨v, hv, -, -, vb, vu⟩ := SquaresLn.vectors (by omega) reg (core_good n0 ha core)
  have inj := SquaresLn.rel_injective (by omega) reg (core_good n0 ha core) hu
  have ne : u i ≠ u j := fun h => ij (inj h)
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  have N0 : (u i - u j).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (sub_ne_zero.2 ne)
  have NB : Real.log ((u i - u j).natAbs : ℕ) ≤ 2 * n * l := by
    obtain ⟨e, he, h⟩ := vu u hu
    have h2 := vb i j
    have h3 : (((u i - u j).natAbs : ℕ) : ℝ) = |((v i - v j : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, h i j]
      rcases he with rfl | rfl <;> simp
      exact abs_sub_comm _ _
    rw [hl, Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero N0), h3]
    exact h2
  rw [← hl] at l0 l2 ⊢
  have l1 : 1 ≤ l := by linarith
  have lp : 0 < l := by linarith
  have rl : l ^ 20 ≤ r0 n := by rw [hl]; exact Nat.le_ceil _
  have ru : (r0 n : ℝ) ≤ l ^ 20 + 1 := by rw [hl]; exact (Nat.ceil_lt_add_one (by rw [← hl]; positivity)).le
  have r1 : 1 ≤ r0 n := by
    have : (1 : ℝ) ≤ r0 n := (one_le_pow₀ l1).trans rl
    exact_mod_cast this
  have ex : ∃ t, n < r0 n * 2 ^ t := ⟨n, lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ r1)⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = Nat.find ex := ⟨_, rfl⟩
  have t1 : n < r0 n * 2 ^ t₀ := by rw [ht₀]; exact Nat.find_spec ex
  have t2 : ∀ t < t₀, r0 n * 2 ^ t ≤ n := fun t ht => not_lt.1 (Nat.find_min ex (by rw [← ht₀]; exact ht))
  let B : ℕ → ℝ := fun t => max 0 (VV n (r0 n * 2 ^ t) * (1 + Real.log (VV n (r0 n * 2 ^ t))))
  have sz := size_sum (a := u) (i := i) (j := j) ne r1 t1 (B := B) (fun t => le_max_left _ _) fun t ht => by
    have := hc (r0 n * 2 ^ t) (Nat.le_mul_of_pos_right _ (by positivity)) (t2 t ht)
    exact fun S E h => (this S E h).trans (le_max_right _ _)
  have band : ∀ t ∈ range t₀, 2 * ((r0 n * 2 ^ t : ℕ) : ℝ) * B t ≤ 4 * (n * l ^ 9) := by
    intro t ht
    obtain ⟨r, hr⟩ : ∃ r, r = r0 n * 2 ^ t := ⟨_, rfl⟩
    have rn : r ≤ n := hr ▸ t2 t (mem_range.1 ht)
    have r1' : 1 ≤ r := by rw [hr]; exact Nat.mul_pos r1 (by positivity)
    have rp : (0 : ℝ) < r := by exact_mod_cast r1'
    have rl' : l ^ 20 ≤ r := rl.trans (by rw [hr]; exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity))
    show 2 * ((r0 n * 2 ^ t : ℕ) : ℝ) * max 0 (VV n (r0 n * 2 ^ t) * (1 + Real.log (VV n (r0 n * 2 ^ t)))) ≤ _
    rw [← hr]
    obtain ⟨V, hV⟩ : ∃ V, V = VV n r := ⟨_, rfl⟩
    have Ve : V = n * l ^ 8 / r := by rw [hV, hl]; rfl
    have V1 : 1 ≤ V := by
      rw [Ve, le_div_iff₀ rp, one_mul]
      have : (r : ℝ) ≤ n := by exact_mod_cast rn
      exact this.trans (le_mul_of_one_le_right nr.le (one_le_pow₀ l1))
    have Vn : V ≤ n := by
      rw [Ve, div_le_iff₀ rp]
      refine mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_right₀ l1 (by norm_num)) rl') nr.le
    have lV : Real.log V ≤ l := by rw [hl]; exact Real.log_le_log (by linarith) Vn
    have lV0 : 0 ≤ Real.log V := Real.log_nonneg V1
    rw [← hV, max_eq_right (by positivity)]
    calc 2 * (r : ℝ) * (V * (1 + Real.log V)) = 2 * (n * l ^ 8) * (1 + Real.log V) := by rw [Ve]; field_simp
      _ ≤ 2 * (n * l ^ 8) * (2 * l) := by gcongr; linarith
      _ = _ := by ring
  have t3 : (t₀ : ℝ) ≤ 3 * l := by
    by_cases h : t₀ = 0
    · rw [h]; push_cast; positivity
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h1 : 2 ^ s ≤ n := le_trans (Nat.le_mul_of_pos_left _ r1) (t2 s (by omega))
    have h2 : (s : ℝ) * Real.log 2 ≤ l := by
      rw [hl, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have := Real.log_two_gt_d9
    rw [hs]; push_cast
    nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have tot : ∑ k, Real.log (Int.gcd (u i - u j) (u i - u k)) ≤ 5 * (n * l ^ 21) := by
    refine sz.trans ?_
    have a1 : (r0 n : ℝ) * Real.log ((u i - u j).natAbs : ℕ) ≤ (l ^ 20 + 1) * (2 * n * l) := by
      have : 0 ≤ Real.log ((u i - u j).natAbs : ℕ) := Real.log_natCast_nonneg _
      gcongr
    have a2 : ∑ t ∈ range t₀, 2 * ((r0 n * 2 ^ t : ℕ) : ℝ) * B t ≤ t₀ * (4 * (n * l ^ 9)) := by
      refine (sum_le_sum band).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
    have a3 : (t₀ : ℝ) * (4 * (n * l ^ 9)) ≤ 3 * l * (4 * (n * l ^ 9)) := by gcongr
    have b1 : l ≤ l ^ 21 := le_self_pow₀ l1 (by norm_num)
    have b2 : 12 * l ^ 10 ≤ l ^ 21 := by
      calc 12 * l ^ 10 ≤ l * l ^ 10 := by gcongr; linarith
        _ = l ^ 11 := by ring
        _ ≤ _ := pow_le_pow_right₀ l1 (by norm_num)
    have c1 : (n : ℝ) * l ≤ n * l ^ 21 := by gcongr
    have c2 : (n : ℝ) * (12 * l ^ 10) ≤ n * l ^ 21 := by gcongr
    calc _ ≤ (l ^ 20 + 1) * (2 * n * l) + 3 * l * (4 * (n * l ^ 9)) := by linarith
      _ = 2 * (n * l ^ 21) + 2 * (n * l) + n * (12 * l ^ 10) := by ring
      _ ≤ _ := by linarith
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 nr
  refine le_of_mul_le_mul_right ?_ sn
  calc _ = ∑ _k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ Real.sqrt n < Real.log (Int.gcd (u i - u j) (u i - u k))), Real.sqrt n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ Real.sqrt n < Real.log (Int.gcd (u i - u j) (u i - u k))), Real.log (Int.gcd (u i - u j) (u i - u k)) :=
        sum_le_sum fun k hk => (mem_filter.1 hk).2.2.2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => Real.log_natCast_nonneg _
    _ ≤ _ := tot
    _ = _ := by
        have : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt nr.le).symm
        conv_lhs => rw [this]
        ring

/-- The same for the transpose. -/
theorem few_right {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun _ _ _ X => ∃ u, SquaresLn.Rel (SquaresLn.tr X) u ∧ ¬ Few u := by
  obtain ⟨c, c0, n₀, h⟩ := few_rare hη hη1
  refine ⟨c, c0, n₀, fun n hn p p1 p2 a ha => le_trans (le_of_eq ?_) (h n hn p p1 p2 a ha)⟩
  refine Eq.trans ?_ (pr_tr fun X => Core p X ∧ ∃ u, SquaresLn.Rel X u ∧ ¬ Few u)
  show prob n a _ = prob n a _
  congr 1
  funext X
  exact propext ⟨fun h => ⟨core_tr h.1, h.2⟩, fun h => ⟨core_tr h.1, h.2⟩⟩

end SquaresSh
