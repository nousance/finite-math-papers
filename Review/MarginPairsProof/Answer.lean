module

public import Review.MarginPairsProof.Singular

@[expose] public section

/-! # Proposition 10.1 -/

noncomputable section
namespace MarginPairs
open Finset MarginLowRank.Answer Filter
open scoped Real Classical Topology

theorem few_rows (cgm : DenseEnumeration) (s : ℕ) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (ρ : Fin s ↪ Fin m) (x : Fin s → Fin n → Bool), (∀ i, #{j | x i j = true} = a) →
          |(n.choose a : ℝ) ^ s * pr m n a c (fun X => ∀ i, X (ρ i) = x i) /
            Real.exp (1 / (2 * m) * (n * s - (p * (1 - p))⁻¹ *
              ∑ j, ((#{i | x i j = true} : ℝ) - p * s) ^ 2)) - 1| ≤ δ := by
  obtain ⟨n₀, h0⟩ := few_log cgm s hl hη (show 0 < min (δ / 2) (1 / 2) by positivity)
  refine ⟨n₀, fun m n hn hm hmn p p1 p2 a c ha hc ρ x hx => ?_⟩
  obtain ⟨b0, h1, h2⟩ := h0 m n hn hm hmn p p1 p2 a c ha hc ρ x hx
  have e : tilt p m x = 1 / (2 * m) * (n * s - (p * (1 - p))⁻¹ *
      ∑ j, ((#{i | x i j = true} : ℝ) - p * s) ^ 2) := by
    unfold tilt dev
    congr 3
    apply sum_congr rfl; intro j _
    rw [sum_sub_distrib, ones (fun i => x i j)]
    push_cast; simp; ring
  rw [← e]
  exact log_ratio (by positivity) (Real.exp_pos _) hδ le_rfl (by rwa [Real.log_exp])

theorem equal_rows (cgm : DenseEnumeration) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ i i' : Fin m, i ≠ i' →
        0 < pr m n a c (fun X => X i = X i') ∧
        |pr m n a c (fun X => X i = X i') / (Real.exp (-(n / m)) / n.choose a) - 1| ≤ δ := by
  obtain ⟨n₀, h0⟩ := pair_near cgm hl hη (show 0 < min (δ / 2) (1 / 2) by positivity)
  refine ⟨n₀, fun m n hn hm hmn p p1 p2 a c ha hc i i' hi => ?_⟩
  obtain ⟨h1, h2⟩ := h0 m n hn hm hmn p p1 p2 a c ha hc i' i hi.symm (fun x => x) (-(n / m))
    fun x hx => ⟨hx, tilt_equal (by linarith) (by linarith) ha hx⟩
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  exact ⟨h1, log_ratio h1 (by positivity) hδ le_rfl h2⟩

theorem complementary_rows (cgm : DenseEnumeration) {lam δ : ℝ} (hl : 0 < lam) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n →
      ∀ a c : ℕ, (a : ℝ) = 1 / 2 * n → (c : ℝ) = 1 / 2 * m → ∀ i i' : Fin m, i ≠ i' →
        0 < pr m n a c (fun X => X i = fun j => !X i' j) ∧
        |pr m n a c (fun X => X i = fun j => !X i' j) / (Real.exp (n / m) / n.choose a) - 1| ≤ δ := by
  obtain ⟨n₀, h0⟩ := pair_near cgm hl (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 0 < min (δ / 2) (1 / 2) by positivity)
  refine ⟨n₀, fun m n hn hm hmn a c ha hc i i' hi => ?_⟩
  obtain ⟨h1, h2⟩ := h0 m n hn hm hmn (1 / 2) le_rfl (by norm_num) a c ha hc i' i hi.symm
    (fun x j => !x j) (n / m) fun x hx => ⟨ones_opposite ha hx, tilt_opposite x⟩
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  exact ⟨h1, log_ratio h1 (by positivity) hδ le_rfl h2⟩

/-- The binomial coefficient beats any fixed power of n. -/
lemma power_small {κ K : ℝ} (hκ : 0 < κ) (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K * (n : ℝ) ^ 4 ≤ Real.exp (κ * n) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hκ)
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show 0 < κ ^ 4 / K by positivity)))
  refine ⟨n₀, fun n hn => ?_⟩
  have := h0 n hn
  simp only [Function.comp] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) hK, mul_pow] at this
  have k4 : 0 < κ ^ 4 := by positivity
  nlinarith

set_option maxHeartbeats 800000 in
theorem singular_lower (cgm : DenseEnumeration) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        (1 - δ) * (m.choose 2 *
          (Real.exp (-(n / m)) + if p = 1 / 2 then Real.exp (n / m) else 0) / n.choose a) ≤
        pr m n a c (fun X => 1 ≤ deficiency X) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun m n _ _ _ p p1 p2 => by exfalso; linarith⟩
  obtain ⟨n₁, h1⟩ := equal_rows cgm hl hη (show 0 < δ / 2 by positivity)
  obtain ⟨n₂, h2⟩ := complementary_rows cgm hl (show 0 < δ / 2 by positivity)
  obtain ⟨C, C0, n₃, h3⟩ := two_links cgm hl hη
  obtain ⟨κ, κ0, n₄, h4⟩ := MarginLower.choose_growth hη hη1
  obtain ⟨n₅, h5⟩ := power_small κ0 (show 0 < C / (δ / 2 * Real.exp (-(1 / lam))) by positivity)
  obtain ⟨n₆, h6⟩ := exists_nat_ge (3 / lam)
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ 1))))), ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have m3 : 3 ≤ m := by
    have : (3 : ℝ) ≤ m := by
      rw [div_le_iff₀ hl] at h6
      have : (n₆ : ℝ) ≤ n := by exact_mod_cast (by omega : n₆ ≤ n)
      nlinarith
    exact_mod_cast this
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have G := h4 n a (by omega) p p1 p2 ha
  have b0 : (0 : ℝ) < n.choose a := lt_of_lt_of_le (Real.exp_pos _) G
  -- the family of links
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-((n : ℝ) / m)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = if p = 1 / 2 then Real.exp ((n : ℝ) / m) else 0 := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; positivity
  have F0 : 0 ≤ F := by rw [hF]; split_ifs <;> positivity
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin m × Fin m), J = univ.filter (fun q => q.1 < q.2) := ⟨_, rfl⟩
  have cJ : #J = m.choose 2 := by
    rw [hJ, Fintype.card_product_filter_lt, Fintype.card_fin]
  obtain ⟨T, hT⟩ : ∃ T : Finset Bool, T = if p = 1 / 2 then univ else {false} := ⟨_, rfl⟩
  have cT : #T ≤ 2 := by rw [hT]; split_ifs <;> simp
  have U := union_lower (m := m) (n := n) (a := a) (c := c) (J ×ˢ T) (fun l X => Holds l X)
  have sing : pr m n a c (fun X => ∃ l ∈ J ×ˢ T, Holds l X) ≤ pr m n a c (fun X => 1 ≤ deficiency X) := by
    apply pr_mono
    rintro X hX ⟨l, hl, h⟩
    rw [mem_product, hJ, mem_filter] at hl
    exact link_singular m3 hX hl.1.2.ne h
  -- single links
  have lowE : ∀ q ∈ J, (1 - δ / 2) * (E / n.choose a) ≤ pr m n a c (fun X => Holds (q, false) X) := by
    intro q hq
    rw [hJ, mem_filter] at hq
    have h := (h1 m n (by omega) hm hmn p p1 p2 a c ha hc q.2 q.1 hq.2.ne').2
    rw [← hE] at h
    have := (abs_le.1 h).1
    have h' : 1 - δ / 2 ≤ pr m n a c (fun X => X q.2 = X q.1) / (E / n.choose a) := by linarith
    rw [le_div_iff₀ (by positivity)] at h'
    refine h'.trans (pr_mono fun X _ h => ?_)
    unfold Holds; rw [h]; funext j; simp [flip]
  have lowF : p = 1 / 2 → ∀ q ∈ J, (1 - δ / 2) * (F / n.choose a) ≤
      pr m n a c (fun X => Holds (q, true) X) := by
    intro hp q hq
    subst hp
    rw [hJ, mem_filter] at hq
    have h := (h2 m n (by omega) hm hmn a c ha hc q.2 q.1 hq.2.ne').2
    rw [ite_eq_left rfl] at hF
    rw [← hF] at h
    have Fp : 0 < F := by rw [hF]; positivity
    have := (abs_le.1 h).1
    have h' : 1 - δ / 2 ≤ pr m n a c (fun X => X q.2 = fun j => !X q.1 j) / (F / n.choose a) := by linarith
    rw [le_div_iff₀ (by positivity)] at h'
    refine h'.trans (pr_mono fun X _ h => ?_)
    unfold Holds; rw [h]; funext j; simp [flip]
  have single : (1 - δ / 2) * (m.choose 2 * (E + F) / n.choose a) ≤
      ∑ l ∈ J ×ˢ T, pr m n a c (fun X => Holds l X) := by
    rw [sum_product]
    have : ∀ q ∈ J, (1 - δ / 2) * ((E + F) / n.choose a) ≤ ∑ σ ∈ T, pr m n a c (fun X => Holds (q, σ) X) := by
      intro q hq
      by_cases hp : p = 1 / 2
      · rw [hT, ite_eq_left hp, Fintype.sum_bool]
        have := lowE q hq
        have := lowF hp q hq
        rw [add_div, mul_add]; linarith
      · rw [hT, ite_eq_right hp, sum_singleton]
        have := lowE q hq
        rw [ite_eq_right hp] at hF
        rw [hF, add_zero]; exact this
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ _ this)
    rw [cJ, nsmul_eq_mul]; ring
  -- double links
  have double : ∑ k ∈ J ×ˢ T, ∑ l ∈ J ×ˢ T with l ≠ k, pr m n a c (fun X => Holds k X ∧ Holds l X) ≤
      (m : ℝ) ^ 4 * (C / (n.choose a : ℝ) ^ 2) := by
    have cI : #(J ×ˢ T) ≤ m ^ 2 := by
      rw [card_product, cJ]
      have : 2 * m.choose 2 ≤ m ^ 2 := by
        rw [Nat.choose_two_right]
        have := Nat.mul_div_le (m * (m - 1)) 2
        nlinarith [Nat.sub_le m 1]
      nlinarith
    have cI' : (#(J ×ˢ T) : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast cI
    have inner : ∀ k ∈ J ×ˢ T, ∑ l ∈ J ×ˢ T with l ≠ k, pr m n a c (fun X => Holds k X ∧ Holds l X) ≤
        (m : ℝ) ^ 2 * (C / (n.choose a : ℝ) ^ 2) := by
      intro k hk
      have : ∀ l ∈ (J ×ˢ T).filter (· ≠ k), pr m n a c (fun X => Holds k X ∧ Holds l X) ≤
          C / (n.choose a : ℝ) ^ 2 := by
        intro l hl
        rw [mem_filter, mem_product, hJ, mem_filter] at hl
        rw [mem_product, hJ, mem_filter] at hk
        exact h3 m n (by omega) hm hmn p p1 p2 a c ha hc k l hk.1.2 hl.1.1.2 hl.2.symm
      refine (sum_le_card_nsmul _ _ _ this).trans ?_
      rw [nsmul_eq_mul]
      have : (#((J ×ˢ T).filter (· ≠ k)) : ℝ) ≤ #(J ×ˢ T) := by exact_mod_cast card_filter_le _ _
      have := this.trans cI'
      gcongr
    refine (sum_le_card_nsmul _ _ _ inner).trans ?_
    rw [nsmul_eq_mul]
    calc _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (C / (n.choose a : ℝ) ^ 2)) := by gcongr
      _ = _ := by ring
  have small : (m : ℝ) ^ 4 * (C / (n.choose a : ℝ) ^ 2) ≤ δ / 2 * (m.choose 2 * (E + F) / n.choose a) := by
    have El : Real.exp (-(1 / lam)) ≤ E := by
      rw [hE]
      apply Real.exp_le_exp.2
      have : (n : ℝ) / m ≤ 1 / lam := by rw [div_le_div_iff₀ m0 hl]; linarith
      linarith
    have ch : (1 : ℝ) ≤ m.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
    have P := (h5 n (by omega)).trans G
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at P
    calc (m : ℝ) ^ 4 * (C / (n.choose a : ℝ) ^ 2) ≤ (n : ℝ) ^ 4 * (C / (n.choose a : ℝ) ^ 2) := by gcongr
      _ = (C * (n : ℝ) ^ 4) / (n.choose a : ℝ) ^ 2 := by ring
      _ ≤ (n.choose a * (δ / 2 * Real.exp (-(1 / lam)))) / (n.choose a : ℝ) ^ 2 := by gcongr
      _ = δ / 2 * (1 * (Real.exp (-(1 / lam)) + 0) / n.choose a) := by field_simp; ring
      _ ≤ _ := by gcongr
  rw [← hE, ← hF]
  have : (1 - δ) * (m.choose 2 * (E + F) / n.choose a) =
    (1 - δ / 2) * (m.choose 2 * (E + F) / n.choose a) - δ / 2 * (m.choose 2 * (E + F) / n.choose a) := by ring
  rw [this]
  have U' : ∑ l ∈ J ×ˢ T, pr m n a c (fun X => Holds l X) -
      ∑ k ∈ J ×ˢ T, ∑ l ∈ J ×ˢ T with l ≠ k, pr m n a c (fun X => Holds k X ∧ Holds l X) ≤
        pr m n a c (fun X => ∃ l ∈ J ×ˢ T, Holds l X) := by convert U
  calc _ ≤ _ := sub_le_sub (single) (double.trans small)
    _ ≤ _ := U'
    _ ≤ _ := sing

end MarginPairs
