module

public import Review.BallsStripProof.Transfer
public import Review.BallsStripProof.Tail

@[expose] public section

/-! # Comparing two laws, matching two lists, and moving both margins -/

noncomputable section
namespace BallsStrip
open Finset
open scoped Classical

/-! ## Laws with comparable weights -/

section law
variable {ι : Type} (F : Finset ι) (N : ι → ℝ) (A : ι → Prop)

lemma avg_le (G : Finset ι) {q : ℝ} (h : ∀ s ∈ G, ∀ s' ∈ G, q * N s ≤ N s') (H : Finset ι)
    (hH : H ⊆ G) : q * (∑ s ∈ H, N s) * #G ≤ #H * ∑ s ∈ G, N s := by
  calc q * (∑ s ∈ H, N s) * #G = ∑ s ∈ H, ∑ _s' ∈ G, q * N s := by
        simp only [sum_const, nsmul_eq_mul]
        rw [← mul_sum, ← mul_sum]; ring
    _ ≤ ∑ s ∈ H, ∑ s' ∈ G, N s' := sum_le_sum fun s hs => sum_le_sum fun s' hs' => h s (hH hs) s' hs'
    _ = _ := by simp

lemma le_avg (G : Finset ι) {q : ℝ} (h : ∀ s ∈ G, ∀ s' ∈ G, q * N s ≤ N s') (H : Finset ι)
    (hH : H ⊆ G) : q * #H * (∑ s ∈ G, N s) ≤ (∑ s ∈ H, N s) * #G := by
  calc q * #H * (∑ s ∈ G, N s) = ∑ s ∈ H, ∑ s' ∈ G, q * N s' := by
        simp only [sum_const, nsmul_eq_mul]
        rw [← mul_sum]; ring
    _ ≤ ∑ s ∈ H, ∑ _s' ∈ G, N s := sum_le_sum fun s hs => sum_le_sum fun s' hs' => h s' hs' s (hH hs)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The two laws are within the factor q. -/
lemma law_bounds {q : ℝ} (h : ∀ s ∈ F, ∀ s' ∈ F, q * N s ≤ N s') (T : 0 < ∑ s ∈ F, N s) :
    q * ((#{s ∈ F | A s} : ℝ) / #F) ≤ (∑ s ∈ F with A s, N s) / ∑ s ∈ F, N s ∧
    q * ((∑ s ∈ F with A s, N s) / ∑ s ∈ F, N s) ≤ (#{s ∈ F | A s} : ℝ) / #F := by
  have F0 : (0 : ℝ) < #F := by
    have : F.Nonempty := by
      by_contra hh; rw [not_nonempty_iff_eq_empty.1 hh] at T; simp at T
    exact_mod_cast this.card_pos
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ F0 T]
    exact le_avg N F h _ (filter_subset _ _)
  · rw [← mul_div_assoc, div_le_div_iff₀ T F0]
    exact avg_le N F h _ (filter_subset _ _)

set_option maxHeartbeats 1000000 in
lemma law_near (N0 : ∀ s, 0 ≤ N s) {q ε β : ℝ} (q0 : 0 < q) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2) (b0 : 0 ≤ β)
    (b1 : β ≤ 1 / 2) (h : ∀ s ∈ F, ∀ s' ∈ F, q * N s ≤ N s') (T : 0 < ∑ s ∈ F, N s)
    (good : ι → Prop) (hG : ∀ s ∈ F, good s → ∀ s' ∈ F, good s' → (1 - ε) * N s ≤ N s')
    (hb : (#{s ∈ F | ¬ good s} : ℝ) ≤ β * #F) :
    |(∑ s ∈ F with A s, N s) / ∑ s ∈ F, N s - (#{s ∈ F | A s} : ℝ) / #F| ≤
      2 * ε * ((#{s ∈ F | A s} : ℝ) / #F) + (4 + 1 / q) * β := by
  have F0 : (0 : ℝ) < #F := by
    have : F.Nonempty := by
      by_contra hh; rw [not_nonempty_iff_eq_empty.1 hh] at T; simp at T
    exact_mod_cast this.card_pos
  set G := {s ∈ F | good s} with hGd
  have hG' : ∀ s ∈ G, ∀ s' ∈ G, (1 - ε) * N s ≤ N s' := fun s hs s' hs' =>
    hG s (mem_filter.1 hs).1 (mem_filter.1 hs).2 s' (mem_filter.1 hs').1 (mem_filter.1 hs').2
  set H := {s ∈ G | A s} with hH
  have cG : (#G : ℝ) = #F - #{s ∈ F | ¬ good s} := by
    have := card_filter_add_card_filter_not (s := F) good
    rw [← this]; push_cast; ring
  have G1 : (1 - β) * #F ≤ #G := by rw [cG]; linarith
  have G0 : (0 : ℝ) < #G := lt_of_lt_of_le (mul_pos (by linarith) F0) G1
  have badm : q * (∑ s ∈ F with ¬ good s, N s) ≤ β * ∑ s ∈ F, N s := by
    have h1 := avg_le N F h {s ∈ F | ¬ good s} (filter_subset _ _)
    have h2 : (#{s ∈ F | ¬ good s} : ℝ) * ∑ s ∈ F, N s ≤ β * #F * ∑ s ∈ F, N s := by gcongr
    refine le_of_mul_le_mul_right ?_ F0
    linarith
  have badm' : ∑ s ∈ F with ¬ good s, N s ≤ β / q * ∑ s ∈ F, N s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ q0]; linarith
  set P := (∑ s ∈ F with A s, N s) / ∑ s ∈ F, N s with hP
  set Q := (#{s ∈ F | A s} : ℝ) / #F with hQ
  have Q0 : 0 ≤ Q := by positivity
  have Q1 : Q ≤ 1 := by
    rw [hQ, div_le_one F0]; exact_mod_cast card_le_card (filter_subset _ _)
  have hPT : ∑ s ∈ F with A s, N s = P * ∑ s ∈ F, N s := by rw [hP]; field_simp
  have hQF : (#{s ∈ F | A s} : ℝ) = Q * #F := by rw [hQ]; field_simp
  have HA : (#H : ℝ) ≤ Q * #F := by
    rw [← hQF]; exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  have HA' : Q * #F - β * #F ≤ #H := by
    have : #{s ∈ F | A s} ≤ #H + #{s ∈ F | ¬ good s} := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro s hs
      simp only [hH, hGd, mem_union, mem_filter] at hs ⊢
      tauto
    have : (#{s ∈ F | A s} : ℝ) ≤ #H + #{s ∈ F | ¬ good s} := by exact_mod_cast this
    rw [hQF] at this; linarith
  have SA : ∑ s ∈ F with A s, N s ≤ ∑ s ∈ H, N s + ∑ s ∈ F with ¬ good s, N s := by
    refine le_trans ?_ (sum_union_inter (s₁ := H) (s₂ := {s ∈ F | ¬ good s}) (f := N)).le
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => N0 s)
      (le_add_of_nonneg_right (sum_nonneg fun s _ => N0 s))
    intro s hs
    simp only [hH, hGd, mem_union, mem_filter] at hs ⊢
    tauto
  have SA' : ∑ s ∈ H, N s ≤ ∑ s ∈ F with A s, N s :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _)) fun s _ _ => N0 s
  have TG : ∑ s ∈ G, N s ≤ ∑ s ∈ F, N s :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => N0 s
  have TG' : ∑ s ∈ F, N s = ∑ s ∈ G, N s + ∑ s ∈ F with ¬ good s, N s :=
    (sum_filter_add_sum_filter_not F good N).symm
  have u1 := avg_le N G hG' H (filter_subset _ _)
  have l1 := le_avg N G hG' H (filter_subset _ _)
  set T0 := ∑ s ∈ F, N s with hT0
  set SH := ∑ s ∈ H, N s with hSH
  have SH0 : 0 ≤ SH := sum_nonneg fun s _ => N0 s
  have bq : 0 ≤ β / q := by positivity
  rw [abs_le]
  constructor
  · -- lower
    by_cases hQb : Q ≤ β
    · have : 0 ≤ P := div_nonneg (sum_nonneg fun s _ => N0 s) T.le
      have : 0 ≤ 1 / q * β := by positivity
      nlinarith [mul_nonneg e0 Q0]
    · push Not at hQb
      have a1 : (1 - ε) * ((Q - β) * #F) * ((1 - β / q) * T0) ≤ SH * #F := by
        have b1' : (1 - β / q) * T0 ≤ ∑ s ∈ G, N s := by linarith
        have b2 : 0 ≤ ∑ s ∈ G, N s := sum_nonneg fun s _ => N0 s
        calc (1 - ε) * ((Q - β) * #F) * ((1 - β / q) * T0)
            ≤ (1 - ε) * ((Q - β) * #F) * ∑ s ∈ G, N s := by
              refine mul_le_mul_of_nonneg_left b1' ?_
              exact mul_nonneg (by linarith) (mul_nonneg (by linarith) F0.le)
          _ ≤ (1 - ε) * #H * ∑ s ∈ G, N s := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) b2
              linarith
          _ ≤ SH * #G := l1
          _ ≤ SH * #F := by
              refine mul_le_mul_of_nonneg_left ?_ SH0
              exact_mod_cast card_le_card (filter_subset _ _)
      have a2 : (1 - ε) * (Q - β) * (1 - β / q) ≤ P := by
        refine le_of_mul_le_mul_right ?_ (mul_pos T F0)
        calc (1 - ε) * (Q - β) * (1 - β / q) * (T0 * #F) =
            (1 - ε) * ((Q - β) * #F) * ((1 - β / q) * T0) := by ring
          _ ≤ SH * #F := a1
          _ ≤ P * T0 * #F := by rw [← hPT]; gcongr
          _ = _ := by ring
      have a3 : (1 - ε - β / q) * (Q - β) ≤ (1 - ε) * (Q - β) * (1 - β / q) := by
        have : 0 ≤ ε * (β / q) * (Q - β) := mul_nonneg (mul_nonneg e0 bq) (by linarith)
        linarith
      have a4 : (4 + 1 / q) * β = 4 * β + β / q := by ring
      rw [a4]
      nlinarith [mul_nonneg e0 Q0, mul_nonneg bq (sub_nonneg.2 Q1), mul_nonneg e0 b0, mul_nonneg bq b0]
  · -- upper
    have a1 : (1 - ε) * SH * ((1 - β) * #F) ≤ Q * #F * T0 := by
      calc (1 - ε) * SH * ((1 - β) * #F) ≤ (1 - ε) * SH * #G := by
            refine mul_le_mul_of_nonneg_left G1 (mul_nonneg (by linarith) SH0)
        _ ≤ #H * ∑ s ∈ G, N s := u1
        _ ≤ Q * #F * T0 := mul_le_mul HA TG (sum_nonneg fun s _ => N0 s) (by positivity)
    have a2 : (1 - ε) * (1 - β) * (SH / T0) ≤ Q := by
      rw [← mul_div_assoc, div_le_iff₀ T]
      refine le_of_mul_le_mul_right ?_ F0
      linarith
    have a3 : SH / T0 ≤ (1 + 2 * ε) * ((1 + 2 * β) * Q) := by
      set x := SH / T0
      have x0 : 0 ≤ x := div_nonneg SH0 T.le
      have c1 : (1 - β) * x ≤ (1 + 2 * ε) * Q := by
        have : 1 ≤ (1 + 2 * ε) * (1 - ε) := by nlinarith
        have y0 : 0 ≤ (1 - β) * x := mul_nonneg (by linarith) x0
        nlinarith
      have : 1 ≤ (1 + 2 * β) * (1 - β) := by nlinarith
      nlinarith
    have a4 : P ≤ SH / T0 + β / q := by
      rw [hP, div_le_iff₀ T, add_mul, div_mul_cancel₀ _ T.ne']
      linarith
    have a5 : (4 + 1 / q) * β = 4 * β + β / q := by ring
    rw [a5]
    have a6 : (1 + 2 * ε) * ((1 + 2 * β) * Q) ≤ Q + 2 * ε * Q + 4 * β := by
      have : ε * (β * Q) ≤ 1 / 2 * (β * 1) := by gcongr
      have : β * Q ≤ β * 1 := by gcongr
      nlinarith
    linarith

end law

/-! ## Matching two lists -/

/-- After a permutation two lists differ only as much as their histograms. -/
lemma matching {R : Type} [Fintype R] (u u' : R → ℕ) (b : ℕ) (hu : ∀ i, u i ≤ b) :
    ∃ σ : Equiv.Perm R, #{i | u i ≠ u' (σ i)} ≤ ∑ v ∈ range (b + 1), (#{i | u i = v} - #{i | u' i = v}) := by
  obtain ⟨σ, -, hσ⟩ := exists_max_image (univ : Finset (Equiv.Perm R)) (fun σ => #{i | u i = u' (σ i)})
    ⟨1, mem_univ _⟩
  refine ⟨σ, ?_⟩
  have split : #{i | u i ≠ u' (σ i)} = ∑ v ∈ range (b + 1), #{i | u i = v ∧ v ≠ u' (σ i)} := by
    rw [card_eq_sum_card_fiberwise (f := u) (t := range (b + 1))
      (fun i _ => mem_coe.2 (mem_range.2 (by have := hu i; omega)))]
    refine sum_congr rfl fun v _ => ?_
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2, h1⟩
  rw [split]
  refine sum_le_sum fun v _ => ?_
  by_cases hex : ∃ i, u i = v ∧ v ≠ u' (σ i)
  · obtain ⟨i, hi1, hi2⟩ := hex
    -- every place with u' = v is matched
    have all : ∀ k, u' (σ k) = v → u k = v := by
      intro k hk
      by_contra hne
      have hik : i ≠ k := by rintro rfl; exact hi2 hk.symm
      have h := hσ ((Equiv.swap i k).trans σ) (mem_univ _)
      refine absurd h (not_le.2 (card_lt_card ?_))
      rw [ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rw [hi1]; simp [hk]
        · simp only [mem_filter, mem_univ, true_and]; rw [hi1]; exact hi2
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        have ai : a ≠ i := by rintro rfl; exact hi2 (hi1 ▸ ha)
        have ak : a ≠ k := by rintro rfl; exact hne (ha.trans hk)
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ai ak]; exact ha
    have e1 : #{i | u i = v ∧ v = u' (σ i)} = #{i | u' i = v} := by
      rw [← card_map σ.toEmbedding]
      congr 1; ext a
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.apply_symm_apply]
      constructor
      · rintro ⟨_, h⟩; exact h.symm
      · intro h; exact ⟨all _ (by simpa using h), h.symm⟩
    have e2 := card_filter_add_card_filter_not (s := ({i | u i = v} : Finset R)) (fun i => v = u' (σ i))
    rw [filter_filter, filter_filter] at e2
    rw [← e1]
    have e3 : #{i | u i = v ∧ v ≠ u' (σ i)} = #{i | u i = v ∧ ¬ v = u' (σ i)} := rfl
    omega
  · have : #{i | u i = v ∧ v ≠ u' (σ i)} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ h; exact hex ⟨i, h⟩
    omega

/-! ## Both margins -/

variable {R K : Type} [Fintype R] [Fintype K]

lemma tab_transpose (r : R → ℕ) (c : K → ℕ) : #(tab r c) = #(tab c r) := by
  refine card_nbij' (fun X j i => X i j) (fun X i j => X j i) ?_ ?_ ?_ ?_
  · intro X hX; have := mem_tab.1 (mem_coe.1 hX); exact mem_coe.2 (mem_tab.2 ⟨this.2, this.1⟩)
  · intro X hX; have := mem_tab.1 (mem_coe.1 hX); exact mem_coe.2 (mem_tab.2 ⟨this.2, this.1⟩)
  · intro _ _; rfl
  · intro _ _; rfl

lemma tab_perm (r : R → ℕ) (c : K → ℕ) (σ : Equiv.Perm R) : #(tab (fun i => r (σ i)) c) = #(tab r c) := by
  refine card_nbij' (fun X i j => X (σ.symm i) j) (fun X i j => X (σ i) j) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨h1, h2⟩ := mem_tab.1 (mem_coe.1 hX)
    refine mem_coe.2 (mem_tab.2 ⟨fun i => by simpa using h1 (σ.symm i), fun j => ?_⟩)
    rw [← h2 j]; exact Equiv.sum_comp σ.symm fun i => (X i j).toNat
  · intro X hX
    obtain ⟨h1, h2⟩ := mem_tab.1 (mem_coe.1 hX)
    refine mem_coe.2 (mem_tab.2 ⟨fun i => h1 (σ i), fun j => ?_⟩)
    rw [← h2 j]; exact Equiv.sum_comp σ fun i => (X i j).toNat
  · intro X _; funext i j; simp
  · intro X _; funext i j; simp

theorem both (lo hi : ℕ) {g n M : ℝ} (n0 : 0 < n) (g0 : 0 < g) (g1 : g ≤ 1)
    (hR : (Fintype.card R : ℝ) ≤ n) (hK : (Fintype.card K : ℝ) ≤ n)
    (hr : g * n ≤ lo) (hR' : g * n ≤ Fintype.card R - hi) (hK' : g * n ≤ Fintype.card K - hi)
    (hM : (hi : ℝ) - lo ≤ M) (M0 : 0 ≤ M)
    (hM1 : M ≤ g ^ 2 * n / 32) (hn : 64 ≤ g ^ 2 * n) (hq : 192 * (M + 1) / (g ^ 2 * n) ≤ 1)
    (a b : ℕ) (r r' : R → ℕ) (c c' : K → ℕ)
    (h1 : ∀ i, lo ≤ r i ∧ r i ≤ hi) (h2 : ∀ i, lo ≤ r' i ∧ r' i ≤ hi) (h3 : ∑ i, r i = ∑ i, r' i)
    (h4 : ∑ i, ((r i - r' i) + (r' i - r i)) ≤ a)
    (k1 : ∀ i, lo ≤ c i ∧ c i ≤ hi) (k2 : ∀ i, lo ≤ c' i ∧ c' i ≤ hi) (k3 : ∑ i, c i = ∑ i, c' i)
    (k4 : ∑ i, ((c i - c' i) + (c' i - c i)) ≤ b) :
    (1 - 192 * (M + 1) / (g ^ 2 * n)) ^ (a + b) * (#(tab r c) : ℝ) ≤ #(tab r' c') := by
  have q0 : 0 ≤ 1 - 192 * (M + 1) / (g ^ 2 * n) := by linarith
  have s1 := transfers c lo hi n0 g0 g1 hR hr
    (fun u => by have : (c u : ℝ) ≤ hi := by exact_mod_cast (k1 u).2
                 linarith) hM M0 hM1 hn hq a r r' h1 h2 h3 h4
  have s2 := transfers r' lo hi n0 g0 g1 hK hr
    (fun u => by have : (r' u : ℝ) ≤ hi := by exact_mod_cast (h2 u).2
                 linarith) hM M0 hM1 hn hq b c c' k1 k2 k3 k4
  rw [tab_transpose c r', tab_transpose c' r'] at s2
  refine le_trans ?_ s2
  rw [pow_add, mul_comm (_ ^ a), mul_assoc]
  gcongr

end BallsStrip
