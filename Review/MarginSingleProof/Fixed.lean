module

public import Review.MarginSingleProof.Classes

@[expose] public section

/-! # One relation, one layout: the choice of the constants -/

noncomputable section
namespace MarginSingle
open Finset MarginCost MarginGood
open scoped Classical

/-- The exponent of the last precision G_*. -/
def top (δ p : ℝ) (M : ℕ) : ℕ := ⌊(1 - δ) * M * Real.binEntropy p / Real.log 2⌋₊

lemma digit_loss {L h b M : ℕ} {D : ℝ} (hL : 12 ≤ L) (hh : 4 ≤ h) (hb : 4 * b ≤ h) (D0 : 0 ≤ D)
    (hLh : 8 * D * M ≤ L * h) :
    (2 ^ L * 2 ^ h * (4 ^ (h - b) * (2 ^ L) ^ b)) / ((2 : ℝ) ^ L) ^ h ≤ Real.exp (-(D * M)) := by
  have top : (2 : ℝ) ^ L * 2 ^ h * (4 ^ (h - b) * (2 ^ L) ^ b) = 2 ^ (L + h + (2 * (h - b) + L * b)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  have l2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : ∀ x : ℕ, (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := fun x => by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [top, ← pow_mul, e, e, ← Real.exp_sub]
  apply Real.exp_le_exp.2
  have h1 : 4 * (L + h + (2 * (h - b) + L * b)) + L * h ≤ 4 * (L * h) := by
    have a1 : L * 4 ≤ L * h := Nat.mul_le_mul_left _ hh
    have a2 : 12 * h ≤ L * h := Nat.mul_le_mul_right _ hL
    have a3 : L * (4 * b) ≤ L * h := Nat.mul_le_mul_left _ hb
    have a4 : L * (4 * b) = 4 * (L * b) := by ring
    omega
  have h1r : 4 * ((L + h + (2 * (h - b) + L * b) : ℕ) : ℝ) + L * h ≤ 4 * ((L * h : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 : 4 * (((L * h : ℕ) : ℝ) - ((L + h + (2 * (h - b) + L * b) : ℕ) : ℝ)) ≥ 8 * D * M := by linarith
  have h3 : ((L * h : ℕ) : ℝ) - ((L + h + (2 * (h - b) + L * b) : ℕ) : ℝ) ≥ 2 * (D * M) := by linarith
  have : 0 ≤ D * M := by positivity
  nlinarith

set_option maxHeartbeats 1600000 in
theorem fixed_layout {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ ξ₀ > (0 : ℝ), ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∀ D : ℝ, 0 < D → ∀ ε : ℝ, 0 < ε →
      ∃ Cw : ℝ, 0 < Cw ∧ ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ I₁ I₂ I₃ : Finset (Fin M), Disjoint I₁ I₂ → Disjoint I₁ I₃ → Disjoint I₂ I₃ →
        #I₂ = ⌊ξ * M⌋₊ → #I₃ = ⌊ξ * M⌋₊ → #I₁ + #I₂ + #I₃ + 2 = M →
      ∀ W : ℕ, Cw * (1 + Real.log M) ≤ W → ∀ (a : ℕ) (col : Fin n → ℕ),
        (∀ Z : Fin n → Fin M → Bool, margins a col Z → ∀ j, window p (4 * ξ * M) I₁ (Z j)) →
      ∀ (pat : Fin M → Fin 1 → ℕ) (𝒟 : ∀ t : Fin 1 → ℕ, Finset ((Fin M → Grp t) × (Fin n → Grp t))),
        (∀ t : Fin 1 → ℕ, t 0 ≤ top δ p M → ∀ u, (#{ω | (u, ω) ∈ 𝒟 t} : ℝ) ≤ n * gr t ^ (n - M + 1)) →
      ∀ N : ℝ, (#(𝒟 fun _ => top δ p M) : ℝ) ≤ N →
        #(one (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat a col W (top δ p M) 𝒟) * MarginLower.rowWeight p n a ^ M ≤
          Real.exp (ε * n) * norma p M n *
            (4 * M * n * Real.exp (-(D * M)) + N / ((2 : ℝ) ^ top δ p M) ^ (n - 1)) := by
  obtain ⟨ξ₁, x0, H⟩ := MarginGood.most hη hη1 hδ hδ1
  refine ⟨min ξ₁ (1 / 16), by positivity, fun ξ ξ0 hξ D D0 ε ε0 => ?_⟩
  have ξ1 : ξ ≤ ξ₁ := hξ.trans (min_le_left _ _)
  have ξ2 : ξ ≤ 1 / 16 := hξ.trans (min_le_right _ _)
  obtain ⟨Q₀, H⟩ := H ξ ξ0 ξ1 (D + 1) (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ x, x = max Q₀ (11 / η) := ⟨_, rfl⟩
  have Q1 : 11 / η ≤ Q := by rw [hQ]; exact le_max_right _ _
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) Q1
  obtain ⟨θ₁, θ0, m₁, H⟩ := H Q (by rw [hQ]; exact le_max_left _ _)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈16 * (D + 1) / ξ⌉₊ + 12 := ⟨_, rfl⟩
  have L12 : 12 ≤ L := by omega
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have Lξ : 16 * (D + 1) ≤ L * ξ := by
    have : 16 * (D + 1) / ξ ≤ L := by rw [hL]; push_cast; linarith [Nat.le_ceil (16 * (D + 1) / ξ)]
    rwa [div_le_iff₀ ξ0] at this
  obtain ⟨κ, hκ⟩ : ∃ x, x = min (ξ ^ 2 / (2 * (L + 12))) (ξ / (32 * (4 * Q * 4 ^ L))) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ * (2 * (L + 12)) ≤ ξ ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]; rw [hκ]; exact min_le_left _ _
  have κ2 : κ * (32 * (4 * Q * 4 ^ L)) ≤ ξ := by
    rw [← le_div_iff₀ (by positivity)]; rw [hκ]; exact min_le_right _ _
  obtain ⟨m₂, hm₂⟩ := log_small κ0
  obtain ⟨m₃, H3⟩ := rest_count hη ε0
  refine ⟨4 * 4 ^ L * (Q + (12 + L) / η), by positivity,
    max (max m₁ m₂) (max (max m₃ 3) (max ⌈16 / ξ⌉₊ (max ⌈1 / θ₁⌉₊ ⌈4 * (L + 1) / η⌉₊))), ?_⟩
  intro M n hM Mn p p1 p2 I₁ I₂ I₃ h12 h13 h23 s2 s3 sM W hW a col win pat 𝒟 lists N hN
  have a1 : (M : ℝ) ≥ 3 := by exact_mod_cast (by omega : 3 ≤ M)
  have m0 : (0 : ℝ) < M := by linarith
  have a2 : 16 ≤ ξ * M := by
    have : (⌈16 / ξ⌉₊ : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈16 / ξ⌉₊ ≤ M)
    have := (Nat.le_ceil (16 / ξ)).trans this
    rw [div_le_iff₀ ξ0] at this; linarith
  have a3 : ((1 : ℕ) : ℝ) ≤ θ₁ * M := by
    have : (⌈1 / θ₁⌉₊ : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈1 / θ₁⌉₊ ≤ M)
    have := (Nat.le_ceil (1 / θ₁)).trans this
    rw [div_le_iff₀ θ0] at this; push_cast; linarith
  have a4 : 4 * (L + 1) ≤ η * M := by
    have : (⌈4 * (L + 1) / η⌉₊ : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈4 * (L + 1) / η⌉₊ ≤ M)
    have := (Nat.le_ceil (4 * (L + 1) / η)).trans this
    rw [div_le_iff₀ hη] at this; linarith
  obtain ⟨ρ, hρ⟩ : ∃ x, x = rho 1 M := ⟨_, rfl⟩
  have ρe : ρ = 1 + Real.log M := by rw [hρ, rho]; push_cast; rfl
  have lg : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have ρ1 : 1 ≤ ρ := by linarith
  have ρκ : ρ ≤ κ * M := by rw [ρe]; exact hm₂ M (by omega)
  rw [← ρe] at hW
  obtain ⟨h, hh⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  have H0 : η ≤ h := hh ▸ entropy_lower hη p1 p2
  have H1 : h ≤ 1 := hh ▸ entropy_le_one p
  have l2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have l2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  obtain ⟨T, hT⟩ : ∃ x, x = top δ p M := ⟨_, rfl⟩
  have h0 : 0 < h := by linarith
  have δ1 : 0 < 1 - δ := by linarith
  have T1 : T * Real.log 2 ≤ (1 - δ) * M * h := by
    rw [← le_div_iff₀ (by linarith), hT, hh]; exact Nat.floor_le (by rw [← hh]; positivity)
  have T2 : (1 - δ) * M * h - 1 ≤ T * Real.log 2 := by
    have := Nat.lt_floor_add_one ((1 - δ) * M * h / Real.log 2)
    rw [hh] at this ⊢
    change _ < (top δ p M : ℝ) + 1 at this
    rw [← hT, div_lt_iff₀ (by linarith)] at this
    linarith
  have mh : (1 - δ) * M * h ≤ M := by
    calc (1 - δ) * M * h ≤ 1 * M * 1 := by gcongr; linarith
      _ = M := by ring
  have T4 : (T : ℝ) ≤ 2 * M := by
    have : (T : ℝ) * (1 / 2) ≤ T * Real.log 2 := by gcongr
    linarith
  have T5 : L < T := by
    have e3 : (T : ℝ) * Real.log 2 ≤ T * 1 := by gcongr
    have e4 : η * M / 2 ≤ (1 - δ) * M * h := by
      calc η * M / 2 = (1 / 2) * M * η := by ring
        _ ≤ _ := by gcongr; linarith
    have : (L : ℝ) < T := by linarith
    exact_mod_cast this
  rw [← hT] at lists hN ⊢
  have h2r : ξ * M / 2 ≤ (#I₂ : ℝ) := by
    rw [s2]; linarith [Nat.lt_floor_add_one (ξ * M)]
  have h2r' : (#I₂ : ℝ) ≤ ξ * M := by rw [s2]; exact Nat.floor_le (by positivity)
  have h3r' : (#I₃ : ℝ) ≤ ξ * M := by rw [s3]; exact Nat.floor_le (by positivity)
  have h2_4 : 4 ≤ #I₂ := by
    have : (4 : ℝ) ≤ #I₂ := by linarith
    exact_mod_cast this
  have sMr : (#I₁ : ℝ) + #I₂ + #I₃ + 2 = M := by exact_mod_cast sM
  have xM : ξ * M ≤ 1 / 16 * M := by gcongr
  have I1a : M / 4 ≤ (#I₁ : ℝ) := by linarith
  have I1b : (#I₁ : ℝ) ≤ M := by
    linarith [(Nat.cast_nonneg #I₂ : (0 : ℝ) ≤ #I₂), (Nat.cast_nonneg #I₃ : (0 : ℝ) ≤ #I₃)]
  have I10 : 0 < #I₁ := by
    have : (0 : ℝ) < #I₁ := by linarith
    exact_mod_cast this
  have small : miss p (window p (4 * ξ * M) I₁) ≤ Real.exp (-((L + 11) * ρ)) := by
    refine (miss_window (by linarith) (by linarith) (by positivity) I₁ I10 (by linarith)).trans ?_
    have x2 : 4 * ξ ^ 2 * M ≤ (4 * ξ * M) ^ 2 / (4 * #I₁) := by
      rw [le_div_iff₀ (by positivity)]
      calc 4 * ξ ^ 2 * M * (4 * #I₁) ≤ 4 * ξ ^ 2 * M * (4 * M) := by gcongr
        _ = _ := by ring
    have x3 : (L + 12) * ρ ≤ 4 * ξ ^ 2 * M := by
      have : (L + 12) * ρ ≤ (L + 12) * (κ * M) := by gcongr
      have : κ * (2 * (L + 12)) * M ≤ ξ ^ 2 * M := by gcongr
      have : 0 < ξ ^ 2 * M := by positivity
      linarith
    calc _ ≤ Real.exp 1 * Real.exp (-((L + 12) * ρ)) := by
          gcongr
          · exact two_le_e
          · linarith
      _ = Real.exp (1 - (L + 12) * ρ) := by rw [← Real.exp_add]; congr 1
      _ ≤ _ := by apply Real.exp_le_exp.2; linarith
  have cR : #((I₁ ∪ I₂ ∪ I₃)ᶜ) = 2 := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint (disjoint_union_left.2 ⟨h13, h23⟩), card_union_of_disjoint h12]
    omega
  have RI : Disjoint (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ := by
    rw [disjoint_left]; intro i hi h; rw [mem_compl] at hi; exact hi (by simp [h])
  have outR : ∀ (t : Fin 1 → ℕ) (u : Fin M → Grp t), (∀ i ∈ (I₁ ∪ I₂ ∪ I₃)ᶜ, u i = pt t pat i) ↔
      ∀ i, i ∉ I₁ → i ∉ I₂ → i ∉ I₃ → u i = pt t pat i := by
    intro t u
    constructor
    · intro h i j1 j2 j3; exact h i (by simp [j1, j2, j3])
    · intro h i hi
      simp only [mem_compl, mem_union, not_or] at hi
      exact h i hi.1.1 hi.1.2 hi.2
  have grT : ∀ t : Fin 1 → ℕ, gr t = 2 ^ t 0 := fun t => by rw [gr_pow, Fin.sum_univ_one]
  have lgr : ∀ t : Fin 1 → ℕ, t 0 ≤ T → Real.log (gr t) ≤ (1 - δ) * M * h := by
    intro t ht
    rw [grT, Real.log_pow]
    refine le_trans ?_ T1
    gcongr
  have wt0 : 0 ≤ MarginLower.rowWeight p n a ^ M := by
    unfold MarginLower.rowWeight
    have : 0 ≤ p := by linarith
    have : 0 ≤ 1 - p := by linarith
    positivity
  obtain ⟨Λ, hΛ⟩ : ∃ x, x = Real.exp (ε * n) * norma p M n := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; have := norma_nonneg p M n; positivity
  rw [← hΛ]
  have n1 : 1 ≤ n := by omega
  -- the estimate for one system
  have sys : ∀ (t : Fin 1 → ℕ) (v : Fin M → Grp t) (ω : Fin n → Grp t), Separated I₂ (Q * ρ) v →
      Good p (window p (4 * ξ * M) I₁) ((M : ℝ) ^ 10)⁻¹ v →
      gr t ^ n * (#{Z : Fin n → Fin M → Bool | margins a col Z ∧ ∀ j, pick v (Z j) = ω j} *
        MarginLower.rowWeight p n a ^ M) ≤ Λ * gr t := by
    intro t v ω h1 h2
    have := H3 M n (by omega) Mn p p1 p2 1 t v I₂ (Q * ρ) _ (by
      calc 11 / η * Real.log M ≤ Q * ρ := by gcongr; linarith) h1 h2 ω a col
    refine le_trans ?_ (this.trans (le_of_eq (by rw [hΛ, gr]; ring)))
    unfold gr
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun Z hZ => ?_)) wt0)
      (by positivity)
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hZ
    exact mem_filter.2 ⟨mem_univ _, h3, fun j => ⟨win Z h3 j, h4 j⟩⟩
  have bnd := one_bound p (window p (4 * ξ * M) I₁) ((M : ℝ) ^ 10)⁻¹ (Q * ρ) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat a col W T L
    (by omega) T5 𝒟 (fun V both => initial_good (L := L) hη p1 p2 (by omega) ρ1 (by push_cast; exact ρ1) (by omega)
      (by linarith) Q0.le (by rw [← mul_assoc]; exact hW) _ small I₂ V both)
    (w := MarginLower.rowWeight p n a ^ M) (B1 := Λ * (Real.exp (-(D * M)) * n)) (B2 := Λ * (N / ((2 : ℝ) ^ T) ^ (n - 1)))
    wt0 (by positivity) ?_ ?_ ?_
  · refine bnd.trans ?_
    calc _ = Λ * (2 * T * (n * Real.exp (-(D * M))) + N / ((2 : ℝ) ^ T) ^ (n - 1)) := by ring
      _ ≤ Λ * (2 * (2 * M) * (n * Real.exp (-(D * M))) + N / ((2 : ℝ) ^ T) ^ (n - 1)) := by gcongr
      _ = _ := by ring
  · -- an accepted array that is not good
    intro t lt tT j
    have cnt := H M M 1 1 (by omega) le_rfl a3 le_rfl le_rfl (by nlinarith) p p1 p2 (nxt t j) (by
      rw [← hh]; refine lgr _ ?_
      have := sum_nxt t j
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at this; omega) I₁ I₂ I₃ h12 h13 h23 s2 s3 (by omega) (pt _ pat)
    have g2 : gr (nxt t j) = 2 * gr t := by rw [gr_pow, gr_pow, sum_nxt, pow_succ, mul_comm]
    have cnt' : (#{u : Fin M → Grp t | Case1 p (window p (4 * ξ * M) I₁) ((M : ℝ) ^ 10)⁻¹ (Q * ρ) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat t j u} : ℝ) ≤
        Real.exp (-(D * M)) * gr t ^ (M - 2) := by
      refine (Nat.cast_le.2 (case1_count p _ _ _ _ _ pat t j)).trans ?_
      simp only [outR]
      rw [hρ]
      refine cnt.trans ?_
      rw [g2, mul_pow, ← hρ, ← mul_assoc]
      have : Real.exp (-((D + 1) * M * ρ)) * 2 ^ (M - (1 + 1)) ≤ Real.exp (-(D * M)) := by
        calc _ ≤ Real.exp (-((D + 1) * M * 1)) * Real.exp M := by
              gcongr
              refine (pow_two_exp _).trans (Real.exp_le_exp.2 ?_)
              exact_mod_cast (by omega : M - (1 + 1) ≤ M)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      exact mul_le_mul_of_nonneg_right this (pow_nonneg gr_pos.le _)
    refine cls_small _ wt0 Λ0 n1 (fun q hq => ?_)
      (pairs_count (𝒟 t) _ (Real.exp_pos _).le (by omega) Mn cnt' (lists t tT.le))
    exact sys t q.1 q.2 (mem_filter.1 hq).2.1.1 (mem_filter.1 hq).2.1.2
  · -- the last precision
    refine cls_small _ wt0 Λ0 n1 (fun q hq => sys _ q.1 q.2 (mem_filter.1 hq).2.1.1 (mem_filter.1 hq).2.1.2) ?_
    rw [grT, div_mul_cancel₀ _ (by positivity)]
    exact (Nat.cast_le.2 (card_filter_le _ _)).trans hN
  · -- the digit count
    intro t lt tT
    obtain ⟨b, hb⟩ : ∃ x, x = ⌊4 * (Q * ρ) * 4 ^ L⌋₊ := ⟨_, rfl⟩
    have b1 : 4 * b ≤ #I₂ := by
      have y1 : (b : ℝ) ≤ 4 * (Q * ρ) * 4 ^ L := by rw [hb]; exact Nat.floor_le (by positivity)
      have y2 : 4 * (Q * ρ) * 4 ^ L ≤ 4 * (Q * (κ * M)) * 4 ^ L := by gcongr
      have y3 : κ * (32 * (4 * Q * 4 ^ L)) * M ≤ ξ * M := by gcongr
      have : (4 * b : ℝ) ≤ #I₂ := by linarith
      exact_mod_cast this
    have cnt : (#{u : Fin M → Grp t | Case3 p (window p (4 * ξ * M) I₁) ((M : ℝ) ^ 10)⁻¹ (Q * ρ) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat t u} : ℝ) ≤
        Real.exp (-(D * M)) * gr t ^ (M - 2) := by
      have f := fails_count (t := t) (L := L) (b := b) (S := 4 * (Q * ρ)) (by omega)
        (fun l => by rw [Subsingleton.elim l 0]; exact lt)
        (by rw [hb]; exact Nat.lt_floor_add_one _) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ RI (by omega) (pt t pat)
      rw [cR, pow_one, pow_one] at f
      have g1 : gr t ≤ Real.exp M := by
        rw [← Real.log_le_iff_le_exp gr_pos]; exact (lgr t tT.le).trans mh
      have Y := digit_loss (L := L) (h := #I₂) (b := b) (M := M) (D := D + 1) L12 h2_4 b1 (by positivity) (by
        have : 16 * (D + 1) * M ≤ L * ξ * M := by gcongr
        have : (L : ℝ) * (ξ * M / 2) ≤ L * #I₂ := by gcongr
        linarith)
      refine le_trans (Nat.cast_le.2 (card_le_card fun u hu => ?_)) (f.trans ?_)
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩
      · have g0 := gr_pos (t := t)
        calc _ ≤ Real.exp M * gr t ^ (M - 2) * Real.exp (-((D + 1) * M)) := by gcongr
          _ = Real.exp M * Real.exp (-((D + 1) * M)) * gr t ^ (M - 2) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
    refine cls_small _ wt0 Λ0 n1 (fun q hq => ?_)
      (pairs_count (𝒟 t) _ (Real.exp_pos _).le (by omega) Mn cnt (lists t tT.le))
    exact sys t q.1 q.2 (mem_filter.1 hq).2.1.1 (mem_filter.1 hq).2.1.2

end MarginSingle
