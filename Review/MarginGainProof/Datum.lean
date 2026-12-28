module

public import Review.MarginGoodProof.Datum
public import Review.MarginGoodProof.Core
public import Review.MarginGoodProof.Numbers
public import Review.MarginGoodProof.Start
public import Review.MarginGoodProof.Most

@[expose] public section

/-! # Section 7 for one choice of data and layout

The three case bounds with explicit constants. The estimate for one system enters as the
hypothesis `one`. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood
open scoped Classical

/-- The gain of the long relations: cases 1 and 3, and case 2. -/
def gain (δ H : ℝ) (m n k r : ℕ) : ℝ :=
  Real.exp (-(n * r)) + Real.exp (-((1 - 2 * δ) * (m * (n - m + k)) * H))

lemma num2 {δ H : ℝ} {m n k D : ℕ} (hmn : m ≤ n) (hD : (1 - 2 * δ) * m * H ≤ D * Real.log 2) :
    1 / ((2 : ℝ) ^ D) ^ (n - m + k) ≤ Real.exp (-((1 - 2 * δ) * (m * (n - m + k)) * H)) := by
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have e : (2 : ℝ) ^ D = Real.exp (D * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [e, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.2
  push_cast [Nat.cast_sub hmn]
  apply neg_le_neg
  calc _ = ((n : ℝ) - m + k) * ((1 - 2 * δ) * m * H) := by ring
    _ ≤ _ := by
        have : (0 : ℝ) ≤ n - m + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        gcongr

/-- The number of digits L is a constant here. -/
theorem datum_final {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ ξ₀ > (0 : ℝ), ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ Q Cw : ℝ, 11 / η ≤ Q ∧ 0 < Cw ∧ ∃ θ > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ m n k k₁ r M : ℕ, m₀ ≤ m → m ≤ n → 1 ≤ k → (k : ℝ) ≤ θ * m → k₁ + r = k →
      ∀ (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m), (∀ b, P b ∈ U) → M + #U = m → k₁ ≤ #U → (1 - θ) * m ≤ M →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ (a c : ℕ) (σ : Fin M ≃ {i // i ∉ U}) (w : Fin k₁ → Fin m → ZMod 2)
        (q : Fin k₁ → ZMod 2) (I₁ I₂ I₃ : Finset (Fin M)), Disjoint I₁ I₂ → Disjoint I₁ I₃ → Disjoint I₂ I₃ →
        #I₂ = ⌊ξ * m⌋₊ → #I₃ = ⌊ξ * m⌋₊ → #I₁ + #I₂ + #I₃ + (r + 1) = M →
      ∀ W : ℕ, Cw * rho k m ≤ W → ∀ Z : ℝ, 0 ≤ Z →
        (∀ (t : Fin r → ℕ) (v : Fin m → Grp t) d, (∀ b, v (P b) = 0) → Separated I₂ (Q * rho k m) (fun i => v (σ i)) →
          Good p (window p (4 * ξ * m) I₁) ((M : ℝ) ^ 10)⁻¹ (fun i => v (σ i)) →
          gr t ^ n * (#(oneSystem (n := n) a c w q v d) : ℝ) ≤ Z * gr t) →
        ∀ pat : Fin M → Fin r → ℕ,
        (#(datum (r := r) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat n a c P σ w q W) : ℝ) ≤
          ((2 * m + 1 : ℕ) : ℝ) ^ r * ((r + 2) * (Z * n ^ r * gain δ (Real.binEntropy p) m n k r)) := by
  obtain ⟨ξ₁, ξ10, H⟩ := most hη hη1 hδ hδ1
  refine ⟨min ξ₁ (1 / 16), by positivity, fun ξ ξ0 hξ => ?_⟩
  have ξ1 : ξ ≤ 1 / 16 := hξ.trans (min_le_right _ _)
  obtain ⟨Q₀, H⟩ := H ξ ξ0 (hξ.trans (min_le_left _ _)) 3 (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ x, x = max (11 / η) Q₀ := ⟨_, rfl⟩
  have Q1 : 11 / η ≤ Q := hQ ▸ le_max_left _ _
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) Q1
  obtain ⟨θ₁, θ10, m₁, H⟩ := H Q (hQ ▸ le_max_right _ _)
  obtain ⟨L, hL⟩ : ∃ x, x = ⌈48 / ξ⌉₊ + 12 := ⟨_, rfl⟩
  have L12 : 12 ≤ L := by omega
  have Lξ : 48 ≤ L * ξ := by
    have : 48 / ξ ≤ L := by rw [hL]; push_cast; linarith [Nat.le_ceil (48 / ξ)]
    rwa [div_le_iff₀ ξ0] at this
  obtain ⟨Cw, hCw⟩ : ∃ x, x = 4 * 4 ^ L * (Q + (12 + L) / η) := ⟨_, rfl⟩
  have Cw0 : 0 < Cw := by rw [hCw]; positivity
  -- a small multiple of m for ρ
  obtain ⟨κ, hκ⟩ : ∃ x, x = min (ξ ^ 2 / (2 * (L + 12))) (min (ξ / (32 * (4 * Q * 4 ^ L))) (η / (16 * L))) := ⟨_, rfl⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ * (2 * (L + 12)) ≤ ξ ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]; rw [hκ]; exact min_le_left _ _
  have κ2 : κ * (32 * (4 * Q * 4 ^ L)) ≤ ξ := by
    rw [← le_div_iff₀ (by positivity)]; rw [hκ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have κ3 : κ * (16 * L) ≤ η := by
    rw [← le_div_iff₀ (by positivity)]; rw [hκ]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m₂, hm₂⟩ := log_small (half_pos κ0)
  refine ⟨Q, Cw, Q1, Cw0, min θ₁ (min (κ / 2) (1 / 4)), by positivity,
    max (max m₁ m₂) (max 3 (max ⌈16 / ξ⌉₊ ⌈8 / (δ * η)⌉₊)), ?_⟩
  intro m n k k₁ r M hm mn k1 kθ kr U P hP MU hU Mθ p p1 p2 a c σ w q I₁ I₂ I₃ h12 h13 h23 s2 s3 sM W hW Z Z0 one pat
  have a1 : (m : ℝ) ≥ 3 := by exact_mod_cast (by omega : 3 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have a2 : 16 ≤ ξ * m := by
    have : (⌈16 / ξ⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈16 / ξ⌉₊ ≤ m)
    have := (Nat.le_ceil (16 / ξ)).trans this
    rw [div_le_iff₀ ξ0] at this; linarith
  have a3 : 8 ≤ δ * η * m := by
    have : (⌈8 / (δ * η)⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈8 / (δ * η)⌉₊ ≤ m)
    have := (Nat.le_ceil (8 / (δ * η))).trans this
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have kθ1 : (k : ℝ) ≤ θ₁ * m := kθ.trans (by gcongr; exact min_le_left _ _)
  have kθ2 : (k : ℝ) ≤ κ / 2 * m := kθ.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have Mθ1 : (1 - θ₁) * m ≤ M := le_trans (by gcongr; exact min_le_left _ _) Mθ
  have Mθ2 : (1 - 1 / 4 : ℝ) * m ≤ M := le_trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)) Mθ
  have Mm : M ≤ m := by omega
  have rk : r ≤ k := by omega
  have rkr : (r : ℝ) ≤ k := by exact_mod_cast rk
  have k1r : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have M0 : (0 : ℝ) < M := by linarith
  have M0' : 0 < M := by exact_mod_cast M0
  obtain ⟨ρ, hρ⟩ : ∃ x, x = rho k m := ⟨_, rfl⟩
  have lg1 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have kρ : (k : ℝ) ≤ ρ := by rw [hρ, rho]; linarith
  have ρ1 : 1 ≤ ρ := k1r.trans kρ
  have ρκ : ρ ≤ κ * m := by
    have := hm₂ m (by omega)
    rw [hρ, rho]; linarith
  rw [← hρ] at hW one
  obtain ⟨h, hh⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  have H0 : η ≤ h := hh ▸ entropy_lower hη p1 p2
  have H1 : h ≤ 1 := hh ▸ entropy_le_one p
  rw [← hh]
  -- the threshold
  have l2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have l2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  obtain ⟨D, hD⟩ : ∃ x, x = ⌊(1 - δ) * m * h / Real.log 2⌋₊ := ⟨_, rfl⟩
  have h0 : 0 < h := by linarith
  have δ1 : 0 < 1 - δ := by linarith
  have D1 : D * Real.log 2 ≤ (1 - δ) * m * h := by
    rw [← le_div_iff₀ (by linarith), hD]; exact Nat.floor_le (by positivity)
  have D2 : (1 - δ) * m * h - 1 ≤ D * Real.log 2 := by
    have := Nat.lt_floor_add_one ((1 - δ) * m * h / Real.log 2)
    rw [← hD, div_lt_iff₀ (by linarith)] at this
    linarith
  have δh : δ * η * m ≤ δ * m * h := by
    calc δ * η * m = δ * m * η := by ring
      _ ≤ _ := by gcongr
  have D3 : (1 - 2 * δ) * m * h ≤ D * Real.log 2 := by linarith
  have mh : (1 - δ) * m * h ≤ m := by
    calc (1 - δ) * m * h ≤ 1 * m * 1 := by gcongr; linarith
      _ = m := by ring
  have D4 : D ≤ 2 * m := by
    have : (D : ℝ) * (1 / 2) ≤ D * Real.log 2 := by gcongr
    have : (D : ℝ) ≤ 2 * m := by linarith
    exact_mod_cast this
  have D5 : r * L < D := by
    have e1 : (r : ℝ) * L ≤ κ / 2 * m * L := by gcongr; linarith
    have e2 : κ / 2 * m * L ≤ η * m / 32 := by
      have : κ * (16 * L) * m ≤ η * m := by gcongr
      linarith
    have e3 : (D : ℝ) * Real.log 2 ≤ D * 1 := by gcongr
    have e4 : η * m / 2 ≤ (1 - δ) * m * h := by
      calc η * m / 2 = (1 / 2) * m * η := by ring
        _ ≤ _ := by gcongr; linarith
    have e5 : δ * η * m ≤ 1 / 2 * η * m := by gcongr
    have : (r : ℝ) * L < D := by linarith
    exact_mod_cast this
  -- the block I₂
  have h2r : ξ * m / 2 ≤ (#I₂ : ℝ) := by
    rw [s2]; linarith [Nat.lt_floor_add_one (ξ * m)]
  have h2r' : (#I₂ : ℝ) ≤ ξ * m := by rw [s2]; exact Nat.floor_le (by positivity)
  have h3r' : (#I₃ : ℝ) ≤ ξ * m := by rw [s3]; exact Nat.floor_le (by positivity)
  have h2_4 : 4 ≤ #I₂ := by
    have : (4 : ℝ) ≤ #I₂ := by linarith
    exact_mod_cast this
  have sMr : (#I₁ : ℝ) + #I₂ + #I₃ + (r + 1) = M := by exact_mod_cast sM
  have I1a : m / 4 ≤ (#I₁ : ℝ) := by
    have x1 : ξ * m ≤ 1 / 16 * m := by gcongr
    have x2 : (r : ℝ) ≤ κ / 2 * m := rkr.trans kθ2
    have x3 : κ ≤ 1 / 16 := by
      have : κ * (16 * 1) ≤ κ * (16 * L) := by gcongr; exact_mod_cast (by omega : 1 ≤ L)
      linarith
    have x4 : κ / 2 * m ≤ 1 / 32 * m := by
      have := mul_le_mul_of_nonneg_right x3 m0.le
      linarith
    linarith
  have I1b : (#I₁ : ℝ) ≤ m := by
    have : (#I₁ : ℝ) ≤ M := by linarith [(Nat.cast_nonneg #I₂ : (0 : ℝ) ≤ #I₂), (Nat.cast_nonneg #I₃ : (0 : ℝ) ≤ #I₃), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact this.trans (by exact_mod_cast Mm)
  have I10 : 0 < #I₁ := by
    have : (0 : ℝ) < #I₁ := by linarith
    exact_mod_cast this
  have small : miss p (window p (4 * ξ * m) I₁) ≤ Real.exp (-((L + 11) * ρ)) := by
    have x1 : 4 * ξ * m ≤ 2 * (#I₁ : ℝ) := by
      have : ξ * m ≤ 1 / 16 * m := by gcongr
      linarith
    refine (miss_window (by linarith) (by linarith) (by positivity) I₁ I10 x1).trans ?_
    have x2 : 4 * ξ ^ 2 * m ≤ (4 * ξ * m) ^ 2 / (4 * #I₁) := by
      rw [le_div_iff₀ (by positivity)]
      calc 4 * ξ ^ 2 * m * (4 * #I₁) ≤ 4 * ξ ^ 2 * m * (4 * m) := by gcongr
        _ = _ := by ring
    have x3 : (L + 12) * ρ ≤ 4 * ξ ^ 2 * m := by
      have : (L + 12) * ρ ≤ (L + 12) * (κ * m) := by gcongr
      have : κ * (2 * (L + 12)) * m ≤ ξ ^ 2 * m := by gcongr
      have : 0 < ξ ^ 2 * m := by positivity
      linarith
    calc _ ≤ Real.exp 1 * Real.exp (-((L + 12) * ρ)) := by
          gcongr
          · exact two_le_e
          · linarith
      _ = Real.exp (1 - (L + 12) * ρ) := by rw [← Real.exp_add]; congr 1
      _ ≤ _ := by apply Real.exp_le_exp.2; linarith
  have cR : #((I₁ ∪ I₂ ∪ I₃)ᶜ) = r + 1 := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint (disjoint_union_left.2 ⟨h13, h23⟩), card_union_of_disjoint h12]
    omega
  have RI : Disjoint (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ := by
    rw [disjoint_left]; intro i hi h; rw [mem_compl] at hi; exact hi (by simp [h])
  have outR : ∀ (t : Fin r → ℕ) (u : Fin M → Grp t), (∀ i ∈ (I₁ ∪ I₂ ∪ I₃)ᶜ, u i = pt t pat i) ↔
      ∀ i, i ∉ I₁ → i ∉ I₂ → i ∉ I₃ → u i = pt t pat i := by
    intro t u
    constructor
    · intro h i j1 j2 j3; exact h i (by simp [j1, j2, j3])
    · intro h i hi
      simp only [mem_compl, mem_union, not_or] at hi
      exact h i hi.1.1 hi.1.2 hi.2
  have low : ∀ t : Fin r → ℕ, (∀ l, L ≤ t l) → (2 : ℝ) ^ (r * L) ≤ gr t := by
    intro t ht
    rw [gr_pow]
    gcongr
    · norm_num
    · calc r * L = ∑ _l : Fin r, L := by simp
        _ ≤ _ := sum_le_sum fun l _ => ht l
  have lgr : ∀ t : Fin r → ℕ, ∑ l, t l ≤ D → Real.log (gr t) ≤ (1 - δ) * m * h := by
    intro t ht
    rw [gr_pow, Real.log_pow]
    refine le_trans ?_ D1
    gcongr
  have n0 : 0 < n := by have := Nat.lt_of_lt_of_le M0' Mm; omega
  have rM : r + 1 ≤ M := by omega
  have ex : Real.exp (-(n * r)) ≤ gain δ h m n k r := le_add_of_nonneg_right (Real.exp_pos _).le
  have g00 : 0 ≤ gain δ h m n k r := by unfold gain; positivity
  have final := datum_bound (n := n) (a := a) (c := c) p (window p (4 * ξ * m) I₁) ((M : ℝ) ^ 10)⁻¹ (Q * ρ) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat P σ w q W L D
    (by omega) D5 (fun V both => initial_good (L := L) hη p1 p2 (by omega) ρ1 (rkr.trans kρ) M0' (by
        refine (Real.log_le_log M0 (Nat.cast_le.2 Mm)).trans ?_
        rw [hρ, rho]; linarith) Q0.le (by rw [← mul_assoc, ← hCw]; exact hW) _ small I₂ V both)
    (B := Z * n ^ r * gain δ h m n k r) (by positivity) ?_ ?_ ?_
  · refine final.trans ?_
    gcongr
  · -- case 1
    intro t ht sT j
    have cnt := H m M k r (by omega) k1 kθ1 rk Mm Mθ1 p p1 p2 (nxt t j) (by
      rw [← hh]; exact lgr _ (by rw [sum_nxt]; omega)) I₁ I₂ I₃ h12 h13 h23 s2 s3 sM (pt _ pat)
    have g2 : gr (nxt t j) = 2 * gr t := by rw [gr_pow, gr_pow, sum_nxt, pow_succ, mul_comm]
    have cnt' : (#{u : Fin M → Grp t | Case1 p (window p (4 * ξ * m) I₁) ((M : ℝ) ^ 10)⁻¹ (Q * ρ) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat t j u} : ℝ) ≤
        Real.exp (-(3 * m * ρ)) * 2 ^ (M - (r + 1)) * gr t ^ (M - (r + 1)) := by
      refine (Nat.cast_le.2 (case1_count p _ _ _ _ _ pat t j)).trans ?_
      simp only [outR]
      rw [hρ]
      refine cnt.trans (le_of_eq ?_)
      rw [g2, mul_pow]; ring
    refine (case_bound mn n0 U P hP σ kr MU hU rM w q Z0 _ (fun v d h1 h2 => one t v d h1 h2.1.1 h2.1.2) cnt').trans ?_
    rw [mul_div_assoc]
    gcongr
    exact (num1 (by omega) (low t ht) mn (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2) rk kρ Mm).trans ex
  · -- case 2
    intro t ht sT
    have cnt : (#{u : Fin M → Grp t | Case2 p (window p (4 * ξ * m) I₁) ((M : ℝ) ^ 10)⁻¹ (Q * ρ) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat t u} : ℝ) ≤
        1 * gr t ^ (M - (r + 1)) := by
      rw [one_mul, ← cR]
      refine le_trans (Nat.cast_le.2 (card_le_card fun u hu => ?_)) (fixed_count (I₁ ∪ I₂ ∪ I₃)ᶜ (pt t pat))
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩
    refine (case_bound mn n0 U P hP σ kr MU hU rM w q Z0 _ (fun v d h1 h2 => one t v d h1 h2.1.1 h2.1.2) cnt).trans ?_
    rw [mul_div_assoc]
    gcongr
    rw [gr_pow, sT]
    exact (num2 mn D3).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · -- case 3
    intro t ht sT
    obtain ⟨b, hb⟩ : ∃ x, x = ⌊4 * (Q * ρ) * 4 ^ L⌋₊ := ⟨_, rfl⟩
    have b1 : 4 * b ≤ #I₂ := by
      have y1 : (b : ℝ) ≤ 4 * (Q * ρ) * 4 ^ L := by rw [hb]; exact Nat.floor_le (by positivity)
      have y2 : 4 * (Q * ρ) * 4 ^ L ≤ 4 * (Q * (κ * m)) * 4 ^ L := by gcongr
      have y3 : κ * (32 * (4 * Q * 4 ^ L)) * m ≤ ξ * m := by gcongr
      have : (4 * b : ℝ) ≤ #I₂ := by linarith
      exact_mod_cast this
    have cnt : (#{u : Fin M → Grp t | Case3 p (window p (4 * ξ * m) I₁) ((M : ℝ) ^ 10)⁻¹ (Q * ρ) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ pat t u} : ℝ) ≤
        (gr t ^ r * ((2 ^ L * 2 ^ #I₂ * (4 ^ (#I₂ - b) * (2 ^ L) ^ b)) / (2 ^ L) ^ #I₂) ^ r) * gr t ^ (M - (r + 1)) := by
      have f := fails_count (t := t) (L := L) (b := b) (S := 4 * (Q * ρ)) (by omega) ht
        (by rw [hb]; exact Nat.lt_floor_add_one _) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ RI (by omega) (pt t pat)
      rw [cR] at f
      refine le_trans (Nat.cast_le.2 (card_le_card fun u hu => ?_)) (f.trans (le_of_eq (by ring)))
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩
    refine (case_bound mn n0 U P hP σ kr MU hU rM w q Z0 _ (fun v d h1 h2 => one t v d h1 h2.1.1 h2.1.2) cnt).trans ?_
    rw [mul_div_assoc]
    gcongr
    refine (num3 L12 (low t ht) ?_ mn rk h2_4 b1 ?_).trans ex
    · rw [← Real.log_le_iff_le_exp gr_pos]; exact (lgr t sT.le).trans mh
    · have : (24 * m : ℝ) ≤ L * #I₂ := by
        calc (24 * m : ℝ) ≤ L * ξ * m / 2 := by
              have : 48 * (m : ℝ) ≤ L * ξ * m := by gcongr
              linarith
          _ = L * (ξ * m / 2) := by ring
          _ ≤ _ := by gcongr
      exact_mod_cast this

end MarginGain
