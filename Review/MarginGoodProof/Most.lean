module

public import Review.MarginGoodProof.Count

@[expose] public section

/-! # Most separated arrays are good

The choice of the constants for the finite count. -/

noncomputable section
namespace MarginGood
open Finset MarginCost Filter
open scoped Real Classical Topology

/-- The scale of the separation. -/
def rho (k m : ℕ) : ℝ := k + Real.log m

lemma log_small {κ : ℝ} (hκ : 0 < κ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 + Real.log m ≤ κ * m := by
  have h1 : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) := by
    exact (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 := h1.eventually_lt_const (half_pos hκ)
  have h3 : ∀ᶠ m : ℕ in atTop, 2 / κ ≤ (m : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨m₀, h⟩ := eventually_atTop.1 ((h2.and h3).and (eventually_ge_atTop 1))
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := h m hm
  have m0 : (0 : ℝ) < m := by exact_mod_cast c
  rw [div_lt_iff₀ m0] at a
  rw [div_le_iff₀ hκ] at b
  linarith

lemma ar1 {x y z w : ℝ} : x * (2 * y * (1 / 2 / w)) * z = x * y * z / w := by ring

lemma ar2 {b U c : ℝ} (hc : c ≠ 0) : 2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1)) = 2 * b ^ 2 * U * (U + 1) / c ^ 3 := by
  field_simp

lemma ar3 {M b U c : ℝ} (hM : 0 < M) (hc : c = (M ^ 10)⁻¹ / 4) :
    2 * b ^ 2 * U * (2 * U) / c ^ 3 = 256 * M ^ 30 * (b ^ 2 * U ^ 2) := by
  have c3 : c ^ 3 = ((M ^ 30)⁻¹) / 64 := by rw [hc, div_pow, inv_pow, ← pow_mul]; norm_num
  rw [c3]; field_simp; ring

lemma ar4 {m lm U A : ℝ} (el : Real.exp lm = m) (hU : U = Real.exp A) :
    2 * (m * 4 * (2 * U) / Real.exp (-(10 * lm + 2))) =
      16 * Real.exp 2 * (Real.exp lm * Real.exp (10 * lm) * Real.exp A) := by
  rw [Real.exp_neg, el, Real.exp_add, hU, div_inv_eq_mul]; ring

lemma ar5 {x m : ℝ} (hm : m ≠ 0) : 1 + -((4 * x * m) ^ 2 / (4 * m)) = 1 - 4 * x ^ 2 * m := by
  field_simp; ring

lemma bad_factor {M m b U c lm A₀ A₁ Tt ρ : ℝ} (M0 : 0 < M) (Mm : M ≤ m) (el : Real.exp lm = m)
    (m256 : 256 ≤ m) (hU : U = Real.exp (A₀ * ρ)) (U1 : 1 ≤ U) (hb : b = Real.exp (-(A₁ * ρ)))
    (hc : c = (M ^ 10)⁻¹ / 4) (hA₁ : A₁ = A₀ + 16 + Tt / 2) (ρ1 : lm ≤ ρ) (ρ0 : 1 ≤ ρ) :
    2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1)) ≤ Real.exp (-(Tt * ρ)) := by
  have c0 : 0 < c := by rw [hc]; positivity
  have U2 : U + 1 ≤ 2 * U := by linarith
  have U0 : 0 < U := by linarith
  have M30 : M ^ 30 ≤ Real.exp (30 * lm) := by
    calc M ^ 30 ≤ m ^ 30 := by gcongr
      _ = _ := by rw [← el, ← Real.exp_natCast_mul]; norm_num
  have e : 31 * lm - 2 * A₁ * ρ + 2 * A₀ * ρ ≤ -(Tt * ρ) := by
    have : 2 * A₁ * ρ = 2 * A₀ * ρ + 32 * ρ + Tt * ρ := by rw [hA₁]; ring
    linarith
  rw [ar2 c0.ne']
  calc _ ≤ 2 * b ^ 2 * U * (2 * U) / c ^ 3 := by gcongr
    _ = 256 * M ^ 30 * (b ^ 2 * U ^ 2) := ar3 M0 hc
    _ ≤ Real.exp lm * Real.exp (30 * lm) * (b ^ 2 * U ^ 2) := by
        have : 256 ≤ Real.exp lm := by rw [el]; exact m256
        gcongr
    _ = Real.exp (31 * lm - 2 * A₁ * ρ + 2 * A₀ * ρ) := by
        rw [hb, hU, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ _ := Real.exp_le_exp.2 e

lemma mesh_power {M m U c lm A₀ ρ : ℝ} {n : ℕ} (M0 : 0 ≤ M) (Mm : M ≤ m) (el : Real.exp lm = m)
    (m256 : 256 ≤ m) (hU : U = Real.exp (A₀ * ρ)) (U1 : 1 ≤ U) (c0 : 0 < c)
    (clow : Real.exp (-(10 * lm + 2)) ≤ c) (ρ1 : lm ≤ ρ) (hn : (2 : ℝ) ^ n ≤ M * π * (U + 1) / c) :
    (2 : ℝ) ^ (n + 1) ≤ Real.exp ((12 + A₀) * ρ) := by
  have pi4 := Real.pi_le_four
  have U2 : U + 1 ≤ 2 * U := by linarith
  have e9 : 16 * Real.exp 2 ≤ Real.exp lm := by
    have h := Real.exp_one_lt_three
    have : Real.exp 2 ≤ 9 := by
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := by gcongr
        _ = 9 := by norm_num
    linarith
  calc (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    _ ≤ 2 * (M * π * (U + 1) / c) := by gcongr
    _ ≤ 2 * (m * 4 * (2 * U) / Real.exp (-(10 * lm + 2))) := by gcongr
    _ = 16 * Real.exp 2 * (Real.exp lm * Real.exp (10 * lm) * Real.exp (A₀ * ρ)) := ar4 el hU
    _ ≤ Real.exp lm * (Real.exp lm * Real.exp (10 * lm) * Real.exp (A₀ * ρ)) := by gcongr
    _ = Real.exp (12 * lm + A₀ * ρ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by apply Real.exp_le_exp.2; linarith

/-- The arithmetic of the error, once all sizes are exponentials. -/
lemma error_exp {g b U c D₀ A₀ T c₁ : ℝ} {ρ m : ℝ} {s q M : ℕ} (g0 : 0 ≤ g) (b0 : 0 < b) (U0 : 0 < U) (c0 : 0 < c)
    (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (hs : c₁ * m / 2 ≤ s) (hc₁ : 0 < c₁)
    (hg : g ≤ Real.exp (m * ρ)) (hU : 2 / U ≤ Real.exp (-((A₀ - 1) * ρ)))
    (hA : (A₀ - 1) * c₁ = 2 * (D₀ + 3)) (hT : T * c₁ = 2 * (D₀ + A₀ + 15)) (hD : 0 < D₀) (hA0 : 0 < A₀)
    (hq : (2 : ℝ) ^ q ≤ Real.exp ((12 + A₀) * ρ)) (hM : (M : ℝ) ≤ m)
    (hb : 2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1)) ≤ Real.exp (-(T * ρ))) :
    mostError g b U c s q M ≤ Real.exp (-(D₀ * m * ρ)) := by
  have mρ : 1 ≤ m * ρ := by nlinarith
  have T0 : 0 ≤ T := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hc₁; linarith
  have A1 : 0 ≤ A₀ - 1 := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hc₁; linarith
  have h1 : g * (2 / U) ^ s ≤ Real.exp (-((D₀ + 2) * (m * ρ))) := by
    calc _ ≤ Real.exp (m * ρ) * Real.exp (-((A₀ - 1) * ρ)) ^ s := by gcongr
      _ = Real.exp (m * ρ - (A₀ - 1) * ρ * s) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : (A₀ - 1) * ρ * (c₁ * m / 2) ≤ (A₀ - 1) * ρ * s := by gcongr
          have e : (A₀ - 1) * ρ * (c₁ * m / 2) = (D₀ + 3) * (m * ρ) := by
            calc _ = ((A₀ - 1) * c₁) * (m * ρ) / 2 := by ring
              _ = _ := by rw [hA]; ring
          linarith
  have h2 : (2 ^ q) ^ M * (g * (2 * (b ^ 2 * U / c ^ 2) / (c / (U + 1))) ^ s) ≤
      Real.exp (-((D₀ + 2) * (m * ρ))) := by
    calc _ ≤ Real.exp ((12 + A₀) * ρ) ^ M * (Real.exp (m * ρ) * Real.exp (-(T * ρ)) ^ s) := by gcongr
      _ = Real.exp ((12 + A₀) * ρ * M + m * ρ - T * ρ * s) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : T * ρ * (c₁ * m / 2) ≤ T * ρ * s := by gcongr
          have e : T * ρ * (c₁ * m / 2) = (D₀ + A₀ + 15) * (m * ρ) := by
            calc _ = (T * c₁) * (m * ρ) / 2 := by ring
              _ = _ := by rw [hT]; ring
          have : (12 + A₀) * ρ * M ≤ (12 + A₀) * ρ * m := by gcongr
          linarith
  have two : 2 ≤ Real.exp (m * ρ) := by linarith [Real.add_one_le_exp (m * ρ)]
  unfold mostError
  calc _ ≤ 2 * Real.exp (-((D₀ + 2) * (m * ρ))) := by linarith
    _ ≤ Real.exp (m * ρ) * Real.exp (-((D₀ + 2) * (m * ρ))) := by gcongr
    _ = Real.exp (-((D₀ + 1) * (m * ρ))) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by apply Real.exp_le_exp.2; linarith

set_option maxHeartbeats 1000000 in
/-- Lemma 6.1. The first constant ξ₀ is the one of the bound for the atoms. The set of
all arrays has g^(M-r-1) elements since r + 1 rows are fixed. -/
theorem most {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ ξ₀ > (0 : ℝ), ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∀ D₀ > (0 : ℝ), ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ θ > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ m M k r : ℕ, m₀ ≤ m → 1 ≤ k → (k : ℝ) ≤ θ * m → r ≤ k → M ≤ m → (1 - θ) * m ≤ M →
        ∀ p, η ≤ p → p ≤ 1 - η → ∀ t : Fin r → ℕ, Real.log (gr t) ≤ (1 - δ) * m * Real.binEntropy p →
          ∀ I₁ I₂ I₃ : Finset (Fin M), Disjoint I₁ I₂ → Disjoint I₁ I₃ → Disjoint I₂ I₃ →
            #I₂ = ⌊ξ * m⌋₊ → #I₃ = ⌊ξ * m⌋₊ → #I₁ + #I₂ + #I₃ + (r + 1) = M → ∀ v₀ : Fin M → Grp t,
              (#{v : Fin M → Grp t | (∀ i, i ∉ I₁ → i ∉ I₂ → i ∉ I₃ → v i = v₀ i) ∧
                Separated I₂ (Q * rho k m) v ∧ ¬ Good p (window p (4 * ξ * m) I₁) ((M : ℝ) ^ 10)⁻¹ v} : ℝ) ≤
              Real.exp (-(D₀ * m * rho k m)) * gr t ^ (M - (r + 1)) := by
  obtain ⟨l, hl⟩ : ∃ x, x = Real.log (1 / η) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := hl ▸ Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  refine ⟨δ * η / (8 * (1 + 2 * l)), by positivity, fun ξ ξ0 hξ D₀ hD => ?_⟩
  have hξ' : 2 * ξ + 4 * ξ * l ≤ δ * η / 4 := by
    rw [le_div_iff₀ (by positivity)] at hξ; linarith
  have δη : δ * η ≤ 1 / 4 := by nlinarith
  have ξ1 : ξ ≤ 1 / 32 := by
    have : 0 ≤ 4 * ξ * l := by positivity
    linarith
  obtain ⟨c₁, hc₁⟩ : ∃ x, x = δ * η * ξ / 8 := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  have c1a : c₁ ≤ δ * η / 8 := by
    have : δ * η * ξ ≤ δ * η * 1 := by gcongr; linarith
    rw [hc₁]; linarith
  have c1b : c₁ ≤ η * ξ / 8 := by
    have : δ * (η * ξ) ≤ 1 * (η * ξ) := by gcongr; linarith
    rw [hc₁]; linarith
  obtain ⟨A₀, hA₀⟩ : ∃ x, x = 1 + 2 * (D₀ + 3) / c₁ := ⟨_, rfl⟩
  have A00 : 0 < A₀ := by rw [hA₀]; positivity
  have hA : (A₀ - 1) * c₁ = 2 * (D₀ + 3) := by rw [hA₀]; field_simp; ring
  obtain ⟨Tt, hTt⟩ : ∃ x, x = 2 * (D₀ + A₀ + 15) / c₁ := ⟨_, rfl⟩
  have hT : Tt * c₁ = 2 * (D₀ + A₀ + 15) := by rw [hTt]; field_simp
  have Tt0 : 0 < Tt := by rw [hTt]; positivity
  obtain ⟨A₁, hA₁⟩ : ∃ x, x = A₀ + 16 + Tt / 2 := ⟨_, rfl⟩
  have A10 : 0 < A₁ := by rw [hA₁]; positivity
  refine ⟨A₁ / η + 1, fun Q hQ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (δ * η / 32) (η * ξ / (8 * A₀)) := ⟨_, rfl⟩
  refine ⟨θ, by rw [hθ]; positivity, ?_⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θa : θ ≤ δ * η / 32 := hθ.trans_le (min_le_left _ _)
  have θb : A₀ * θ ≤ η * ξ / 8 := by
    have : θ ≤ η * ξ / (8 * A₀) := hθ.trans_le (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨n₁, H₁⟩ := log_small (show 0 < δ * η / 16 by positivity)
  obtain ⟨n₂, H₂⟩ := log_small (show 0 < c₁ / 2 by positivity)
  obtain ⟨n₃, H₃⟩ := log_small (show 0 < η * ξ / (2 * (14 + A₀)) by positivity)
  obtain ⟨n₄, H₄⟩ := log_small (show 0 < 4 * ξ ^ 2 / 10 by positivity)
  refine ⟨max (max n₁ n₂) (max (max n₃ n₄) 256), ?_⟩
  intro m M k r hm k1 kθ rk Mm θM p p1 p2 t hg I₁ I₂ I₃ h12 h13 h23 s2 s3 sM v₀
  obtain ⟨lm, hlm⟩ : ∃ x, x = Real.log m := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ x, x = rho k m := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  rw [← hρ]
  rw [← hH] at hg
  have L₁ := H₁ m (by omega)
  have L₂ := H₂ m (by omega)
  have L₃ := H₃ m (by omega)
  have L₄ := H₄ m (by omega)
  have m256 : (256 : ℝ) ≤ m := by exact_mod_cast (by omega : 256 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  rw [← hlm] at L₁ L₂ L₃ L₄
  have lm1 : 1 ≤ lm := by
    rw [hlm, Real.le_log_iff_exp_le m0]
    have := Real.exp_one_lt_d9; linarith
  have el : Real.exp lm = m := by rw [hlm]; exact Real.exp_log m0
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have ρ1 : lm ≤ ρ := by rw [hρ, rho]; linarith
  have ρ1' : 1 ≤ ρ := by linarith
  have ρ2 : ρ ≤ θ * m + lm := by rw [hρ, rho]; linarith
  have H0 : η ≤ H := by rw [hH]; exact entropy_lower hη p1 p2
  have H00 : 0 ≤ H := by linarith
  have H1 : H ≤ 1 := by rw [hH]; exact entropy_le_one p
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  have g0 := gr_pos (t := t)
  have Mr : (M : ℝ) ≤ m := by exact_mod_cast Mm
  have M0 : (0 : ℝ) < M := by
    have : θ ≤ 1 / 2 := by linarith
    nlinarith
  -- sizes of the blocks
  have hfl : (⌊ξ * m⌋₊ : ℝ) ≤ ξ * m := Nat.floor_le (by positivity)
  have hfg : ξ * m - 1 ≤ ⌊ξ * m⌋₊ := by linarith [Nat.lt_floor_add_one (ξ * m)]
  have rr : (r : ℝ) ≤ θ * m := le_trans (by exact_mod_cast rk) kθ
  have sMr : (#I₁ : ℝ) + ⌊ξ * m⌋₊ + ⌊ξ * m⌋₊ + (r + 1) = M := by rw [s2, s3] at sM; exact_mod_cast sM
  have a1 : m - (2 * θ * m + 2 * ξ * m + 1) ≤ (#I₁ : ℝ) := by linarith
  have a2 : (#I₁ : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ ⌊ξ * m⌋₊ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have a3 : m / 2 ≤ (#I₁ : ℝ) := by
    have : θ * m ≤ 1 / 128 * m := by gcongr; linarith
    have : ξ * m ≤ 1 / 32 * m := by gcongr
    linarith
  have a4 : 0 < #I₁ := by have : (0 : ℝ) < #I₁ := by linarith
                          exact_mod_cast this
  have cI1 : Fintype.card {i // i ∈ I₁} = #I₁ := Fintype.card_coe I₁
  have cI3 : Fintype.card {i // i ∈ I₃} = ⌊ξ * m⌋₊ := (Fintype.card_coe I₃).trans s3
  -- parameters
  obtain ⟨U, hU⟩ : ∃ x, x = Real.exp (A₀ * ρ) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have U1 : 1 ≤ U := by rw [hU]; exact Real.one_le_exp (by positivity)
  obtain ⟨c, hc⟩ : ∃ x, x = ((M : ℝ) ^ 10)⁻¹ / 4 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c4 : ((M : ℝ) ^ 10)⁻¹ = 4 * c := by rw [hc]; ring
  have clow : Real.exp (-(10 * lm + 2)) ≤ c := by
    have e2 : 4 ≤ Real.exp 2 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := by gcongr
        _ = _ := by rw [← Real.exp_add]; norm_num
    have e10 : (M : ℝ) ^ 10 ≤ Real.exp (10 * lm) := by
      calc (M : ℝ) ^ 10 ≤ (m : ℝ) ^ 10 := by gcongr
        _ = _ := by rw [← el, ← Real.exp_natCast_mul]; norm_num
    rw [Real.exp_neg, Real.exp_add, hc, mul_inv, div_eq_mul_inv]
    gcongr
  obtain ⟨s, hs⟩ : ∃ x, x = ⌊c₁ * m⌋₊ := ⟨_, rfl⟩
  have s1 : (s : ℝ) ≤ c₁ * m := by rw [hs]; exact Nat.floor_le (by positivity)
  have s2' : c₁ * m / 2 ≤ s := by
    have := Nat.lt_floor_add_one (c₁ * m)
    rw [← hs] at this; linarith
  have pow2 : (2 : ℝ) ^ (s + 1) ≤ Real.exp (c₁ * m + 1) := by
    calc (2 : ℝ) ^ (s + 1) ≤ Real.exp 1 ^ (s + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (s + 1) := by rw [← Real.exp_natCast_mul]; push_cast; rw [mul_one]
      _ ≤ _ := by gcongr
  obtain ⟨b, hb⟩ : ∃ x, x = Real.exp (-(A₁ * ρ)) := ⟨_, rfl⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := M * π * (U + 1) / c) (y := (2 : ℝ))
    (by
      rw [one_le_div c0]
      have : c ≤ 1 := by
        rw [hc]
        have : ((M : ℝ) ^ 10)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by exact_mod_cast M0 : 0 < M)))
        linarith
      have h1M : (1 : ℝ) ≤ M := by exact_mod_cast (by exact_mod_cast M0 : 0 < M)
      have := Real.two_le_pi
      calc c ≤ 1 * 1 * 1 := by linarith
        _ ≤ M * π * (U + 1) := by gcongr <;> linarith) (by norm_num)
  have cnt := most_count (t := t) (p := p) (b := b) (S := Q * ρ) (U := U) (c := c) (d := 4 * ξ * m)
    (ν₀ := Real.exp (-(η * ⌊ξ * m⌋₊))) (ν₁ := Real.exp (-((1 - δ / 2) * m * H))) (s := s) p0 p1'
    (hb ▸ Real.exp_pos _) U0 c0 h12 h13 h23 v₀ ?_ (Real.exp_pos _).le ?_ ?_ ?_ ?_ ?_ (n + 1) ?_
  · rw [c4]
    refine cnt.trans ?_
    have ex : #I₁ + #I₂ + #I₃ = M - (r + 1) := by omega
    rw [ex]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg g0.le _)
    refine error_exp (A₀ := A₀) (T := Tt) (c₁ := c₁) g0.le (hb ▸ Real.exp_pos _) U0 c0 ρ1' (by linarith) s2' c10 ?_ ?_ hA hT hD A00 ?_ Mr ?_
    · rw [← Real.log_le_iff_le_exp g0]
      refine hg.trans ?_
      have : (1 - δ) * m * H ≤ 1 * m * 1 := by gcongr <;> linarith
      rw [one_mul, mul_one] at this
      exact this.trans (le_mul_of_one_le_right m0.le ρ1')
    · have : (2 : ℝ) ≤ Real.exp ρ := by linarith [Real.add_one_le_exp ρ]
      calc 2 / U ≤ Real.exp ρ / Real.exp (A₀ * ρ) := by rw [hU]; gcongr
        _ = _ := by rw [← Real.exp_sub]; congr 1; ring
    · exact mesh_power M0.le Mr el m256 hU U1 c0 clow ρ1 hn1
    · exact bad_factor M0 Mr el m256 hU U1 hb hc hA₁ ρ1 ρ1'
  · intro x hx
    refine (atom_window hη p1 p2 (by positivity) x hx).trans (Real.exp_le_exp.2 ?_)
    rw [cI1, ← hH, ← hl]
    have t1 : (m - (2 * θ * m + 2 * ξ * m + 1)) * H ≤ #I₁ * H := by gcongr
    have t2 : (2 * θ * m + 2 * ξ * m + 1) * H + 4 * ξ * m * l ≤ δ / 2 * m * H := by
      have u1 : (2 * θ * m + 2 * ξ * m + 1) * H ≤ (2 * θ * m + 2 * ξ * m + 1) * 1 := by gcongr
      have u2 : δ / 2 * m * η ≤ δ / 2 * m * H := by gcongr
      have u3 : (2 * ξ + 4 * ξ * l) * m ≤ δ * η / 4 * m := by gcongr
      have u4 : θ * m ≤ δ * η / 32 * m := by gcongr
      have : 0 < δ * η * m := by positivity
      linarith
    linarith
  · calc _ ≤ Real.exp (c₁ * m + 1) * Real.exp (-((1 - δ / 2) * m * H)) := by gcongr
      _ = Real.exp (c₁ * m + 1 - (1 - δ / 2) * m * H) := by rw [← Real.exp_add]; congr 1
      _ ≤ Real.exp (-Real.log (gr t)) := by
          apply Real.exp_le_exp.2
          have u1 : c₁ * m ≤ δ * η / 8 * m := by gcongr
          have u2 : δ / 2 * m * η ≤ δ / 2 * m * H := by gcongr
          have : 0 < δ * η * m := by positivity
          linarith
      _ = 1 / gr t := by rw [Real.exp_neg, Real.exp_log g0, one_div]
      _ ≤ _ := by gcongr
  · rw [hb, Real.log_exp]
    have v := variance_lower hη p1 p2
    have Q1 : A₁ + η ≤ Q * η := by
      have : (A₁ / η + 1) * η ≤ Q * η := by gcongr
      have e : (A₁ / η + 1) * η = A₁ + η := by rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
      linarith
    have Q0 : 0 < Q := by
      have : 0 < A₁ / η := by positivity
      linarith
    have : 8 * (η * (1 / 2)) * (Q * ρ) ≤ 8 * (p * (1 - p)) * (Q * ρ) := by gcongr
    have : (A₁ + η) * ρ ≤ Q * η * ρ := by gcongr
    have : 0 < η * ρ := by positivity
    linarith
  · intro x
    have := bt_max p1 p2 hη x
    rwa [cI3] at this
  · have ab : (14 + A₀) * (1 + lm) ≤ η * ξ / 2 * m := by
      calc _ ≤ (14 + A₀) * (η * ξ / (2 * (14 + A₀)) * m) := by gcongr
        _ = _ := by field_simp
    calc _ ≤ Real.exp (c₁ * m + 1) * Real.exp (-(η * (ξ * m - 1))) := by gcongr
      _ = Real.exp (c₁ * m + 1 - η * (ξ * m - 1)) := by rw [← Real.exp_add]; congr 1
      _ ≤ Real.exp (-(10 * lm + 2) - 1 - A₀ * ρ) := by
          apply Real.exp_le_exp.2
          have u1 : c₁ * m ≤ η * ξ / 8 * m := by gcongr
          have u2 : A₀ * ρ ≤ A₀ * (θ * m + lm) := by gcongr
          have u3 : A₀ * θ * m ≤ η * ξ / 8 * m := by gcongr
          have : 0 < η * ξ * m := by positivity
          have : 0 ≤ A₀ * lm := by positivity
          linarith
      _ = Real.exp (-(10 * lm + 2)) / (Real.exp 1 * U) := by
          rw [Real.exp_sub, Real.exp_sub, div_div, hU]
      _ ≤ _ := by
          gcongr
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc U + 1 ≤ 2 * U := by linarith
            _ ≤ _ := by gcongr
  · have hw := window_tail (J := {i // i ∈ I₁}) (d := 4 * ξ * m) p0.le p1'.le (by positivity) (by rw [cI1]; exact a4)
      (by rw [cI1]
          have : ξ * m ≤ 1 / 32 * m := by gcongr
          linarith)
    refine hw.trans ?_
    rw [cI1]
    have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc _ ≤ Real.exp 1 * Real.exp (-((4 * ξ * m) ^ 2 / (4 * m))) := by gcongr
      _ = Real.exp (1 - 4 * ξ ^ 2 * m) := by
          rw [← Real.exp_add, ar5 m0.ne']
      _ ≤ Real.exp (-(10 * lm + 2)) := by apply Real.exp_le_exp.2; linarith
      _ ≤ c := clow
  · have : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    calc _ = M * π * (U + 1) / 2 ^ (n + 1) := ar1
      _ ≤ c := by
          exact (div_le_iff₀ this).2 ((div_le_iff₀' c0).1 hn2.le)

end MarginGood
