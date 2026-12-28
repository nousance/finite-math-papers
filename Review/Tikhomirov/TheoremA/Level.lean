module

public import Review.Tikhomirov.TheoremA.Deterministic
public import Review.Tikhomirov.Tensorization
public import Review.Tikhomirov.Compressible.SpectralNorm
public import Review.Tikhomirov.Rounding.Moments

@[expose] public section

/-!
# Proof of Theorem A: the probability of one dyadic level

TeX 2042-2087. For the `n × (n+1)` matrix `B^1` and a level `T ∈ (0, ν/2]`:

`P{LevelEvent} ≤ 2^{-(n+1)} + C₅₄^{n+1} · e^{-M(n+1)} (K N₀)^{n+1} · (G L T)^n`,

where `N₀ = ⌊ν/T⌋ - 1`, `G = 2 C₃₂ C₅₃ (1 + C₅₃)(12 + C₅₃)` (`gconst`; `C₃₂` the
constant of the tensorization lemma, `12` the constant of the norm bound), the
box `𝒜(n+1, δ, ν, T)` is `(N₀, n+1, K, δ)`-admissible and the conclusion of
Corollary 4.3 holds for it with the constants `L₄₃`, `M` (`prob_levelEvent_le`).

Steps: the event that the norm bound fails has probability at most `2^{-(n+1)}`
(`Compressible.spectral_event_plain`); on its complement the level event gives
a pair `(σ, y)` (`exists_goodPair`); union bound over `σ ∈ Π` and `y ∈ D`; for
each pair the tensorization lemma (`prob_goodPair_le`, TeX 2048-2053, with
`ε = 2(12 + C₅₃)√(n+1)` in Lemma 3.2 (1)); `|Π| ≤ C₅₄^{n+1}`;
`|D| ≤ e^{-M(n+1)} |𝒜| ≤ e^{-M(n+1)} (K N₀)^{n+1}`.
-/

namespace Tikhomirov.TheoremA

open Finset

noncomputable section

/-- The body of `Statements.tensorizationOne` for a given value of the
constant. -/
def TensWith (C : ℝ) : Prop :=
  ∀ (m : ℕ) (α : Fin m → Type) [∀ k, Fintype (α k)] (μ : ∀ k, α k → ℝ),
    (∀ k, IsLaw (μ k)) →
    ∀ (ξ : ∀ k, α k → ℝ) (ε₀ K : ℝ), 0 < ε₀ → 0 < K →
      (∀ ε : ℝ, ε₀ ≤ ε → ∀ k, prob (μ k) (fun a => |ξ k a| ≤ ε) ≤ K * ε) →
      ∀ ε : ℝ, ε₀ ≤ ε →
        prob (piW μ) (fun ω => l2norm (fun k => ξ k (ω k)) ≤ ε * Real.sqrt m)
          ≤ (C * K * ε) ^ m

/-- Lemma 3.2 (1) holds with some positive constant. -/
theorem exists_tensWith : ∃ C : ℝ, 0 < C ∧ TensWith C :=
  tensorization_one_holds

/-- The constant `2 C₃₂ C₅₃ (1 + C₅₃)(12 + C₅₃)` of TeX 2069-2070 (there
`2 (C + C₅₃) C₃₂ C₅₃ (1 + C₅₃)` with `C` the constant of the norm bound). -/
def gconst (Ct C₅₃ : ℝ) : ℝ := 2 * Ct * C₅₃ * (1 + C₅₃) * (12 + C₅₃)

theorem gconst_pos {Ct C₅₃ : ℝ} (hCt : 0 < Ct) (hC : 0 < C₅₃) : 0 < gconst Ct C₅₃ := by
  unfold gconst
  positivity

/-- **Tensorization for one vector** (TeX 2042-2053). If `z` has the
small-ball property with constant `κ`, then
`P{‖(B^1 + s 1 1ᵀ) z‖₂ ≤ B (n+1)} ≤ (C₃₂ κ · 2 B √(n+1))^n`, for `B ≥ 1`,
`n ≥ 1`. If `z` does not have the property the event below is empty. -/
theorem prob_goodPair_le {Ct : ℝ} (hCt : 0 < Ct) (htens : TensWith Ct) {p s κ B : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 < κ) (hB : 1 ≤ B)
    (z : Fin (n + 1) → ℝ) :
    prob (bernMat p (Fin n) (Fin (n + 1)))
        (fun N => SmallBall p s κ z
          ∧ l2norm ((shiftMat s N).mulVec z) ≤ B * ((n + 1 : ℕ) : ℝ))
      ≤ (Ct * κ * (2 * B * Real.sqrt ((n + 1 : ℕ) : ℝ))) ^ n := by
  have hB0 : 0 ≤ B := by linarith
  have hsm : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  by_cases hSB : SmallBall p s κ z
  · have hlawV := isLaw_bernVec hp0 hp1 (Fin (n + 1))
    have hrow : ∀ ε : ℝ, Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ε → ∀ _k : Fin n,
        prob (bernVec p (Fin (n + 1))) (fun v => |bsum z v + s * ∑ j, z j| ≤ ε) ≤ κ * ε :=
      fun ε hε _ => hSB ε hε
    have hε : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * B * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * B by linarith) hsm.le
      linarith
    have hT := htens n (fun _ => Fin (n + 1) → Bool) (fun _ => bernVec p (Fin (n + 1)))
      (fun _ => hlawV) (fun _ v => bsum z v + s * ∑ j, z j) (Real.sqrt ((n + 1 : ℕ) : ℝ)) κ
      hsm hκ hrow (2 * B * Real.sqrt ((n + 1 : ℕ) : ℝ)) hε
    refine le_trans ?_ hT
    refine prob_mono (isLaw_bernMat hp0 hp1 _ _).nonneg fun N hN => ?_
    have hvec : (fun k => bsum z (N k) + s * ∑ j, z j) = (shiftMat s N).mulVec z := by
      funext k
      rw [shiftMat_mulVec]
    show l2norm (fun k => bsum z (N k) + s * ∑ j, z j)
      ≤ 2 * B * Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
    rw [hvec]
    refine hN.2.trans ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h5 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ 2 * (n : ℝ) := by
      push_cast
      linarith
    have h4 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      calc Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (2 ^ 2 * (n : ℝ)) := Real.sqrt_le_sqrt h5
        _ = 2 * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hmm : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)
        = ((n + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc B * ((n + 1 : ℕ) : ℝ)
        = B * (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by rw [hmm]
      _ ≤ B * (Real.sqrt ((n + 1 : ℕ) : ℝ) * (2 * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hsm.le) hB0
      _ = 2 * B * Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) := by ring
  · rw [Rounding.prob_eq_zero _ fun N h => hSB h.1]
    exact pow_nonneg (mul_nonneg (mul_nonneg hCt.le hκ.le)
      (mul_nonneg (mul_nonneg zero_le_two hB0) hsm.le)) n

/-- **The probability of one dyadic level** (TeX 2063-2087). -/
theorem prob_levelEvent_le {Ct C₅₃ c₅₃ C₅₄ p s L δ ν T L₄₃ K M : ℝ} {n : ℕ} (hCt : 0 < Ct)
    (htens : TensWith Ct) (hC : 0 < C₅₃) (hc : 0 ≤ c₅₃) (hC4 : 0 ≤ C₅₄)
    (hspv : Statements.spvExists C₅₃ c₅₃)
    (hperm : Statements.permutationsCorollaryWith C₅₃ c₅₃ C₅₄)
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hs0 : -1 ≤ s) (hs1 : s ≤ 0) (hL : 1 ≤ L)
    (hδn : 1 / ((n + 1 : ℕ) : ℝ) ≤ δ) (hδ : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hT : 0 < T) (hT2 : T ≤ ν / 2) (hL43 : 6 * L₄₃ ≤ c₅₃ * L * ν)
    (hadm : Admissible (⌊ν / T⌋₊ - 1) (n + 1) K δ (boxA (n + 1) δ ν T))
    (hanti : ((setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T)).card : ℝ)
      ≤ Real.exp (-(M * ((n + 1 : ℕ) : ℝ)))
        * ((Fintype.piFinset (boxA (n + 1) δ ν T)).card : ℝ)) :
    prob (bernMat p (Fin n) (Fin (n + 1))) (LevelEvent p s L δ ν T)
      ≤ (1 / 2) ^ (n + 1)
        + C₅₄ ^ (n + 1)
          * (Real.exp (-(M * ((n + 1 : ℕ) : ℝ)))
            * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ (n + 1))
          * (gconst Ct C₅₃ * L * T) ^ n := by
  have hp1' : p ≤ 1 := by linarith
  have hLpos : 0 < L := by linarith
  have hlaw := isLaw_bernMat hp0.le hp1' (Fin n) (Fin (n + 1))
  have hsm : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  obtain ⟨Perms, hcard, hPerms⟩ := hperm (n + 1) (by omega)
  have hPerms' : ∀ x ∈ Incomp (n + 1) δ ν, T / 2 ≤ threshold p x L → threshold p x L ≤ T →
      ∀ Y : Fin (n + 1) → ℤ, IsSpv C₅₃ c₅₃ p x L s Y →
        ∃ σ ∈ Perms, ∀ i : Fin (n + 1), Y (σ i) ∈ boxA (n + 1) δ ν T i :=
    fun x hx h1 h2 Y hY =>
      hPerms p δ s ν L T hp0 hp1 hδn hδ hs0 hs1 hν hν1 hL hT x hx h1 h2 Y hY
  -- the norm event
  have hspec : 1 - (1 / 2 : ℝ) ^ (n + 1)
      ≤ prob (bernMat p (Fin n) (Fin (n + 1))) (fun N => ∀ z : Fin (n + 1) → ℝ,
        l2norm ((shiftMat (-p) N).mulVec z)
          ≤ 12 * Real.sqrt ((n + 1 : ℕ) : ℝ) * l2norm z) :=
    Compressible.spectral_event_plain hp0.le hp1' (n + 1)
  have h2 : prob (bernMat p (Fin n) (Fin (n + 1))) (fun N => ¬ ∀ z : Fin (n + 1) → ℝ,
        l2norm ((shiftMat (-p) N).mulVec z)
          ≤ 12 * Real.sqrt ((n + 1 : ℕ) : ℝ) * l2norm z) ≤ (1 / 2) ^ (n + 1) := by
    rw [hlaw.prob_not]
    linarith
  -- the level event is inside the union
  have hincl : ∀ N : Fin n → Fin (n + 1) → Bool, LevelEvent p s L δ ν T N →
      (¬ ∀ z : Fin (n + 1) → ℝ, l2norm ((shiftMat (-p) N).mulVec z)
          ≤ 12 * Real.sqrt ((n + 1 : ℕ) : ℝ) * l2norm z)
      ∨ ∃ σ ∈ Perms, ∃ y ∈ setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T),
          GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt ((n + 1 : ℕ) : ℝ))
            ((12 + C₅₃) * ((n + 1 : ℕ) : ℝ)) σ y N := by
    intro N hE
    by_cases hN : ∀ z : Fin (n + 1) → ℝ, l2norm ((shiftMat (-p) N).mulVec z)
        ≤ 12 * Real.sqrt ((n + 1 : ℕ) : ℝ) * l2norm z
    · exact Or.inr (exists_goodPair hC.le hc hspv hp0 hp1 hs0 hs1 hL hT hT2 hL43 Perms
        hPerms' N hN hE)
    · exact Or.inl hN
  have h1 := (prob_mono hlaw.nonneg hincl).trans (prob_or_le hlaw.nonneg _ _)
  -- one pair
  have hκ : 0 < C₅₃ * (1 + C₅₃) * L * T / Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
  have hg : Ct * (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt ((n + 1 : ℕ) : ℝ))
      * (2 * (12 + C₅₃) * Real.sqrt ((n + 1 : ℕ) : ℝ)) = gconst Ct C₅₃ * L * T := by
    unfold gconst
    field_simp
  have hpair : ∀ σ ∈ Perms,
      ∀ y ∈ setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T),
      prob (bernMat p (Fin n) (Fin (n + 1)))
          (fun N => GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt ((n + 1 : ℕ) : ℝ))
            ((12 + C₅₃) * ((n + 1 : ℕ) : ℝ)) σ y N)
        ≤ (gconst Ct C₅₃ * L * T) ^ n := by
    intro σ _ y _
    have h := prob_goodPair_le hCt htens (s := s) hn hp0.le hp1' hκ
      (show (1 : ℝ) ≤ 12 + C₅₃ by linarith) (zvec σ y)
    rw [hg] at h
    exact h
  have h3 : prob (bernMat p (Fin n) (Fin (n + 1)))
        (fun N => ∃ σ ∈ Perms,
          ∃ y ∈ setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T),
            GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt ((n + 1 : ℕ) : ℝ))
              ((12 + C₅₃) * ((n + 1 : ℕ) : ℝ)) σ y N)
      ≤ ∑ _σ ∈ Perms, ∑ _y ∈ setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T),
          (gconst Ct C₅₃ * L * T) ^ n :=
    (prob_exists_le hlaw.nonneg Perms
      (fun σ N => ∃ y ∈ setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T),
        GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt ((n + 1 : ℕ) : ℝ))
          ((12 + C₅₃) * ((n + 1 : ℕ) : ℝ)) σ y N)).trans
      (Finset.sum_le_sum fun σ hσ =>
        (prob_exists_le hlaw.nonneg _
          (fun y N => GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt ((n + 1 : ℕ) : ℝ))
            ((12 + C₅₃) * ((n + 1 : ℕ) : ℝ)) σ y N)).trans
          (Finset.sum_le_sum fun y hy => hpair σ hσ y hy))
  -- cardinalities
  have hbox : ((Fintype.piFinset (boxA (n + 1) δ ν T)).card : ℝ)
      ≤ (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ (n + 1) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact hadm.card_le
  have hD : ((setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T)).card : ℝ)
      ≤ Real.exp (-(M * ((n + 1 : ℕ) : ℝ))) * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ (n + 1) :=
    hanti.trans (mul_le_mul_of_nonneg_left hbox (Real.exp_pos _).le)
  have hg0 : 0 ≤ gconst Ct C₅₃ * L * T :=
    mul_nonneg (mul_nonneg (gconst_pos hCt hC).le hLpos.le) hT.le
  have hsum : ∑ _σ ∈ Perms, ∑ _y ∈ setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T),
        (gconst Ct C₅₃ * L * T) ^ n
      = (Perms.card : ℝ)
        * (((setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T)).card : ℝ)
          * (gconst Ct C₅₃ * L * T) ^ n) := by
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hfinal : (Perms.card : ℝ)
        * (((setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T)).card : ℝ)
          * (gconst Ct C₅₃ * L * T) ^ n)
      ≤ C₅₄ ^ (n + 1)
          * (Real.exp (-(M * ((n + 1 : ℕ) : ℝ)))
            * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ (n + 1))
          * (gconst Ct C₅₃ * L * T) ^ n := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hcard hD (Nat.cast_nonneg _) (pow_nonneg hC4 _)) (pow_nonneg hg0 _)
  rw [hsum] at h3
  linarith

end

end Tikhomirov.TheoremA
