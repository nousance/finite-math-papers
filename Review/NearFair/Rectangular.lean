module

public import Review.Tikhomirov.TheoremA.Level

@[expose] public section

/-!
# Rectangular level estimates with a free norm parameter

The matrix has arbitrary dimensions `m × n`, with `m ≤ n`.  The proof
uses the already proved rounding and lattice-permutation statements.  These
are the deterministic connections needed when finitely many rows are removed
in Proposition B″ of the near-fair proof.
-/

namespace NearFair.Rectangular

open Finset Tikhomirov Tikhomirov.TheoremA

noncomputable section

def LevelEvent (p s L δ ν T : ℝ) {m n : ℕ} (N : Fin m → Fin n → Bool) : Prop :=
  ∃ x ∈ Incomp n δ ν, (shiftMat s N).mulVec x = 0 ∧
    T / 2 ≤ threshold p x L ∧ threshold p x L ≤ T

def GoodPair (p s κ R : ℝ) {m n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n → ℤ)
    (N : Fin m → Fin n → Bool) : Prop :=
  SmallBall p s κ (zvec σ y) ∧ l2norm ((shiftMat s N).mulVec (zvec σ y)) ≤ R

/-- The centred operator-norm failure bound for arbitrary rectangular
matrices, with a free norm constant. -/
theorem prob_spectralBad_le {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 ≤ K) (m n : ℕ) :
    prob (bernMat p (Fin m) (Fin n))
      (fun N => ¬ ∀ x : Fin n → ℝ,
        l2norm ((shiftMat (-p) N).mulVec x) ≤ K * Real.sqrt n * l2norm x) ≤
      (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 * n / 16)) := by
  have hs := Compressible.spectral_event hp0 hp1 m n
    (K := K / 2 * Real.sqrt n) (by positivity)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have he : (K / 2 * Real.sqrt (n : ℝ)) ^ 2 / 4 = K ^ 2 * n / 16 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [he] at hs
  have hmono : prob (bernMat p (Fin m) (Fin n))
      (fun N => ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (shiftMat (-p) N) x‖ ≤
          2 * (K / 2 * Real.sqrt n) * ‖x‖) ≤
      prob (bernMat p (Fin m) (Fin n))
      (fun N => ∀ x : Fin n → ℝ,
        l2norm ((shiftMat (-p) N).mulVec x) ≤ K * Real.sqrt n * l2norm x) := by
    refine prob_mono hlaw.nonneg fun N hN x => ?_
    have h := hN (WithLp.toLp 2 x)
    rw [Compressible.l2norm_mulVec_eq, Compressible.l2norm_eq_norm]
    convert h using 1; ring
  rw [hlaw.prob_not]
  linarith

/-- TeX 2054-2062: if `(B^1 + s 1 1ᵀ) x = 0` and
`‖(B^1 - p 1 1ᵀ) z‖₂ ≤ K √n ‖z‖₂` for all `z`, then
`‖(B^1 + s 1 1ᵀ) Y‖₂ ≤ (K + C)n` for `Y = Y(p, x, L, s)`: the difference
`Y - (√n/T_p) x` is in `[-1, 1]^n` (property (a)) and its coordinates
sum to at most `C √n` in absolute value (property (d)). -/
theorem l2norm_mulVec_spv_le {C c p L s K : ℝ} {m n : ℕ} {x : Fin n → ℝ}
    {Y : Fin n → ℤ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hs0 : -1 ≤ s) (hs1 : s ≤ 0)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hmn : m ≤ n) (hY : IsSpv C c p x L s Y) (N : Fin m → Fin n → Bool)
    (hN : ∀ z : Fin n → ℝ, l2norm ((shiftMat (-p) N).mulVec z)
      ≤ K * Real.sqrt (n : ℝ) * l2norm z)
    (hx : (shiftMat s N).mulVec x = 0) :
    l2norm ((shiftMat s N).mulVec fun i => (Y i : ℝ)) ≤ (K + C) * (n : ℝ) := by
  have hclose := hY.close
  have hsum := hY.sum_close
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Real.sqrt (n : ℝ) / threshold p x L = a := ⟨_, rfl⟩
  rw [ha] at hsum
  simp only [ha] at hclose
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℝ, d = fun i => (Y i : ℝ) - a * x i := ⟨_, rfl⟩
  have hdi : ∀ i, d i = (Y i : ℝ) - a * x i := fun i => by rw [hd]
  have hsm : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hYd : (fun i => (Y i : ℝ)) = d + a • x := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdi]
    ring
  have hmv : (shiftMat s N).mulVec (fun i => (Y i : ℝ)) = (shiftMat s N).mulVec d := by
    rw [hYd, Matrix.mulVec_add, Matrix.mulVec_smul, hx, smul_zero, add_zero]
  have hd1 : ∀ i, |d i| ≤ 1 := fun i => by
    rw [hdi, abs_sub_comm]
    exact hclose i
  have hdn : l2norm d ≤ Real.sqrt (n : ℝ) := by
    unfold l2norm
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, d i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one (d i)).mpr (hd1 i)
      _ = (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsd : ∑ i, d i = ∑ i, (Y i : ℝ) - a * ∑ i, x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hdi i
  have hsd' : |∑ i, d i| ≤ C * Real.sqrt (n : ℝ) := by
    rw [hsd, abs_sub_comm]
    exact hsum
  rw [hmv, Compressible.shiftMat_mulVec_eq s p N d]
  refine (Compressible.l2norm_add_le _ _).trans ?_
  rw [Compressible.l2norm_const]
  have hmm : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h1 : l2norm ((shiftMat (-p) N).mulVec d) ≤ K * (n : ℝ) := by
    have h := (hN d).trans (mul_le_mul_of_nonneg_left hdn (mul_nonneg hK hsm))
    rwa [mul_assoc, hmm] at h
  have hsp : |s + p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |(s + p) * ∑ j, d j| ≤ C * Real.sqrt (n : ℝ) := by
    rw [abs_mul]
    calc |s + p| * |∑ j, d j| ≤ 1 * (C * Real.sqrt (n : ℝ)) :=
          mul_le_mul hsp hsd' (abs_nonneg _) zero_le_one
      _ = C * Real.sqrt (n : ℝ) := one_mul _
  have hnm : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn)
  have h3 : |(s + p) * ∑ j, d j| * Real.sqrt (m : ℝ) ≤ C * (n : ℝ) := by
    have h := mul_le_mul h2 hnm (Real.sqrt_nonneg _) (mul_nonneg hC hsm)
    rwa [mul_assoc, hmm] at h
  linarith

/-! ## From the level event to a pair `(σ, y)` (TeX 1992-2040) -/

/-- **The deterministic step at one level.** On the event that
`‖(B^1 - p 1 1ᵀ) z‖₂ ≤ K √n ‖z‖₂` for all `z`, the level event gives a
permutation `σ` of the set of Corollary 5.5 and a point `y ∈ D` with the two
properties of `GoodPair`. `Perms` and `hPerms` are the set of permutations of
Corollary 5.5 and its property at the given parameters. -/
theorem exists_goodPair {C₅₃ c₅₃ p s L δ ν T L₄₃ K : ℝ} {m n : ℕ} (hC : 0 ≤ C₅₃) (hc : 0 ≤ c₅₃) (hK : 0 ≤ K) (hmn : m ≤ n)
    (hspv : Statements.spvExists C₅₃ c₅₃) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hs0 : -1 ≤ s)
    (hs1 : s ≤ 0) (hL : 1 ≤ L) (hT : 0 < T) (hT2 : T ≤ ν / 2)
    (hL43 : 6 * L₄₃ ≤ c₅₃ * L * ν) (Perms : Finset (Equiv.Perm (Fin n)))
    (hPerms : ∀ x ∈ Incomp (n) δ ν, T / 2 ≤ threshold p x L → threshold p x L ≤ T →
      ∀ Y : Fin n → ℤ, IsSpv C₅₃ c₅₃ p x L s Y →
        ∃ σ ∈ Perms, ∀ i : Fin n, Y (σ i) ∈ boxA (n) δ ν T i)
    (N : Fin m → Fin n → Bool)
    (hN : ∀ z : Fin n → ℝ, l2norm ((shiftMat (-p) N).mulVec z)
      ≤ K * Real.sqrt (n : ℝ) * l2norm z)
    (hE : LevelEvent p s L δ ν T N) :
    ∃ σ ∈ Perms, ∃ y ∈ setD p L₄₃ (n) (⌊ν / T⌋₊ - 1) (boxA (n) δ ν T),
      GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt (n : ℝ))
        ((K + C₅₃) * (n : ℝ)) σ y N := by
  obtain ⟨x, hx, hx0, hTl, hTu⟩ := hE
  obtain ⟨Y, hY⟩ := hspv (n) p s L hp0 hp1 hs0 hs1 hL x hx.1
  obtain ⟨σ, hσ, hmem⟩ := hPerms x hx hTl hTu Y hY
  have hz : zvec σ (fun i => Y (σ i)) = fun i => (Y i : ℝ) := by
    funext i
    show ((Y (σ (σ.symm i)) : ℤ) : ℝ) = (Y i : ℝ)
    rw [Equiv.apply_symm_apply]
  refine ⟨σ, hσ, fun i => Y (σ i), ?_, ?_⟩
  · -- membership in `D`: properties (c) and Corollary 5.5
    unfold setD
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨hmem, ?_⟩
    rw [bernLevy_perm p σ (fun i => (Y i : ℝ))]
    obtain ⟨N₀, hN₀, hN1, -, -, -⟩ := Lattice5.floor_facts hT hT2
    have hhalf := Lattice5.half_threshold_ge hT hT2
    rw [hN₀] at hhalf ⊢
    have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast hN1
    have hlev := hY.levy_ge
    have h1 : L₄₃ / N₀ ≤ c₅₃ * L * (ν / (6 * N₀)) := by
      rw [div_le_iff₀ hNpos]
      have e : c₅₃ * L * (ν / (6 * (N₀ : ℝ))) * N₀ = c₅₃ * L * ν / 6 := by
        field_simp
      rw [e]
      linarith
    have hcL : 0 ≤ c₅₃ * L := mul_nonneg hc (by linarith)
    have h2 : c₅₃ * L * (ν / (6 * N₀)) ≤ c₅₃ * L * threshold p x L :=
      mul_le_mul_of_nonneg_left (hhalf.trans hTl) hcL
    exact h1.trans (h2.trans hlev)
  · unfold GoodPair
    rw [hz]
    exact ⟨smallBall_of_spv hC (by linarith) hp0.le (by linarith) hs0 hs1 hY hTu,
      l2norm_mulVec_spv_le hp0 hp1 hs0 hs1 hC hK hmn hY N hN hx0⟩


/-- **Tensorization for one vector** (TeX 2042-2053). If `z` has the
small-ball property with constant `κ`, then
`P{‖(B^1 + s 1 1ᵀ) z‖₂ ≤ B (m+1)} ≤ (C₃₂ κ · 2 B √(m+1))^m`, for `B ≥ 1`,
`m ≥ 1`. If `z` does not have the property the event below is empty. -/
theorem prob_goodPair_le {Ct : ℝ} (hCt : 0 < Ct) (htens : TensWith Ct) {p s κ B : ℝ} {m n : ℕ}
    (hn : 1 ≤ n) (hn4 : n ≤ 4 * m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ : 0 < κ) (hB : 1 ≤ B)
    (z : Fin n → ℝ) :
    prob (bernMat p (Fin m) (Fin n))
        (fun N => SmallBall p s κ z
          ∧ l2norm ((shiftMat s N).mulVec z) ≤ B * (n : ℝ))
      ≤ (Ct * κ * (2 * B * Real.sqrt (n : ℝ))) ^ m := by
  have hB0 : 0 ≤ B := by linarith
  have hsm : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  by_cases hSB : SmallBall p s κ z
  · have hlawV := isLaw_bernVec hp0 hp1 (Fin n)
    have hrow : ∀ ε : ℝ, Real.sqrt (n : ℝ) ≤ ε → ∀ _k : Fin m,
        prob (bernVec p (Fin n)) (fun v => |bsum z v + s * ∑ j, z j| ≤ ε) ≤ κ * ε :=
      fun ε hε _ => hSB ε hε
    have hε : Real.sqrt (n : ℝ) ≤ 2 * B * Real.sqrt (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * B by linarith) hsm.le
      linarith
    have hT := htens m (fun _ => Fin n → Bool) (fun _ => bernVec p (Fin n))
      (fun _ => hlawV) (fun _ v => bsum z v + s * ∑ j, z j) (Real.sqrt (n : ℝ)) κ
      hsm hκ hrow (2 * B * Real.sqrt (n : ℝ)) hε
    refine le_trans ?_ hT
    refine prob_mono (isLaw_bernMat hp0 hp1 _ _).nonneg fun N hN => ?_
    have hvec : (fun k => bsum z (N k) + s * ∑ j, z j) = (shiftMat s N).mulVec z := by
      funext k
      rw [shiftMat_mulVec]
    show l2norm (fun k => bsum z (N k) + s * ∑ j, z j)
      ≤ 2 * B * Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ)
    rw [hvec]
    refine hN.2.trans ?_
    have h5 : (n : ℝ) ≤ 2 ^ 2 * (m : ℝ) := by
      have h : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hn4
      nlinarith
    have h4 : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt (2 ^ 2 * (m : ℝ)) := Real.sqrt_le_sqrt h5
        _ = 2 * Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hmm : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)
        = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc B * (n : ℝ)
        = B * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hmm]
      _ ≤ B * (Real.sqrt (n : ℝ) * (2 * Real.sqrt (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hsm.le) hB0
      _ = 2 * B * Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) := by ring
  · rw [Rounding.prob_eq_zero _ fun N h => hSB h.1]
    exact pow_nonneg (mul_nonneg (mul_nonneg hCt.le hκ.le)
      (mul_nonneg (mul_nonneg zero_le_two hB0) hsm.le)) m


/-- The tensorization base with a free centred norm constant. -/
def tensorBase (Ct C Knorm : ℝ) : ℝ := 2 * Ct * C * (1 + C) * (Knorm + C)

theorem tensorBase_pos {Ct C Knorm : ℝ} (hCt : 0 < Ct) (hC : 0 < C)
    (hKnorm : 0 ≤ Knorm) : 0 < tensorBase Ct C Knorm := by
  unfold tensorBase
  positivity

/-- **The probability of one dyadic level** (TeX 2063-2087). -/
theorem prob_levelEvent_le {Ct C₅₃ c₅₃ C₅₄ p s L δ ν T L₄₃ K M Knorm : ℝ} {m n : ℕ} (hCt : 0 < Ct)
    (htens : TensWith Ct) (hC : 0 < C₅₃) (hc : 0 ≤ c₅₃) (hC4 : 0 ≤ C₅₄)
    (hspv : Statements.spvExists C₅₃ c₅₃)
    (hperm : Statements.permutationsCorollaryWith C₅₃ c₅₃ C₅₄)
    (hn : 2 ≤ n) (hmn : m ≤ n) (hn4 : n ≤ 4 * m) (hKnorm : 1 ≤ Knorm) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hs0 : -1 ≤ s) (hs1 : s ≤ 0) (hL : 1 ≤ L)
    (hδn : 1 / (n : ℝ) ≤ δ) (hδ : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hT : 0 < T) (hT2 : T ≤ ν / 2) (hL43 : 6 * L₄₃ ≤ c₅₃ * L * ν)
    (hadm : Admissible (⌊ν / T⌋₊ - 1) n K δ (boxA n δ ν T))
    (hanti : ((setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)).card : ℝ)
      ≤ Real.exp (-(M * (n : ℝ)))
        * ((Fintype.piFinset (boxA n δ ν T)).card : ℝ)) :
    prob (bernMat p (Fin m) (Fin n)) (LevelEvent p s L δ ν T)
      ≤ (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(Knorm ^ 2 * n / 16))
        + C₅₄ ^ n
          * (Real.exp (-(M * (n : ℝ)))
            * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n)
          * (tensorBase Ct C₅₃ Knorm * L * T) ^ m := by
  have hp1' : p ≤ 1 := by linarith
  have hLpos : 0 < L := by linarith
  have hlaw := isLaw_bernMat hp0.le hp1' (Fin m) (Fin n)
  have hsm : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  obtain ⟨Perms, hcard, hPerms⟩ := hperm n (by omega)
  have hPerms' : ∀ x ∈ Incomp n δ ν, T / 2 ≤ threshold p x L → threshold p x L ≤ T →
      ∀ Y : Fin n → ℤ, IsSpv C₅₃ c₅₃ p x L s Y →
        ∃ σ ∈ Perms, ∀ i : Fin n, Y (σ i) ∈ boxA n δ ν T i :=
    fun x hx h1 h2 Y hY =>
      hPerms p δ s ν L T hp0 hp1 hδn hδ hs0 hs1 hν hν1 hL hT x hx h1 h2 Y hY
  have h2 := prob_spectralBad_le hp0.le hp1' (by linarith : 0 ≤ Knorm) m n
  -- the level event is inside the union
  have hincl : ∀ N : Fin m → Fin n → Bool, LevelEvent p s L δ ν T N →
      (¬ ∀ z : Fin n → ℝ, l2norm ((shiftMat (-p) N).mulVec z)
          ≤ Knorm * Real.sqrt (n : ℝ) * l2norm z)
      ∨ ∃ σ ∈ Perms, ∃ y ∈ setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T),
          GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt (n : ℝ))
            ((Knorm + C₅₃) * (n : ℝ)) σ y N := by
    intro N hE
    by_cases hN : ∀ z : Fin n → ℝ, l2norm ((shiftMat (-p) N).mulVec z)
        ≤ Knorm * Real.sqrt (n : ℝ) * l2norm z
    · exact Or.inr (exists_goodPair hC.le hc (by linarith) hmn hspv hp0 hp1 hs0 hs1 hL hT hT2 hL43 Perms
        hPerms' N hN hE)
    · exact Or.inl hN
  have h1 := (prob_mono hlaw.nonneg hincl).trans (prob_or_le hlaw.nonneg _ _)
  -- one pair
  have hκ : 0 < C₅₃ * (1 + C₅₃) * L * T / Real.sqrt (n : ℝ) := by positivity
  have hg : Ct * (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt (n : ℝ))
      * (2 * (Knorm + C₅₃) * Real.sqrt (n : ℝ)) = tensorBase Ct C₅₃ Knorm * L * T := by
    unfold tensorBase
    field_simp
  have hpair : ∀ σ ∈ Perms,
      ∀ y ∈ setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T),
      prob (bernMat p (Fin m) (Fin n))
          (fun N => GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt (n : ℝ))
            ((Knorm + C₅₃) * (n : ℝ)) σ y N)
        ≤ (tensorBase Ct C₅₃ Knorm * L * T) ^ m := by
    intro σ _ y _
    have h := prob_goodPair_le hCt htens (s := s) (by omega) hn4 hp0.le hp1' hκ
      (show (1 : ℝ) ≤ Knorm + C₅₃ by linarith) (zvec σ y)
    rw [hg] at h
    exact h
  have h3 : prob (bernMat p (Fin m) (Fin n))
        (fun N => ∃ σ ∈ Perms,
          ∃ y ∈ setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T),
            GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt (n : ℝ))
              ((Knorm + C₅₃) * (n : ℝ)) σ y N)
      ≤ ∑ _σ ∈ Perms, ∑ _y ∈ setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T),
          (tensorBase Ct C₅₃ Knorm * L * T) ^ m :=
    (prob_exists_le hlaw.nonneg Perms
      (fun σ N => ∃ y ∈ setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T),
        GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt (n : ℝ))
          ((Knorm + C₅₃) * (n : ℝ)) σ y N)).trans
      (Finset.sum_le_sum fun σ hσ =>
        (prob_exists_le hlaw.nonneg _
          (fun y N => GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt (n : ℝ))
            ((Knorm + C₅₃) * (n : ℝ)) σ y N)).trans
          (Finset.sum_le_sum fun y hy => hpair σ hσ y hy))
  -- cardinalities
  have hbox : ((Fintype.piFinset (boxA n δ ν T)).card : ℝ)
      ≤ (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact hadm.card_le
  have hD : ((setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)).card : ℝ)
      ≤ Real.exp (-(M * (n : ℝ))) * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n :=
    hanti.trans (mul_le_mul_of_nonneg_left hbox (Real.exp_pos _).le)
  have hg0 : 0 ≤ tensorBase Ct C₅₃ Knorm * L * T :=
    mul_nonneg (mul_nonneg (tensorBase_pos hCt hC (by linarith)).le hLpos.le) hT.le
  have hsum : ∑ _σ ∈ Perms, ∑ _y ∈ setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T),
        (tensorBase Ct C₅₃ Knorm * L * T) ^ m
      = (Perms.card : ℝ)
        * (((setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)).card : ℝ)
          * (tensorBase Ct C₅₃ Knorm * L * T) ^ m) := by
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hfinal : (Perms.card : ℝ)
        * (((setD p L₄₃ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)).card : ℝ)
          * (tensorBase Ct C₅₃ Knorm * L * T) ^ m)
      ≤ C₅₄ ^ n
          * (Real.exp (-(M * (n : ℝ)))
            * (K * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n)
          * (tensorBase Ct C₅₃ Knorm * L * T) ^ m := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hcard hD (Nat.cast_nonneg _) (pow_nonneg hC4 _)) (pow_nonneg hg0 _)
  rw [hsum] at h3
  linarith

end

end NearFair.Rectangular
