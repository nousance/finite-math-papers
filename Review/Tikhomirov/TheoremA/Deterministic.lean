module

public import Review.Tikhomirov.TheoremA.Perm
public import Review.Tikhomirov.Compressible.Bridge
public import Review.Tikhomirov.Lattice5.Remarks

@[expose] public section

/-!
# Proof of Theorem A: the deterministic step at one dyadic level

TeX 1992-2040 and 2054-2062. Fix a level `T` and an outcome `N` of the
`n × (n+1)` matrix `B^1 + s 1 1ᵀ` (the paper's `(n-1) × n` matrix with `n + 1`
in the place of `n`). Suppose some `x ∈ Incomp(δ, ν)` with
`T/2 ≤ T_p(x, L) ≤ T` is in the kernel of `N` (`LevelEvent`) and that
`‖(B^1 - p 1 1ᵀ) z‖₂ ≤ 12 √(n+1) ‖z‖₂` for all `z`. Then
(`exists_goodPair`) there are a permutation `σ` from the set of Corollary 5.5
and a point `y` of

  `D = {y ∈ 𝒜(n+1, δ, ν, T) : L(∑ b_i y_i, √(n+1)) ≥ L₄₃ / N₀}`, `N₀ = ⌊ν/T⌋ - 1`

(`setD`) such that the integer vector `z = (y_{σ⁻¹(i)})_i` (`zvec`; it is the
vector `Y(p, x, L, s)`) has

* the small-ball property (TeX 2008-2012, the combination of (b) and (d)):
  `P{|∑ b_i z_i + s ∑ z_i| ≤ u} ≤ (C₅₃(1+C₅₃) L T/√(n+1)) u` for `u ≥ √(n+1)`
  (`SmallBall`, `smallBall_of_spv`);
* `‖(B^1 + s 1 1ᵀ) z‖₂ ≤ (12 + C₅₃)(n+1)` (`l2norm_mulVec_spv_le`,
  TeX 2054-2061 with `C = 12`).

Differences from the paper's text, all recorded in the report of this
directory: the set `D` here has only the first of the two clauses of
TeX 2015-2019 (the small-ball clause is carried by the event `GoodPair`
instead, for the un-permuted vector, so that no permutation invariance of the
small-ball probabilities is needed); the lower bound for the concentration
function uses `T/2 ≥ ν/(6 N₀)` (`Lattice5.half_threshold_ge`) in the place of
the inequality `T/2 ≥ ν/(4N)` of TeX 2003, which is false for `2 < ν/T < 3`.
-/

namespace Tikhomirov.TheoremA

open Finset

noncomputable section

/-! ## Definitions -/

/-- The small-ball property of TeX 2008-2012 with constant `κ`:
`P{|∑ b_i z_i + s ∑ z_i| ≤ u} ≤ κ u` for all `u ≥ √m`. -/
def SmallBall (p s κ : ℝ) {m : ℕ} (z : Fin m → ℝ) : Prop :=
  ∀ u : ℝ, Real.sqrt m ≤ u →
    prob (bernVec p (Fin m)) (fun v => |bsum z v + s * ∑ i, z i| ≤ u) ≤ κ * u

/-- The real vector `(y_{σ⁻¹(i)})_i`. If `y_i = Y_{σ(i)}` this is `Y`. -/
def zvec {m : ℕ} (σ : Equiv.Perm (Fin m)) (y : Fin m → ℤ) : Fin m → ℝ :=
  fun i => (y (σ.symm i) : ℝ)

open Classical in
/-- The set `D` of TeX 2013-2021 (its first clause), for a box `A` and the
threshold `L₄₃ / N` of Corollary 4.3. -/
def setD (p L₄₃ : ℝ) (m N : ℕ) (A : Fin m → Finset ℤ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset A).filter fun y : Fin m → ℤ =>
    L₄₃ / N ≤ bernLevy p (fun i => (y i : ℝ)) (Real.sqrt m)

/-- The event of TeX 2036-2040 for one dyadic level, for the matrix
`N = B^1` with `n` rows and `n + 1` columns: some incompressible `x` with
`T/2 ≤ T_p(x, L) ≤ T` satisfies `(B^1 + s 1 1ᵀ) x = 0`. -/
def LevelEvent (p s L δ ν T : ℝ) {n : ℕ} (N : Fin n → Fin (n + 1) → Bool) : Prop :=
  ∃ x ∈ Incomp (n + 1) δ ν, (shiftMat s N).mulVec x = 0 ∧
    T / 2 ≤ threshold p x L ∧ threshold p x L ≤ T

/-- The event bounded by tensorization for one pair `(σ, y)`: the vector
`z = (y_{σ⁻¹(i)})_i` has the small-ball property and
`‖(B^1 + s 1 1ᵀ) z‖₂ ≤ R`. -/
def GoodPair (p s κ R : ℝ) {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (y : Fin (n + 1) → ℤ)
    (N : Fin n → Fin (n + 1) → Bool) : Prop :=
  SmallBall p s κ (zvec σ y) ∧ l2norm ((shiftMat s N).mulVec (zvec σ y)) ≤ R

/-! ## Properties (b) and (d) combined (TeX 2007-2012) -/

/-- TeX 2007-2012: properties (b) and (d) of `Y(p, x, L, s)` give
`P{|∑ b_i Y_i + s ∑ Y_i| ≤ u} ≤ (C(1+C) L T/√m) u` for `u ≥ √m`, when
`T_p(x, L) ≤ T`. -/
theorem smallBall_of_spv {C c p L s T : ℝ} {m : ℕ} {x : Fin m → ℝ} {Y : Fin m → ℤ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : -1 ≤ s) (hs1 : s ≤ 0)
    (hY : IsSpv C c p x L s Y) (hT : threshold p x L ≤ T) :
    SmallBall p s (C * (1 + C) * L * T / Real.sqrt m) (fun i => (Y i : ℝ)) := by
  intro u hu
  have hsm : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := hsm.trans hu
  have hlaw := isLaw_bernVec hp0 hp1 (Fin m)
  have hsum := hY.sum_close
  have hCu : 0 ≤ C * u := mul_nonneg hC hu0
  have h1 : prob (bernVec p (Fin m))
        (fun v => |bsum (fun i => (Y i : ℝ)) v + s * ∑ i, (Y i : ℝ)| ≤ u)
      ≤ prob (bernVec p (Fin m)) (fun v => |bsum (fun i => (Y i : ℝ)) v
          + s * Real.sqrt m / threshold p x L * ∑ i, x i| ≤ (1 + C) * u) := by
    refine prob_mono hlaw.nonneg fun v hv => ?_
    have e : bsum (fun i => (Y i : ℝ)) v + s * Real.sqrt m / threshold p x L * ∑ i, x i
        = (bsum (fun i => (Y i : ℝ)) v + s * ∑ i, (Y i : ℝ))
          + s * (Real.sqrt m / threshold p x L * ∑ i, x i - ∑ i, (Y i : ℝ)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hs : |s| ≤ 1 := abs_le.mpr ⟨hs0, by linarith⟩
    have h2 : |s| * |Real.sqrt m / threshold p x L * ∑ i, x i - ∑ i, (Y i : ℝ)|
        ≤ 1 * (C * Real.sqrt m) := mul_le_mul hs hsum (abs_nonneg _) zero_le_one
    have h3 : C * Real.sqrt m ≤ C * u := mul_le_mul_of_nonneg_left hu hC
    linarith
  have h4 := hY.smallBall ((1 + C) * u) (by linarith)
  refine h1.trans (h4.trans ?_)
  have h5 : C * L * threshold p x L / Real.sqrt m ≤ C * L * T / Real.sqrt m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT (mul_nonneg hC hL)) hsm
  calc C * L * threshold p x L / Real.sqrt m * ((1 + C) * u)
      ≤ C * L * T / Real.sqrt m * ((1 + C) * u) :=
        mul_le_mul_of_nonneg_right h5 (mul_nonneg (by linarith) hu0)
    _ = C * (1 + C) * L * T / Real.sqrt m * u := by ring

/-! ## The norm of `(B^1 + s 1 1ᵀ) Y` (TeX 2054-2062) -/

/-- TeX 2054-2062: if `(B^1 + s 1 1ᵀ) x = 0` and
`‖(B^1 - p 1 1ᵀ) z‖₂ ≤ 12 √(n+1) ‖z‖₂` for all `z`, then
`‖(B^1 + s 1 1ᵀ) Y‖₂ ≤ (12 + C)(n+1)` for `Y = Y(p, x, L, s)`: the difference
`Y - (√(n+1)/T_p) x` is in `[-1, 1]^{n+1}` (property (a)) and its coordinates
sum to at most `C √(n+1)` in absolute value (property (d)). -/
theorem l2norm_mulVec_spv_le {C c p L s : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    {Y : Fin (n + 1) → ℤ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hs0 : -1 ≤ s) (hs1 : s ≤ 0)
    (hC : 0 ≤ C) (hY : IsSpv C c p x L s Y) (N : Fin n → Fin (n + 1) → Bool)
    (hN : ∀ z : Fin (n + 1) → ℝ, l2norm ((shiftMat (-p) N).mulVec z)
      ≤ 12 * Real.sqrt ((n + 1 : ℕ) : ℝ) * l2norm z)
    (hx : (shiftMat s N).mulVec x = 0) :
    l2norm ((shiftMat s N).mulVec fun i => (Y i : ℝ)) ≤ (12 + C) * ((n + 1 : ℕ) : ℝ) := by
  have hclose := hY.close
  have hsum := hY.sum_close
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Real.sqrt ((n + 1 : ℕ) : ℝ) / threshold p x L = a := ⟨_, rfl⟩
  rw [ha] at hsum
  simp only [ha] at hclose
  obtain ⟨d, hd⟩ : ∃ d : Fin (n + 1) → ℝ, d = fun i => (Y i : ℝ) - a * x i := ⟨_, rfl⟩
  have hdi : ∀ i, d i = (Y i : ℝ) - a * x i := fun i => by rw [hd]
  have hsm : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hYd : (fun i => (Y i : ℝ)) = d + a • x := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdi]
    ring
  have hmv : (shiftMat s N).mulVec (fun i => (Y i : ℝ)) = (shiftMat s N).mulVec d := by
    rw [hYd, Matrix.mulVec_add, Matrix.mulVec_smul, hx, smul_zero, add_zero]
  have hd1 : ∀ i, |d i| ≤ 1 := fun i => by
    rw [hdi, abs_sub_comm]
    exact hclose i
  have hdn : l2norm d ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    unfold l2norm
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, d i ^ 2 ≤ ∑ _i : Fin (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one (d i)).mpr (hd1 i)
      _ = ((n + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsd : ∑ i, d i = ∑ i, (Y i : ℝ) - a * ∑ i, x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hdi i
  have hsd' : |∑ i, d i| ≤ C * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [hsd, abs_sub_comm]
    exact hsum
  rw [hmv, Compressible.shiftMat_mulVec_eq s p N d]
  refine (Compressible.l2norm_add_le _ _).trans ?_
  rw [Compressible.l2norm_const]
  have hmm : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h1 : l2norm ((shiftMat (-p) N).mulVec d) ≤ 12 * ((n + 1 : ℕ) : ℝ) := by
    have h := (hN d).trans (mul_le_mul_of_nonneg_left hdn (mul_nonneg (by norm_num) hsm))
    rwa [mul_assoc, hmm] at h
  have hsp : |s + p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |(s + p) * ∑ j, d j| ≤ C * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [abs_mul]
    calc |s + p| * |∑ j, d j| ≤ 1 * (C * Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul hsp hsd' (abs_nonneg _) zero_le_one
      _ = C * Real.sqrt ((n + 1 : ℕ) : ℝ) := one_mul _
  have hnm : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ n))
  have h3 : |(s + p) * ∑ j, d j| * Real.sqrt (n : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) := by
    have h := mul_le_mul h2 hnm (Real.sqrt_nonneg _) (mul_nonneg hC hsm)
    rwa [mul_assoc, hmm] at h
  linarith

/-! ## From the level event to a pair `(σ, y)` (TeX 1992-2040) -/

/-- **The deterministic step at one level.** On the event that
`‖(B^1 - p 1 1ᵀ) z‖₂ ≤ 12 √(n+1) ‖z‖₂` for all `z`, the level event gives a
permutation `σ` of the set of Corollary 5.5 and a point `y ∈ D` with the two
properties of `GoodPair`. `Perms` and `hPerms` are the set of permutations of
Corollary 5.5 and its property at the given parameters. -/
theorem exists_goodPair {C₅₃ c₅₃ p s L δ ν T L₄₃ : ℝ} {n : ℕ} (hC : 0 ≤ C₅₃) (hc : 0 ≤ c₅₃)
    (hspv : Statements.spvExists C₅₃ c₅₃) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hs0 : -1 ≤ s)
    (hs1 : s ≤ 0) (hL : 1 ≤ L) (hT : 0 < T) (hT2 : T ≤ ν / 2)
    (hL43 : 6 * L₄₃ ≤ c₅₃ * L * ν) (Perms : Finset (Equiv.Perm (Fin (n + 1))))
    (hPerms : ∀ x ∈ Incomp (n + 1) δ ν, T / 2 ≤ threshold p x L → threshold p x L ≤ T →
      ∀ Y : Fin (n + 1) → ℤ, IsSpv C₅₃ c₅₃ p x L s Y →
        ∃ σ ∈ Perms, ∀ i : Fin (n + 1), Y (σ i) ∈ boxA (n + 1) δ ν T i)
    (N : Fin n → Fin (n + 1) → Bool)
    (hN : ∀ z : Fin (n + 1) → ℝ, l2norm ((shiftMat (-p) N).mulVec z)
      ≤ 12 * Real.sqrt ((n + 1 : ℕ) : ℝ) * l2norm z)
    (hE : LevelEvent p s L δ ν T N) :
    ∃ σ ∈ Perms, ∃ y ∈ setD p L₄₃ (n + 1) (⌊ν / T⌋₊ - 1) (boxA (n + 1) δ ν T),
      GoodPair p s (C₅₃ * (1 + C₅₃) * L * T / Real.sqrt ((n + 1 : ℕ) : ℝ))
        ((12 + C₅₃) * ((n + 1 : ℕ) : ℝ)) σ y N := by
  obtain ⟨x, hx, hx0, hTl, hTu⟩ := hE
  obtain ⟨Y, hY⟩ := hspv (n + 1) p s L hp0 hp1 hs0 hs1 hL x hx.1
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
      l2norm_mulVec_spv_le hp0 hp1 hs0 hs1 hC hY N hN hx0⟩

end

end Tikhomirov.TheoremA
