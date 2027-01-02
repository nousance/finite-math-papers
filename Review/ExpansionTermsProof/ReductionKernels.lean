module

public import Review.ExpansionTermsProof.ReductionNets
public import Review.ExpansionProof.ExpansionRates

@[expose] public section

/-! # Compressible frames in one kernel and in both kernels -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology FiniteMath.Boundary
open scoped Classical Matrix

variable {N M d m n : ℕ} {ρ δ r : ℝ}

/-- A constant factor is absorbed by a larger base. -/
theorem absorb {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * x ^ n ≤ y ^ n / 2 := by
  have hy : 0 < y := hx.trans_lt hxy
  have h1 : Tendsto (fun n : ℕ => C * (x / y) ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hy).mpr hxy)).const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hy n)] at hn
  linarith

/-- The exponent may be smaller by a bounded amount. -/
theorem pow_shift {x : ℝ} (hx : 0 < x) {J k n : ℕ} (hk : k ≤ n) (hn : n ≤ k + J) :
    x ^ k ≤ (max 1 x⁻¹) ^ J * x ^ n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 1 ≤ max 1 x⁻¹ := le_max_left _ _
  have h2 : x⁻¹ ^ i ≤ (max 1 x⁻¹) ^ J :=
    (pow_le_pow_left₀ (inv_pos.mpr hx).le (le_max_right _ _) i).trans (pow_le_pow_right₀ h1 (by omega))
  calc x ^ k = x⁻¹ ^ i * x ^ (k + i) := by
        rw [pow_add, inv_pow]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem frame_col {Q : Matrix (Fin N) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (k : Fin d) :
    norm₂ (fun i => Q i k) = 1 := by
  have := congrFun (congrFun hQ k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  rw [norm₂, Real.sqrt_eq_one, ← this]
  exact sum_congr rfl fun i _ => sq _

/-- Lemma 4 for one kernel. -/
theorem one_kernel (d : ℕ) (T : ℝ) {r p ε : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀, ∀ J : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, IsLaw ρ δ → (n : ℝ) * δ ^ 2 ≤ T →
      ∀ N M : ℕ, N ≤ n → n ≤ N + J → M ≤ n → n ≤ M + J →
      ∀ C : Set (Matrix (Fin N) (Fin d) ℝ), (∀ Q ∈ C, Qᵀ * Q = 1 ∧ close ρ δ r Q 0 ≤ p) →
        pr ρ δ {x : Draw N M | ∃ Q ∈ C, Qᵀ * real x = 0 ∧ Thin α ν Q} ≤ (p + ε) ^ n := by
  let p' := p + ε / 4
  let a := p + ε / 2
  let b := p + 3 * ε / 4
  have hp' : 0 < p' := by positivity
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a < b := by simp only [a, b]; linarith
  have hbe : b < p + ε := by simp only [b]; linarith
  obtain ⟨t, κ, ht, hκ, htube⟩ := tube (d := d) hp' (by simp only [p', a]; linarith : p' < a) hr
  obtain ⟨K, hK, hop⟩ := bounded_prob T hb
  have hK0 : 0 < K := by linarith
  -- the net error
  let ν₀ := min 1 (t / (4 * K * √(2 * (d + 1))))
  have hν₀ : 0 < ν₀ := by positivity
  refine ⟨ν₀, hν₀, fun ν hν hν' => ?_⟩
  have hν1 : ν ≤ 1 := hν'.trans (min_le_left _ _)
  have hν2 : 2 * (d + 1) * (K * (4 * ν)) ^ 2 ≤ t ^ 2 := by
    have h1 : ν ≤ t / (4 * K * √(2 * (d + 1))) := hν'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (ν * (4 * K * √(2 * (d + 1)))) ^ 2 = 2 * (d + 1) * (K * (4 * ν)) ^ 2 := by
      rw [mul_pow, mul_pow _ (√_), Real.sq_sqrt (by positivity)]
      ring
    rwa [h3] at h2
  -- the size of the net
  obtain ⟨η, hη, hηa⟩ : ∃ η : ℝ, 0 < η ∧ Real.exp (d * η) * a < b := by
    refine ⟨Real.log (b / a) / (d + 1), div_pos (Real.log_pos ((one_lt_div ha).mpr hab))
      (by positivity), ?_⟩
    have h1 : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
    have h2 : (d : ℝ) * (Real.log (b / a) / (d + 1)) < Real.log (b / a) := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    calc Real.exp (d * (Real.log (b / a) / (d + 1))) * a < Real.exp (Real.log (b / a)) * a :=
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr h2) ha
      _ = b := by rw [Real.exp_log (by positivity), div_mul_cancel₀ _ ha.ne']
  obtain ⟨α₀, hα₀, -, hnet⟩ := sparse_net hν hν1 hη one_pos
  refine ⟨α₀, hα₀, fun α hα J => ?_⟩
  let c₁ := (max 1 a⁻¹) ^ J
  let c₂ := (max 1 b⁻¹) ^ J
  filter_upwards [absorb (by positivity) (hηa.trans hbe) c₁, absorb hb.le hbe c₂,
    eventually_ge_atTop (2 * J)] with n hn1 hn2 hn3 ρ δ h hT N M hN hN' hM hM' C hC
  obtain ⟨S, hS1, -, hS3⟩ := hnet N
  -- representatives of the occupied cells
  let near (c : Fin d → Fin N → ℝ) (Q : Matrix (Fin N) (Fin d) ℝ) : Prop :=
    ∀ k, norm₂ ((fun i => Q i k) - c k) ≤ 2 * ν
  let cells := (Fintype.piFinset fun _ : Fin d => S).filter fun c => ∃ Q ∈ C, near c Q
  let rep : (Fin d → Fin N → ℝ) → Matrix (Fin N) (Fin d) ℝ := fun c =>
    if hc : ∃ Q ∈ C, near c Q then hc.choose else 0
  have hrep (c) (hc : c ∈ cells) : rep c ∈ C ∧ near c (rep c) := by
    have h1 := (mem_filter.mp hc).2
    simp only [rep, dite_eq_left h1]
    exact h1.choose_spec
  let E : (Fin d → Fin N → ℝ) → Set (Draw N M) := fun c =>
    {x | ∑ j ∈ (∅ : Finset (Fin M))ᶜ, norm₂ ((rep c)ᵀ *ᵥ (real x)ᵀ j) ^ 2 ≤ t ^ 2 * M}
  have hcover : {x : Draw N M | ∃ Q ∈ C, Qᵀ * real x = 0 ∧ Thin α ν Q} ⊆
      {x | ∃ c ∈ cells, x ∈ E c} ∪ {x | ¬ Bounded K x} := by
    rintro x ⟨Q, hQC, hQx, hthin⟩
    by_cases hx : Bounded K x
    swap
    · exact Or.inr hx
    left
    choose c hc1 hc2 using fun k => hS3 α hα _ (frame_col (hC Q hQC).1 k) (hthin k)
    have hcell : c ∈ cells := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hc1, Q, hQC, hc2⟩
    refine ⟨c, hcell, ?_⟩
    have h1 : (real x)ᵀ * Q = 0 := by
      have := congrArg Matrix.transpose hQx
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    have h2 := residual (K := K * √N) (s := 4 * ν) (by positivity) (real x)ᵀ hx Q (rep c) h1
      fun k => by
        refine (norm₂_triangle _ (c k) _).trans ?_
        have h3 := (hrep c hcell).2 k
        have h4 : norm₂ (c k - fun i => rep c i k) = norm₂ ((fun i => rep c i k) - c k) :=
          Tikhomirov.Compressible.l2norm_sub_comm _ _
        rw [h4]
        linarith [hc2 k]
    change ∑ j ∈ (∅ : Finset (Fin M))ᶜ, _ ≤ _
    rw [compl_empty]
    refine h2.trans ?_
    have h5 : (N : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : N ≤ 2 * M)
    have h6 : (d : ℝ) * (K * √N * (4 * ν)) ^ 2 = d * (K * (4 * ν)) ^ 2 * N := by
      rw [show K * √(N : ℝ) * (4 * ν) = K * (4 * ν) * √N by ring, mul_pow _ (√_),
        Real.sq_sqrt (Nat.cast_nonneg N)]
      ring
    rw [h6]
    have h7 : 0 ≤ (K * (4 * ν)) ^ 2 := sq_nonneg _
    calc (d : ℝ) * (K * (4 * ν)) ^ 2 * N ≤ d * (K * (4 * ν)) ^ 2 * (2 * M) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ 2 * (d + 1) * (K * (4 * ν)) ^ 2 * M := by
          have : 0 ≤ (K * (4 * ν)) ^ 2 * (M : ℝ) := by positivity
          nlinarith
      _ ≤ t ^ 2 * M := mul_le_mul_of_nonneg_right hν2 (Nat.cast_nonneg M)
  have hE (c) (hc : c ∈ cells) : pr ρ δ (E c) ≤ a ^ M := by
    refine htube N M ρ δ h (rep c) ?_ ∅ (by simp; positivity)
    exact (hC _ (hrep c hc).1).2.trans (by simp only [p']; linarith)
  have hcard : (cells.card : ℝ) ≤ Real.exp (d * η) ^ n := by
    have h1 : cells.card ≤ S.card ^ d := by
      refine (card_filter_le _ _).trans_eq ?_
      rw [Fintype.card_piFinset]
      simp
    calc (cells.card : ℝ) ≤ (S.card : ℝ) ^ d := by exact_mod_cast h1
      _ ≤ Real.exp (η * N) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hS1 d
      _ = Real.exp (d * η * N) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (d * η * n) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact_mod_cast hN
      _ = Real.exp (d * η) ^ n := by rw [← Real.exp_natCast_mul]; ring_nf
  have hNT : (N : ℝ) * δ ^ 2 ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (sq_nonneg δ)).trans hT
  calc _ ≤ _ := (pr_mono h hcover).trans (pr_union h _ _)
    _ ≤ cells.card * a ^ M + b ^ N :=
        add_le_add (pr_exists h cells E hE) (hop N M (by omega) ρ δ h hNT)
    _ ≤ c₁ * (Real.exp (d * η) * a) ^ n + c₂ * b ^ n := by
        refine add_le_add ?_ (pow_shift hb hN hN')
        calc (cells.card : ℝ) * a ^ M ≤ Real.exp (d * η) ^ n * (c₁ * a ^ n) :=
              mul_le_mul hcard (pow_shift ha hM hM') (by positivity) (by positivity)
          _ = _ := by rw [mul_pow]; ring
    _ ≤ (p + ε) ^ n := by linarith

/-- Laws near the fair one. -/
theorem near_law (d : ℕ) {p : ℝ} (hp : (1/2) ^ d < p) : ∃ w : ℝ, 0 < w ∧ ∀ ρ δ : ℝ,
    0 ≤ ρ → ρ ≤ w → |δ| ≤ w → IsLaw ρ δ ∧ 1/2 ≤ spread ρ δ ∧ (1/2) ^ (d + 1) < atom ρ δ ^ d ∧
      atom ρ δ ^ d ≤ p := by
  have h1 : Continuous fun q : ℝ × ℝ => spread q.1 q.2 := by
    unfold spread entry
    simp only [Fin.sum_univ_three]
    simp [letter]
    fun_prop
  have h2 : Continuous fun q : ℝ × ℝ => atom q.1 q.2 ^ d := by
    unfold atom
    fun_prop
  have e1 : spread 0 0 = 1 := by simp [spread, entry, letter, Fin.sum_univ_three]; norm_num
  have e2 : atom 0 0 = 1/2 := by simp [atom]
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), 1/2 < spread q.1 q.2 ∧ (1/2) ^ (d + 1) < atom q.1 q.2 ^ d ∧
      atom q.1 q.2 ^ d < p := by
    refine (h1.continuousAt.eventually (lt_mem_nhds ?_)).and
      ((h2.continuousAt.eventually (lt_mem_nhds ?_)).and (h2.continuousAt.eventually (gt_mem_nhds ?_)))
    · change 1/2 < spread 0 0
      rw [e1]
      norm_num
    · change (1/2) ^ (d + 1) < atom 0 0 ^ d
      rw [e2]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self d)
    · change atom 0 0 ^ d < p
      rwa [e2]
  obtain ⟨w, hw, hball⟩ := Metric.eventually_nhds_iff.mp h3
  refine ⟨min (w / 2) (1/2), by positivity, fun ρ δ h0 hρ hδ => ?_⟩
  have h4 := hball (y := (ρ, δ)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg h0]
    exact max_lt (by linarith [min_le_left (w / 2) (1/2)]) (by linarith [min_le_left (w / 2) (1/2)]))
  exact ⟨⟨h0, by linarith [min_le_right (w / 2) (1/2)], hδ.trans (min_le_right _ _)⟩, h4.1.le,
    h4.2.1, h4.2.2.le⟩

/-- The centers of an occupied cell are nearly orthonormal. -/
theorem center_low {Q : Matrix (Fin N) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) {c : Matrix (Fin N) (Fin d) ℝ}
    {s : ℝ} (hc : ∀ k, norm₂ ((fun i => Q i k) - fun i => c i k) ≤ s) (hs : s * √d ≤ 1/2)
    {w : Fin d → ℝ} (hw : norm₂ w = 1) : 1/2 ≤ norm₂ (c *ᵥ w) := by
  have h1 : norm₂ ((Q - c) *ᵥ w) ≤ s * √d := by
    have h2 : norm₂ ((Q - c) *ᵥ w) ^ 2 ≤ d * s ^ 2 := by
      rw [norm₂_sq]
      calc ∑ i, ((Q - c) *ᵥ w) i ^ 2 ≤ ∑ i, ∑ k, (Q - c) i k ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            refine (sum_mul_sq_le_sq_mul_sq univ ((Q - c) i) w).trans_eq ?_
            rw [← norm₂_sq w, hw, one_pow, mul_one]
        _ = ∑ k, norm₂ ((fun i => Q i k) - fun i => c i k) ^ 2 := by
            rw [sum_comm]
            exact sum_congr rfl fun k _ => (norm₂_sq _).symm
        _ ≤ ∑ k : Fin d, s ^ 2 := sum_le_sum fun k _ => pow_le_pow_left₀ (norm₂_nonneg _) (hc k) 2
        _ = d * s ^ 2 := by simp
    by_cases hd : d = 0
    · subst hd
      have : w = 0 := Subsingleton.elim _ _
      rw [this] at hw
      simp [norm₂] at hw
    have hs0 : 0 ≤ s := (norm₂_nonneg _).trans (hc ⟨0, Nat.pos_of_ne_zero hd⟩)
    refine (sq_le_sq₀ (norm₂_nonneg _) (by positivity)).mp (h2.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  have h3 : norm₂ (Q *ᵥ w) ≤ norm₂ ((Q - c) *ᵥ w) + norm₂ (c *ᵥ w) := by
    have h4 := norm₂_triangle (Q *ᵥ w) (c *ᵥ w) 0
    rwa [sub_zero, sub_zero, ← Matrix.sub_mulVec] at h4
  rw [frame_norm hQ, hw] at h3
  linarith

/-- Lemma 4 for both kernels of a square matrix. -/
theorem two_kernels (d : ℕ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ν₀ : ℝ, 0 < w ∧ 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀,
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ ^ 2 ≤ T →
        pr ρ δ {x : Draw n n | (∃ Q : Matrix (Fin n) (Fin d) ℝ,
            Qᵀ * Q = 1 ∧ Qᵀ * real x = 0 ∧ Thin α ν Q) ∧
          ∃ P : Matrix (Fin n) (Fin d) ℝ, Pᵀ * P = 1 ∧ real x * P = 0 ∧ Thin α ν P} ≤
          (((1/2) ^ d) ^ 2 + ε) ^ n := by
  let q : ℝ := (1/2) ^ d
  have hq : 0 < q := by positivity
  let B := q ^ 2 + ε
  have hB : 0 < B := by positivity
  obtain ⟨g, hg1, hg2⟩ := exists_between (Real.lt_sqrt_of_sq_lt (by simp only [B]; linarith : q ^ 2 < B))
  obtain ⟨a, ha1, ha2⟩ := exists_between hg1
  obtain ⟨p, hp1, hp2⟩ := exists_between ha1
  have hp : 0 < p := hq.trans hp1
  have ha : 0 < a := hp.trans hp2
  have hg : 0 < g := ha.trans ha2
  have hgB : g ^ 2 < B := by
    have := pow_lt_pow_left₀ hg2 hg.le two_ne_zero
    rwa [Real.sq_sqrt hB.le] at this
  obtain ⟨w, hw, hlaw⟩ := near_law d hp1
  obtain ⟨D, hD⟩ := scalar (by positivity : (0 : ℝ) < (1/2) ^ (d + 1))
  have hD0 : 0 < D := zero_lt_one.trans_le hD.1
  let r := 1 / (8 * D)
  have hr : 0 < r := by positivity
  have hDr : 4 * D * r < 1 := by
    simp only [r]
    rw [show 4 * D * (1 / (8 * D)) = 1/2 by field_simp; norm_num]
    norm_num
  obtain ⟨t, κ, ht, hκ, htube⟩ := tube (d := d) hp hp2 hr
  obtain ⟨K, hK, hop⟩ := bounded_prob T (pow_pos hg 2)
  have hK0 : 0 < K := by linarith
  let ν₀ := min (min 1 (1 / (4 * (√d + 1)))) (t / (2 * K * √(d + 1)))
  have hν₀ : 0 < ν₀ := by positivity
  refine ⟨w, ν₀, hw, hν₀, fun ν hν hν' => ?_⟩
  have hν1 : ν ≤ 1 := hν'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν3 : 2 * ν * √d ≤ 1/2 := by
    have h1 : ν ≤ 1 / (4 * (√d + 1)) := hν'.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hν2 : (d + 1) * (K * (2 * ν)) ^ 2 ≤ t ^ 2 := by
    have h1 : ν ≤ t / (2 * K * √(d + 1)) := hν'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (ν * (2 * K * √(d + 1))) ^ 2 = (d + 1) * (K * (2 * ν)) ^ 2 := by
      rw [mul_pow, mul_pow _ (√_), Real.sq_sqrt (by positivity)]
      ring
    rwa [h3] at h2
  obtain ⟨η, hη, hηa⟩ : ∃ η : ℝ, 0 < η ∧ Real.exp (d * η) * a < g := by
    have h1 : 0 < Real.log (g / a) := Real.log_pos ((one_lt_div ha).mpr ha2)
    refine ⟨Real.log (g / a) / (d + 1), by positivity, ?_⟩
    have h2 : (d : ℝ) * (Real.log (g / a) / (d + 1)) < Real.log (g / a) := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    calc Real.exp (d * (Real.log (g / a) / (d + 1))) * a < Real.exp (Real.log (g / a)) * a :=
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr h2) ha
      _ = g := by rw [Real.exp_log (by positivity), div_mul_cancel₀ _ ha.ne']
  obtain ⟨α₀, hα₀, hα₀', hnet⟩ := sparse_net hν hν1 hη (by positivity : 0 < κ / (d + 1))
  refine ⟨α₀, hα₀, fun α hα => ?_⟩
  filter_upwards [absorb (by positivity) hgB 1, Expansion.eventually_bias_le T hw] with n hn1 hn2
    ρ δ hρ hρw hT
  obtain ⟨h, hs, hat, hatp⟩ := hlaw ρ δ hρ hρw (hn2 δ hT)
  obtain ⟨S, hS1, hS2, hS3⟩ := hnet n
  let F : (Fin d → Fin n → ℝ) → Matrix (Fin n) (Fin d) ℝ := fun c => Matrix.of fun i k => c k i
  let cells := (Fintype.piFinset fun _ : Fin d => S).filter fun c =>
    ∀ w, norm₂ w = 1 → 1/2 ≤ norm₂ (F c *ᵥ w)
  let supp : (Fin d → Fin n → ℝ) → Finset (Fin n) := fun c =>
    univ.biUnion fun k => univ.filter fun i => c k i ≠ 0
  have hsupp (c) (hc : c ∈ cells) : ((supp c).card : ℝ) ≤ κ * n := by
    have h1 := Fintype.mem_piFinset.mp (mem_filter.mp hc).1
    calc ((supp c).card : ℝ) ≤ ∑ k, ((univ.filter fun i => c k i ≠ 0).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ k : Fin d, α₀ * n := sum_le_sum fun k _ => hS2 _ (h1 k)
      _ = d * α₀ * n := by simp [mul_assoc]
      _ ≤ κ * n := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
          rw [le_div_iff₀ (by positivity)] at hα₀'
          nlinarith
  let E₁ : (Fin d → Fin n → ℝ) → Finset (Fin n) → Set (Draw n n) := fun c J =>
    {x | ∑ j ∈ Jᶜ, norm₂ ((F c)ᵀ *ᵥ (real x)ᵀ j) ^ 2 ≤ t ^ 2 * n}
  let E₂ : (Fin d → Fin n → ℝ) → Set (Draw n n) := fun c => {x | xᵀ ∈ E₁ c ∅}
  have hclose (c) (hc : c ∈ cells) : close ρ δ r (F c) 0 ≤ p :=
    (close_le hD h hs hat (mem_filter.mp hc).2 hr hDr 0).trans hatp
  have hboth (c c') (hc : c ∈ cells) (hc' : c' ∈ cells) :
      pr ρ δ (E₁ c (supp c') ∩ E₂ c') ≤ (a ^ 2) ^ n := by
    rw [pr_inter ρ δ (supp c')]
    · have h1 := htube n n ρ δ h (F c) (hclose c hc) (supp c') (hsupp c' hc')
      have h2 := htube n n ρ δ h (F c') (hclose c' hc') ∅ (by simp; positivity)
      rw [show pr ρ δ (E₂ c') = pr ρ δ (E₁ c' ∅) from pr_transpose ρ δ _]
      calc _ ≤ a ^ n * a ^ n := mul_le_mul h1 h2 (pr_nonneg h _) (by positivity)
        _ = (a ^ 2) ^ n := by rw [← mul_pow, sq]
    · intro x y hxy
      refine iff_of_eq (congrArg (· ≤ t ^ 2 * (n : ℝ)) ?_)
      refine sum_congr rfl fun j hj => ?_
      have : (real x)ᵀ j = (real y)ᵀ j := funext fun i =>
        congrArg letter (hxy i j (mem_compl.mp hj))
      rw [this]
    · intro x y hxy
      refine iff_of_eq (congrArg (· ≤ t ^ 2 * (n : ℝ)) ?_)
      refine sum_congr rfl fun i _ => ?_
      congr 2
      funext k
      change ∑ j, c' k j * letter (x i j) = ∑ j, c' k j * letter (y i j)
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : c' k j = 0
      · rw [hj, zero_mul, zero_mul]
      · have hj' : j ∈ supp c' := mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
        rw [hxy i j hj']
  have hcover : {x : Draw n n | (∃ Q : Matrix (Fin n) (Fin d) ℝ,
        Qᵀ * Q = 1 ∧ Qᵀ * real x = 0 ∧ Thin α ν Q) ∧
      ∃ P : Matrix (Fin n) (Fin d) ℝ, Pᵀ * P = 1 ∧ real x * P = 0 ∧ Thin α ν P} ⊆
      {x | ∃ q ∈ cells ×ˢ cells, x ∈ E₁ q.1 (supp q.2) ∩ E₂ q.2} ∪ {x | ¬ Bounded K x} := by
    rintro x ⟨⟨Q, hQ1, hQ2, hQ3⟩, P, hP1, hP2, hP3⟩
    by_cases hx : Bounded K x
    swap
    · exact Or.inr hx
    left
    choose c hc1 hc2 using fun k => hS3 α hα _ (frame_col hQ1 k) (hQ3 k)
    choose c' hc1' hc2' using fun k => hS3 α hα _ (frame_col hP1 k) (hP3 k)
    have hcell : c ∈ cells := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hc1,
      fun w hw => center_low hQ1 (c := F c) hc2 hν3 hw⟩
    have hcell' : c' ∈ cells := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hc1',
      fun w hw => center_low hP1 (c := F c') hc2' hν3 hw⟩
    have hfin : (d : ℝ) * (K * √n * (2 * ν)) ^ 2 ≤ t ^ 2 * n := by
      rw [show K * √(n : ℝ) * (2 * ν) = K * (2 * ν) * √n by ring, mul_pow _ (√_),
        Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hν2) (Nat.cast_nonneg n)
      have : 0 ≤ (K * (2 * ν)) ^ 2 := sq_nonneg _
      nlinarith
    refine ⟨(c, c'), mem_product.mpr ⟨hcell, hcell'⟩, ?_, ?_⟩
    · have h1 : (real x)ᵀ * Q = 0 := by
        have := congrArg Matrix.transpose hQ2
        rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
      have h2 := residual (K := K * √n) (s := 2 * ν) (by positivity) (real x)ᵀ hx Q (F c) h1 hc2
      refine le_trans ?_ (h2.trans hfin)
      exact sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
    · have h2 := residual (K := K * √n) (s := 2 * ν) (by positivity) (real x)
        (hx.mulVec hK0.le) P (F c') hP2 hc2'
      refine le_trans ?_ (h2.trans hfin)
      exact sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
  have hcard : (cells.card : ℝ) ≤ Real.exp (d * η) ^ n := by
    have h1 : cells.card ≤ S.card ^ d := by
      refine (card_filter_le _ _).trans_eq ?_
      rw [Fintype.card_piFinset]
      simp
    calc (cells.card : ℝ) ≤ (S.card : ℝ) ^ d := by exact_mod_cast h1
      _ ≤ Real.exp (η * n) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hS1 d
      _ = Real.exp (d * η) ^ n := by rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; ring_nf
  calc _ ≤ _ := (pr_mono h hcover).trans (pr_union h _ _)
    _ ≤ ((cells ×ˢ cells).card : ℝ) * (a ^ 2) ^ n + (g ^ 2) ^ n := by
        refine add_le_add (pr_exists h _ _ fun q hq => ?_) (hop n n (by omega) ρ δ h hT)
        obtain ⟨h1, h2⟩ := mem_product.mp hq
        exact hboth q.1 q.2 h1 h2
    _ ≤ (g ^ 2) ^ n + (g ^ 2) ^ n := by
        refine add_le_add ?_ le_rfl
        rw [card_product]
        push_cast
        calc (cells.card : ℝ) * cells.card * (a ^ 2) ^ n ≤
              Real.exp (d * η) ^ n * Real.exp (d * η) ^ n * (a ^ 2) ^ n :=
              mul_le_mul_of_nonneg_right (mul_le_mul hcard hcard (Nat.cast_nonneg _)
                (by positivity)) (by positivity)
          _ = ((Real.exp (d * η) * a) ^ 2) ^ n := by rw [← mul_pow, ← mul_pow]; ring_nf
          _ ≤ (g ^ 2) ^ n := pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (by positivity) hηa.le 2) n
    _ ≤ B ^ n := by linarith

end FiniteMath.Verification.ExpansionTermsReduction
end
