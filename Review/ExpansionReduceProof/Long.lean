module

public import Review.ExpansionReduceProof.Short

@[expose] public section

/-! # Square exclusion: no short relation -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSquare

open Finset Filter Module Topology Matrix ExpansionTermsReduction ExpansionReduceSteps
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

/-- A listed left witness of the rows chosen by `e` gives a nonzero relation on at most `8 (d - 1)` rows. -/
theorem listed_short (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) {A : Matrix (Fin m) (Fin n) ℝ}
    {e : Fin k ↪ Fin m} (hW : HasListed θ (d - 1) (A.submatrix e id)) : Short d A := by
  obtain ⟨H', hH', hW'⟩ := hW
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Function.ExtendByZero.linearMap ℝ ℝ e
  have hL (v : Fin k → ℝ) (a : Fin k) : L v (e a) = v a := e.injective.extend_apply v 0 a
  have hL' (v : Fin k → ℝ) (t : Fin m) (ht : t ∉ Set.range e) : L v t = 0 :=
    Function.extend_apply' _ _ _ (by simpa using ht)
  have hpos : 0 < finrank ℝ H' := by
    rw [hH'.1]
    omega
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv0' : v ≠ 0 := fun hn => hv0 (Subtype.ext hn)
  refine ⟨(active H').map e, by rw [card_map]; exact active_le hθ hH', L v, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hv0'
    intro hn
    refine ha ?_
    rw [← hL v a, hn]
    rfl
  · funext j
    exact (satisfies_map e H' fun r => A r j).mpr (hW' j) (L v) ⟨v, hv, rfl⟩
  · intro t ht
    by_cases hr : t ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hr
      rw [hL]
      by_contra hn
      exact ht (mem_map_of_mem e (mem_filter.mpr ⟨mem_univ _, v, hv, hn⟩))
    · exact hL' v t hr

/-- Row `i` is fresh and redundant. The other rows form `W`. A unit normal to `W` is chosen from `W`
alone, and row `i` is orthogonal to it. -/
theorem right_cell {ρ δ α ν η : ℝ} (h : IsLaw ρ δ) (hη : 0 < η) (i : Fin n)
    (AW : Set (Draw (n - 1) n)) :
    pr ρ δ {x : Draw n n | (fun r => x (skip i r)) ∈ AW ∧
        (∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ ∀ r, ∑ k, real x (skip i r) k * v k = 0) ∧
        ∀ v : Fin n → ℝ, (∀ r, ∑ k, real x (skip i r) k * v k = 0) → ∑ k, real x i k * v k = 0} ≤
      pr ρ δ {w : Draw (n - 1) n | Bad ρ δ α ν η (real w)} + (1/2 + η) ^ n * pr ρ δ AW := by
  let B : Fin n → Fin n → Prop := fun r _ => r = i
  have hold (x y : Draw n n) (t : Fin n) (ht : t ≠ i) (k : Fin n) : graft B x y t k = x t k :=
    graft_old (show ¬ B t k from ht) x y
  have hnew (x y : Draw n n) (k : Fin n) : graft B x y i k = y i k :=
    graft_new (show B i k from rfl) x y
  have hW (x y : Draw n n) : (fun r => graft B x y (skip i r)) = fun r => x (skip i r) :=
    funext fun r => funext fun k => hold x y _ (skip_ne i r) k
  let bad : Set (Draw n n) := {x | (fun r => x (skip i r)) ∈
    {w : Draw (n - 1) n | Bad ρ δ α ν η (real w)}}
  let A : Set (Draw n n) := {x | x ∉ bad ∧ (fun r => x (skip i r)) ∈ AW ∧
    ∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ ∀ r, ∑ k, real x (skip i r) k * v k = 0}
  let G : Set (Draw n n) := {x | x ∈ A ∧
    ∀ v : Fin n → ℝ, (∀ r, ∑ k, real x (skip i r) k * v k = 0) → ∑ k, real x i k * v k = 0}
  have hbad : pr ρ δ bad = pr ρ δ {w : Draw (n - 1) n | Bad ρ δ α ν η (real w)} :=
    pr_rows ρ δ (skip i).toEmbedding _
  have hAW : pr ρ δ {x : Draw n n | (fun r => x (skip i r)) ∈ AW} = pr ρ δ AW :=
    pr_rows ρ δ (skip i).toEmbedding AW
  have hcover : {x : Draw n n | (fun r => x (skip i r)) ∈ AW ∧
        (∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ ∀ r, ∑ k, real x (skip i r) k * v k = 0) ∧
        ∀ v : Fin n → ℝ, (∀ r, ∑ k, real x (skip i r) k * v k = 0) → ∑ k, real x i k * v k = 0} ⊆
      bad ∪ G := by
    rintro x ⟨h1, h2, h3⟩
    by_cases hx : x ∈ bad
    · exact Or.inl hx
    · exact Or.inr ⟨⟨hx, h1, h2⟩, h3⟩
  refine (pr_mono h hcover).trans ((pr_union h _ _).trans (add_le_add hbad.le ?_))
  have hq0 : (0 : ℝ) ≤ (1/2 + η) ^ n := by positivity
  refine (pr_fresh h B (A := A) (b := (1/2 + η) ^ n) (fun x (hx : x ∈ G) => hx.1)
    (fun x y hxy => ?_) fun x hx => ?_).trans ?_
  · obtain ⟨h1, h2, v, h3, h4, h5⟩ := hxy
    refine ⟨fun hn => h1 ?_, ?_, v, h3, h4, fun r => ?_⟩
    · change (fun r => graft B x y (skip i r)) ∈ {w : Draw (n - 1) n | Bad ρ δ α ν η (real w)}
      rw [hW]
      exact hn
    · change (fun r => graft B x y (skip i r)) ∈ AW at h2
      rwa [hW] at h2
    · refine Eq.trans ?_ (h5 r)
      exact sum_congr rfl fun k _ =>
        congrArg (fun a => letter a * v k) (hold x y _ (skip_ne i r) k).symm
  · obtain ⟨h1, -, v, h3, h4, h5⟩ := hx
    have hq : rowAtom ρ δ v 0 ≤ (1/2 + η) ^ n := by
      by_contra hn
      exact h1 ⟨v, h3, h4, funext fun r => h5 r, 0, not_le.mp hn⟩
    have hsub : {y : Draw n n | graft B x y ∈ G} ⊆
        {y | ∀ r ∈ ({i} : Finset (Fin n)), ∑ k, v k * letter (y r k) = 0} := by
      intro y hy r hr
      rw [mem_singleton.mp hr]
      have h6 := hy.2 v fun r => by
        refine Eq.trans ?_ (h5 r)
        exact sum_congr rfl fun k _ =>
          congrArg (fun a => letter a * v k) (hold x y _ (skip_ne i r) k)
      refine Eq.trans ?_ h6
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm]
      exact congrArg (fun a => letter a * v k) (hnew x y k).symm
    refine (pr_mono h hsub).trans ?_
    rw [pr_all_rows ρ δ ({i} : Finset (Fin n)) fun _ (w : Fin n → Fin 3) =>
      ∑ k, v k * letter (w k) = 0, prod_singleton, ← rowAtom_eq]
    exact hq
  · refine mul_le_mul_of_nonneg_left ?_ hq0
    refine (pr_mono h fun x (hx : x ∈ A) => ?_).trans hAW.le
    exact hx.2.1

/-- The rank event with an incompressible unit vector in the right kernel, without a short relation
between rows. -/
theorem right_normal_rate (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) {α ν : ℝ} (hα : 0 < α)
    (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1) :
    Rate (θ * (1/2) ^ (d - 1) * (1/2)) fun n => pr (ρ n) (δ n) {x : Draw n n |
      (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧
        ∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ real x *ᵥ v = 0} := by
  intro c hc
  have hpos : (0 : ℝ) < (1/2) ^ (d - 1) := by positivity
  obtain ⟨b, q, hb, hq, hbq⟩ := exists_mul_lt (mul_nonneg (by linarith) hpos.le) (by norm_num) hc
  have hb0 : 0 < b := lt_of_le_of_lt (mul_nonneg (by linarith) hpos.le) hb
  have hq0 : 0 < q := by linarith
  have hη : 0 < q - 1/2 := by linarith
  filter_upwards [rect_rate h (j := 1) le_rfl (d - 1) hθ b hb,
    kernel h hα hα' hν hν' hη 1 (mul_pos hb0 hq0),
    poly_absorb (mul_nonneg hb0.le hq0.le) hbq 2 1] with n h1 h2 h3
  have hl := h.law n
  let AW : Set (Draw (n - 1) n) := {w | (real w).rank + (d - 1) ≤ n - 1 ∧
    ¬ HasListed θ (d - 1) (real w)}
  let G : Fin n → Set (Draw n n) := fun i => {x : Draw n n | (fun r => x (skip i r)) ∈ AW ∧
    (∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ ∀ r, ∑ k, real x (skip i r) k * v k = 0) ∧
    ∀ v : Fin n → ℝ, (∀ r, ∑ k, real x (skip i r) k * v k = 0) → ∑ k, real x i k * v k = 0}
  have hcover : {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧
      ∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ real x *ᵥ v = 0} ⊆
      {x | ∃ i ∈ (univ : Finset (Fin n)), x ∈ G i} := by
    rintro x ⟨hx1, hx2, v, hv1, hv2, hv3⟩
    -- a redundant row
    have h4 := finrank_leftKer (real x)
    rw [Fintype.card_fin] at h4
    obtain ⟨⟨c, hc⟩, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < finrank ℝ (leftKer (real x)) by omega)
    have hc0' : c ≠ 0 := fun hn => hc0 (Subtype.ext hn)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0'
    have hrel := mem_leftKer.mp hc
    refine ⟨i, mem_univ _, ⟨?_, fun hW => hx2 ?_⟩, ⟨v, hv1, hv2, fun r => congrFun hv3 (skip i r)⟩,
      fun v' hv' => ?_⟩
    · have h5 := Matrix.rank_submatrix_le (real x) (skip i) (id : Fin n → Fin n)
      change ((real x).submatrix (skip i) id).rank + (d - 1) ≤ n - 1
      omega
    · exact listed_short hd hθ (e := (skip i).toEmbedding) hW
    · have h0 : ∑ t, c t * ∑ k, real x t k * v' k = 0 := by
        calc ∑ t, c t * ∑ k, real x t k * v' k = ∑ k, v' k * ∑ t, c t * real x t k := by
              simp only [mul_sum]
              rw [sum_comm]
              exact sum_congr rfl fun k _ => sum_congr rfl fun t _ => by ring
          _ = 0 := by simp only [hrel, mul_zero, sum_const_zero]
      rw [sum_eq_single i (fun t _ ht => ?_) (fun hn => absurd (mem_univ i) hn)] at h0
      · exact (mul_eq_zero.mp h0).resolve_left hi
      · obtain ⟨r, rfl⟩ := skip_surj ht
        rw [hv' r, mul_zero]
  refine (pr_mono hl hcover).trans ((pr_exists hl _ G (b := 2 * (b * q) ^ n) fun i _ => ?_).trans ?_)
  · refine (right_cell hl hη i AW).trans ?_
    have h4 := h2 n (n - 1) le_rfl (by omega) (by omega) (by omega)
    rw [add_sub_cancel] at *
    have h5 : q ^ n * pr (ρ n) (δ n) AW ≤ (b * q) ^ n := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  · refine le_trans ?_ h3
    rw [card_univ, Fintype.card_fin, pow_one]
    have h4 : (0 : ℝ) ≤ (b * q) ^ n := by positivity
    nlinarith

/-- The same for the left kernel, without a short relation between columns. -/
theorem right_normal_transpose (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) {α ν : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1) :
    Rate (θ * (1/2) ^ (d - 1) * (1/2)) fun n => pr (ρ n) (δ n) {x : Draw n n |
      (real x).rank + d ≤ n ∧ ¬ Short d (real x)ᵀ ∧
        ∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧ u ᵥ* real x = 0} := by
  refine (right_normal_rate h hd hθ hα hα' hν hν').mono (Eventually.of_forall fun n => le_of_eq ?_)
  rw [← pr_transpose (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧
    ∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ real x *ᵥ v = 0}]
  congr 1
  ext x
  change _ ↔ (real xᵀ).rank + d ≤ n ∧ ¬ Short d (real xᵀ) ∧
    ∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ real xᵀ *ᵥ v = 0
  rw [real_transpose, Matrix.rank_transpose]
  simp only [Matrix.mulVec_transpose]
  rfl

/-- The rank event without incompressible unit vectors in the kernels: both kernels have frames with
compressible columns, and Lemma 4 for two kernels applies. -/
theorem no_normal_ev (h : Regime ρ δ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀, ∀ᶠ n : ℕ in atTop,
      pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
        (∀ u, norm₂ u = 1 → u ᵥ* real x = 0 → Compressible α ν u) ∧
        ∀ v, norm₂ v = 1 → real x *ᵥ v = 0 → Compressible α ν v} ≤ (((1/2) ^ d) ^ 2 + ε) ^ n := by
  obtain ⟨T, hT⟩ := bounds h
  obtain ⟨w, ν₀, hw, hν₀, hk⟩ := two_kernels d T hε
  refine ⟨ν₀, hν₀, fun ν hν hν' => ?_⟩
  obtain ⟨α₀, hα₀, hk⟩ := hk ν hν hν'
  refine ⟨α₀, hα₀, fun α hα => ?_⟩
  filter_upwards [hk α hα, hT w hw] with n h1 h2
  refine (pr_mono (h.law n) ?_).trans (h1 _ _ h2.1 h2.2.1 h2.2.2)
  rintro x ⟨hx1, hx2, hx3⟩
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := kernel_frame hx1
  have hx1' : (real x)ᵀ.rank + d ≤ n := by rwa [Matrix.rank_transpose]
  obtain ⟨P, hP1, hP2, hP3⟩ := kernel_frame hx1'
  refine ⟨⟨Q, hQ1, hQ2, fun k => hx2 _ (hQ3 k).1 (hQ3 k).2⟩, P, hP1, ?_, fun k => hx3 _ (hP3 k).1 ?_⟩
  · have h3 := congrArg Matrix.transpose hP2
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.transpose_zero] at h3
  · have h3 := (hP3 k).2
    rwa [Matrix.vecMul_transpose] at h3

/-- The rank event without a short relation on either side. -/
theorem long_rate (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    Rate (max (θ * (1/2) ^ (d - 1) * (1/2)) (((1/2) ^ d) ^ 2)) fun n => pr (ρ n) (δ n)
      {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧ ¬ Short d (real x)ᵀ} := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  obtain ⟨hb3, hb4⟩ := max_lt_iff.mp hb1
  have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb4
  -- first `ε`, then `ν` and `α` by the bound for two kernels
  obtain ⟨ν₀, hν₀, hno⟩ := no_normal_ev h d (sub_pos.mpr hb4)
  obtain ⟨α₀, hα₀, hno⟩ := hno (min ν₀ 1) (by positivity) (min_le_left _ _)
  have hα : 0 < min α₀ (1/2) := by positivity
  filter_upwards [hno _ (min_le_left α₀ (1/2)),
    right_normal_rate h hd hθ hα (min_le_right _ _) (lt_min hν₀ one_pos) (min_le_right _ _) b hb3,
    right_normal_transpose h hd hθ hα (min_le_right _ _) (lt_min hν₀ one_pos) (min_le_right _ _) b hb3,
    poly_absorb hb0.le hb2 3 0] with n h1 h2 h3 h4
  have hl := h.law n
  rw [add_sub_cancel] at h1
  have hcover : {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧ ¬ Short d (real x)ᵀ} ⊆
      ({x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧
        ∃ v, norm₂ v = 1 ∧ ¬ Compressible (min α₀ (1/2)) (min ν₀ 1) v ∧ real x *ᵥ v = 0} ∪
      {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x)ᵀ ∧
        ∃ u, norm₂ u = 1 ∧ ¬ Compressible (min α₀ (1/2)) (min ν₀ 1) u ∧ u ᵥ* real x = 0}) ∪
      {x : Draw n n | (real x).rank + d ≤ n ∧
        (∀ u, norm₂ u = 1 → u ᵥ* real x = 0 → Compressible (min α₀ (1/2)) (min ν₀ 1) u) ∧
        ∀ v, norm₂ v = 1 → real x *ᵥ v = 0 → Compressible (min α₀ (1/2)) (min ν₀ 1) v} := by
    rintro x ⟨hx1, hx2, hx3⟩
    by_cases hv : ∃ v, norm₂ v = 1 ∧ ¬ Compressible (min α₀ (1/2)) (min ν₀ 1) v ∧ real x *ᵥ v = 0
    · exact Or.inl (Or.inl ⟨hx1, hx2, hv⟩)
    by_cases hu : ∃ u, norm₂ u = 1 ∧ ¬ Compressible (min α₀ (1/2)) (min ν₀ 1) u ∧ u ᵥ* real x = 0
    · exact Or.inl (Or.inr ⟨hx1, hx3, hu⟩)
    refine Or.inr ⟨hx1, fun u hu1 hu2 => ?_, fun v hv1 hv2 => ?_⟩
    · by_contra hn
      exact hu ⟨u, hu1, hn, hu2⟩
    · by_contra hn
      exact hv ⟨v, hv1, hn, hv2⟩
  have h5 := (pr_mono hl hcover).trans ((pr_union hl _ _).trans (add_le_add
    ((pr_union hl _ _).trans (add_le_add h2 h3)) h1))
  refine h5.trans (le_trans (le_of_eq ?_) h4)
  ring

/-- Square exclusion: the rank event without a listed witness on either side. -/
theorem square_rate (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    Rate (θ * (1/2) ^ d) fun n => pr (ρ n) (δ n) {x : Draw n n | Residual θ d (real x)} := by
  have hpos : (0 : ℝ) < (1/2) ^ d := by positivity
  have hB : 0 ≤ θ * (1/2) ^ d := mul_nonneg (by linarith) hpos.le
  have hmax : max (θ * (1/2) ^ (d - 1) * (1/2)) (((1/2) ^ d) ^ 2) ≤ θ * (1/2) ^ d := by
    refine max_le (le_of_eq ?_) ?_
    · rw [mul_assoc, ← pow_succ, show d - 1 + 1 = d by omega]
    · have h1 : (1/2 : ℝ) ^ d ≤ 1/2 := by
        calc (1/2 : ℝ) ^ d ≤ (1/2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1/2 := pow_one _
      nlinarith
  refine (Rate.add hB (Rate.add hB (short_rate h hd hθ) (short_rate_transpose h hd hθ))
    ((long_rate h hd hθ).le hmax)).mono (Eventually.of_forall fun n => ?_)
  have hl := h.law n
  refine (pr_mono hl ?_).trans ((pr_union hl _ _).trans (add_le_add (pr_union hl _ _) le_rfl))
  rintro x ⟨hx1, hx2, hx3⟩
  by_cases h1 : Short d (real x)
  · exact Or.inl (Or.inl ⟨hx1, hx2, h1⟩)
  by_cases h2 : Short d (real x)ᵀ
  · exact Or.inl (Or.inr ⟨hx1, hx3, h2⟩)
  · exact Or.inr ⟨hx1, h1, h2⟩

end FiniteMath.Verification.ExpansionReduceSquare
end
