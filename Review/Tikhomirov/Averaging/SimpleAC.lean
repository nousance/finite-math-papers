module

public import Review.Tikhomirov.Averaging.Basic
public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Inputs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Lemma 4.4 (TeX 683-728)

`auxSimpleAC_of_lkrBernoulli : Statements.lkrBernoulli → Statements.auxSimpleAC`.

The proof is the paper's. For a point `x` with `|x_i| > N` for the indices
`i ≤ δ₀ n`, and an integer interval `I` of at most `N` points:

* `∑_{t ∈ I} f_{𝒜,p,ℓ}(t) ≤ sup_u P{u - ∑ b_j x_j ∈ I}` (TeX 705-717,
  `sum_bernAvg_le_of_prob_le`);
* `u - I` lies in a real interval of radius `N/2`, so the probability is at
  most `L(∑ b_j x_j, N/2)` (`prob_isum_mem_Icc_le_bernLevy`);
* the Lévy–Kolmogorov–Rogozin inequality with `R = N/2`: the first `⌊δ₀ n⌋`
  coefficients have `min(|x_j|, R) = R`, and `⌊δ₀ n⌋ ≥ δ₀ n / 2`
  (`bernLevy_le_of_large_coords`).

With `C` the constant of `lkrBernoulli`, the constant of Lemma 4.4 is `2 C`.
The second assertion (intervals of at least `N` points) is
`sum_Icc_le_of_short`: an interval of `M ≥ N` points is covered by
`⌊M/N⌋ + 1 ≤ 2M/N` intervals of `N` points.

`simpleAC_core` is the statement without the admissible set (only the
property `|x_i| > N` for `i ≤ δ₀ n` is used), with the constant of
`lkrBernoulli` explicit; it is the form used in the proof of Proposition 4.5.
-/

namespace Tikhomirov.Averaging

open Finset

noncomputable section

/-- The Lévy–Kolmogorov–Rogozin inequality for weighted Bernoulli sums with the
constant `C`: `Statements.lkrBernoulli` is `∃ C > 0, LkrWith C`. -/
def LkrWith (C : ℝ) : Prop :=
  ∀ (p : ℝ) (m : ℕ) (a : Fin m → ℝ) (R : ℝ), 0 < p → p < 1 → 0 < R →
    bernLevy p a R * Real.sqrt (min p (1 - p) * ∑ i, min |a i| R ^ 2) ≤ C * R

theorem lkrBernoulli_iff : Statements.lkrBernoulli ↔ ∃ C : ℝ, 0 < C ∧ LkrWith C :=
  Iff.rfl

/-- An integer interval of at most `N` points lies in a real interval of radius
`N/2`: the probability that `u - ∑ b_j y_j` falls in it is at most
`L(∑ b_j y_j, N/2)`. -/
theorem prob_isum_mem_Icc_le_bernLevy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} (y : Fin m → ℤ)
    {N : ℕ} (a b u : ℤ) (hcard : (Icc a b).card ≤ N) :
    prob (bernVec p (Fin m)) (fun v => u - (∑ j, if v j then y j else 0) ∈ Icc a b)
      ≤ bernLevy p (fun i => (y i : ℝ)) ((N : ℝ) / 2) := by
  have hle := prob_le_levy (bernVec p (Fin m)) (bsum fun i => (y i : ℝ)) ((N : ℝ) / 2)
    ((u : ℝ) - ((a : ℝ) + b) / 2)
  refine le_trans (prob_mono (isLaw_bernVec h0 h1 (Fin m)).nonneg fun v hv => ?_) hle
  have hS : bsum (fun i => (y i : ℝ)) v = ((isum y v : ℤ) : ℝ) := (cast_isum y v).symm
  have hl : a ≤ u - isum y v := (mem_Icc.mp hv).1
  have hr : u - isum y v ≤ b := (mem_Icc.mp hv).2
  have hl' : (a : ℝ) ≤ (u : ℝ) - ((isum y v : ℤ) : ℝ) := by exact_mod_cast hl
  have hr' : (u : ℝ) - ((isum y v : ℤ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr
  have hN : (b : ℝ) - a ≤ (N : ℝ) - 1 := by
    have hc : (b + 1 - a).toNat ≤ N := by rwa [Int.card_Icc] at hcard
    have h' : b - a ≤ (N : ℤ) - 1 := by omega
    exact_mod_cast h'
  rw [hS, abs_le]
  constructor <;> linarith

/-- The Lévy–Kolmogorov–Rogozin step of Lemma 4.4 (TeX 719-726): if `|y_j| > N`
for the indices `j ≤ δ₀ n`, of which there are `⌊δ₀ n⌋ ≥ 1` among the first
`ℓ > δ₀ n`, then `L(∑_{j ≤ ℓ} b_j y_j, N/2) ≤ 2C / √(δ₀ n min(p, 1-p))`. -/
theorem bernLevy_le_of_large_coords {C : ℝ} (hlkr : LkrWith C) {p δ₀ : ℝ} {N n ℓ : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hN : 1 ≤ N) (hn : 1 ≤ δ₀ * n) (hℓ : δ₀ * n < ℓ)
    (y : Fin ℓ → ℤ) (hy : ∀ j : Fin ℓ, ((j : ℕ) : ℝ) + 1 ≤ δ₀ * n → (N : ℤ) < |y j|) :
    bernLevy p (fun i => (y i : ℝ)) ((N : ℝ) / 2)
      ≤ 2 * C / Real.sqrt (δ₀ * n * min p (1 - p)) := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (N : ℝ) / 2 := ⟨_, rfl⟩
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 0 < R := by rw [hRdef]; linarith
  have hmin : 0 < min p (1 - p) := lt_min hp0 (by linarith)
  have hX : 0 < δ₀ * n * min p (1 - p) := mul_pos (by linarith) hmin
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Real.sqrt (δ₀ * n * min p (1 - p)) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDdef]; exact Real.sqrt_pos.mpr hX
  have hD2 : D ^ 2 = δ₀ * n * min p (1 - p) := by rw [hDdef]; exact Real.sq_sqrt hX.le
  rw [← hRdef, ← hDdef]
  have hL := hlkr p ℓ (fun i => (y i : ℝ)) R hp0 hp1 hR
  -- the number of coordinates known to be large
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊δ₀ * n⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) ≤ δ₀ * n := by rw [hmdef]; exact Nat.floor_le (by linarith)
  have hm2 : δ₀ * n < (m : ℝ) + 1 := by rw [hmdef]; exact Nat.lt_floor_add_one _
  have hm3 : (1 : ℝ) ≤ m := by
    have h : 1 ≤ m := by rw [hmdef]; exact Nat.le_floor (by simpa using hn)
    exact_mod_cast h
  have hmℓ : m ≤ ℓ := by
    have h : (m : ℝ) < ℓ := lt_of_le_of_lt hm1 hℓ
    exact_mod_cast h.le
  have hsum : (m : ℝ) * R ^ 2 ≤ ∑ i : Fin ℓ, min |(y i : ℝ)| R ^ 2 := by
    calc (m : ℝ) * R ^ 2 = ∑ _j : Fin m, R ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin m, min |(y (Fin.castLE hmℓ j) : ℝ)| R ^ 2 := sum_le_sum fun j _ => by
          have hj1 : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.2
          have hj : (((Fin.castLE hmℓ j : Fin ℓ) : ℕ) : ℝ) + 1 ≤ δ₀ * n := by
            have hval : ((Fin.castLE hmℓ j : Fin ℓ) : ℕ) = (j : ℕ) := rfl
            rw [hval]
            linarith
          have hlt : (N : ℝ) < |(y (Fin.castLE hmℓ j) : ℝ)| := by exact_mod_cast hy _ hj
          have hRle : R ≤ |(y (Fin.castLE hmℓ j) : ℝ)| := by rw [hRdef]; linarith
          rw [min_eq_right hRle]
      _ = ∑ i ∈ univ.map (Fin.castLEEmb hmℓ), min |(y i : ℝ)| R ^ 2 :=
          (sum_map univ (Fin.castLEEmb hmℓ) fun i : Fin ℓ => min |(y i : ℝ)| R ^ 2).symm
      _ ≤ ∑ i : Fin ℓ, min |(y i : ℝ)| R ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  have hsq : R * D / 2 ≤ Real.sqrt (min p (1 - p) * ∑ i : Fin ℓ, min |(y i : ℝ)| R ^ 2) := by
    refine (Real.le_sqrt' (by have := mul_pos hR hD; linarith)).mpr ?_
    have h1 : (R * D / 2) ^ 2 = min p (1 - p) * ((δ₀ * n / 4) * R ^ 2) := by
      rw [div_pow, mul_pow, hD2]; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsum) hmin.le
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
  have hB0 : 0 ≤ bernLevy p (fun i => (y i : ℝ)) R := bernLevy_nonneg hp0.le hp1.le _ _
  have h2 : bernLevy p (fun i => (y i : ℝ)) R * (R * D / 2) ≤ C * R :=
    (mul_le_mul_of_nonneg_left hsq hB0).trans hL
  have h3 : R * (bernLevy p (fun i => (y i : ℝ)) R * D) ≤ R * (2 * C) := by
    calc R * (bernLevy p (fun i => (y i : ℝ)) R * D)
        = 2 * (bernLevy p (fun i => (y i : ℝ)) R * (R * D / 2)) := by ring
      _ ≤ 2 * (C * R) := by linarith
      _ = R * (2 * C) := by ring
  exact (le_div_iff₀ hD).mpr (le_of_mul_le_mul_left h3 hR)

/-- The covering step of Lemma 4.4 (TeX 690-692): if a non-negative `g` has
sum at most `B` over every integer interval of at most `N` points, then its sum
over an interval `J` of at least `N` points is at most `(2 |J| / N) B`. -/
theorem sum_Icc_le_of_short {g : ℤ → ℝ} (hg : ∀ t, 0 ≤ g t) {N : ℕ} (hN : 1 ≤ N) {B : ℝ}
    (hB : ∀ a b : ℤ, (Icc a b).card ≤ N → ∑ t ∈ Icc a b, g t ≤ B) (a b : ℤ)
    (hcard : N ≤ (Icc a b).card) :
    ∑ t ∈ Icc a b, g t ≤ 2 * ((Icc a b).card : ℝ) / N * B := by
  have hB0 : 0 ≤ B := by
    have hempty : Icc (1 : ℤ) 0 = ∅ := Finset.Icc_eq_empty (by norm_num)
    have h := hB 1 0 (by rw [hempty]; exact Nat.zero_le _)
    rwa [hempty, sum_empty] at h
  have key : ∀ k : ℕ, ∀ a b : ℤ, b - a + 1 ≤ (k : ℤ) * N → ∑ t ∈ Icc a b, g t ≤ (k : ℝ) * B := by
    intro k
    induction k with
    | zero =>
      intro a b h
      simp only [Nat.cast_zero, zero_mul] at h ⊢
      rw [Finset.Icc_eq_empty (by omega), sum_empty]
    | succ k ih =>
      intro a b h
      have hk : b - (N : ℤ) - a + 1 ≤ (k : ℤ) * N := by
        push_cast at h
        linarith
      have h1 := ih a (b - N) hk
      have h2 : ∑ t ∈ Icc (b - (N : ℤ) + 1) b, g t ≤ B :=
        hB _ _ (by rw [Int.card_Icc]; omega)
      have hdisj : Disjoint (Icc a (b - (N : ℤ))) (Icc (b - (N : ℤ) + 1) b) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 => by
          have := (mem_Icc.mp ht1).2
          have := (mem_Icc.mp ht2).1
          omega
      have hsub : Icc a b ⊆ Icc a (b - (N : ℤ)) ∪ Icc (b - (N : ℤ) + 1) b := by
        intro t ht
        have h3 := mem_Icc.mp ht
        rw [mem_union, mem_Icc, mem_Icc]
        omega
      calc ∑ t ∈ Icc a b, g t
          ≤ ∑ t ∈ Icc a (b - (N : ℤ)) ∪ Icc (b - (N : ℤ) + 1) b, g t :=
            sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hg t
        _ = ∑ t ∈ Icc a (b - (N : ℤ)), g t + ∑ t ∈ Icc (b - (N : ℤ) + 1) b, g t :=
            sum_union hdisj
        _ ≤ (k : ℝ) * B + B := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = (Icc a b).card := ⟨_, rfl⟩
  rw [← hMdef] at hcard ⊢
  have hNpos : 0 < N := hN
  have hMN : M < N * (M / N + 1) := Nat.lt_mul_div_succ M hNpos
  have hM : (b + 1 - a).toNat = M := by rw [hMdef, Int.card_Icc]
  have hlen : b - a + 1 ≤ ((M / N + 1 : ℕ) : ℤ) * N := by
    have h1 : b - a + 1 ≤ (M : ℤ) := by omega
    have h2 : (M : ℤ) ≤ ((M / N + 1 : ℕ) : ℤ) * N := by
      have : M ≤ (M / N + 1) * N := by rw [mul_comm]; exact hMN.le
      exact_mod_cast this
    exact h1.trans h2
  have hk := key (M / N + 1) a b hlen
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hMr : (N : ℝ) ≤ M := by exact_mod_cast hcard
  have hone : (1 : ℝ) ≤ (M : ℝ) / N := (one_le_div hNr).mpr hMr
  have hdiv : ((M / N : ℕ) : ℝ) ≤ (M : ℝ) / N := Nat.cast_div_le
  have hcoef : ((M / N + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) / N := by
    push_cast
    rw [mul_div_assoc]
    linarith
  exact hk.trans (mul_le_mul_of_nonneg_right hcoef hB0)

/-- **Lemma 4.4 without the admissible set** (TeX 683-728), with the constant
`C` of the Lévy–Kolmogorov–Rogozin inequality explicit: the constant of the
lemma is `2 C`. Only `|x_i| > N` for the (1-based) indices `i ≤ δ₀ n` is used. -/
theorem simpleAC_core {C : ℝ} (hlkr : LkrWith C) {p δ₀ : ℝ} {N n ℓ : ℕ} (hℓ : ℓ ≤ n)
    (hp0 : 0 < p) (hp1 : p < 1) (hN : 1 ≤ N) (hn : 1 ≤ δ₀ * n) (hℓ' : δ₀ * n < ℓ)
    {f : ℤ → ℝ} (hf : IsL1Density f) (x : Fin n → ℤ)
    (hx : ∀ i : Fin n, ((i : ℕ) : ℝ) + 1 ≤ δ₀ * n → (N : ℤ) < |x i|) :
    (∀ a b : ℤ, (Icc a b).card ≤ N →
      ∑ t ∈ Icc a b, fAvg p f x ℓ hℓ t ≤ 2 * C / Real.sqrt (δ₀ * n * min p (1 - p))) ∧
    (∀ a b : ℤ, N ≤ (Icc a b).card →
      ∑ t ∈ Icc a b, fAvg p f x ℓ hℓ t
        ≤ 2 * ((Icc a b).card : ℝ) / N * (2 * C / Real.sqrt (δ₀ * n * min p (1 - p)))) := by
  have hshort : ∀ a b : ℤ, (Icc a b).card ≤ N →
      ∑ t ∈ Icc a b, fAvg p f x ℓ hℓ t ≤ 2 * C / Real.sqrt (δ₀ * n * min p (1 - p)) := by
    intro a b hcard
    have hlevy := bernLevy_le_of_large_coords hlkr hp0 hp1 hN hn hℓ'
      (fun j : Fin ℓ => x (Fin.castLE hℓ j)) (fun j hj => hx (Fin.castLE hℓ j) hj)
    exact sum_bernAvg_le_of_prob_le hp0.le hp1.le hf (fun j : Fin ℓ => x (Fin.castLE hℓ j))
      (Icc a b) fun u =>
        (prob_isum_mem_Icc_le_bernLevy hp0.le hp1.le (fun j : Fin ℓ => x (Fin.castLE hℓ j))
          a b u hcard).trans hlevy
  exact ⟨hshort, fun a b hcard =>
    sum_Icc_le_of_short (fun t => fAvg_nonneg hp0.le hp1.le hf.1 x ℓ hℓ t) hN hshort a b hcard⟩

/-- **Lemma 4.4 for `δ ∈ [δ₀, 1]`** (TeX 683-693) from the
Lévy–Kolmogorov–Rogozin inequality for weighted Bernoulli sums: the statement
`Statements.auxSimpleAC` with `δ < 1` replaced by `δ ≤ 1`. (The proof uses no
upper bound on `δ` at all, nor `δ₀ < 1`, nor `K ≥ 1`.) -/
theorem auxSimpleAC_le_one_of_lkrBernoulli (h : Statements.lkrBernoulli) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p δ₀ δ K : ℝ) (N n ℓ : ℕ) (hℓ : ℓ ≤ n),
        0 < p → p < 1 → 0 < δ₀ → δ₀ < 1 → δ₀ ≤ δ → δ ≤ 1 → 1 ≤ N → 1 ≤ K →
        1 / δ₀ ≤ n → δ₀ * n < ℓ →
        ∀ f : ℤ → ℝ, IsL1Density f →
        ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
        ∀ x : Fin n → ℤ, (∀ i, x i ∈ A i) →
          (∀ a b : ℤ, (Finset.Icc a b).card ≤ N →
            ∑ t ∈ Finset.Icc a b, fAvg p f x ℓ hℓ t
              ≤ C / Real.sqrt (δ₀ * n * min p (1 - p))) ∧
          (∀ a b : ℤ, N ≤ (Finset.Icc a b).card →
            ∑ t ∈ Finset.Icc a b, fAvg p f x ℓ hℓ t
              ≤ 2 * C * (Finset.Icc a b).card
                / (Real.sqrt (δ₀ * n * min p (1 - p)) * N)) := by
  obtain ⟨C, hC, hlkr⟩ := h
  refine ⟨2 * C, by positivity, ?_⟩
  intro p δ₀ δ K N n ℓ hℓ hp0 hp1 hδ₀ _ hδ _ hN _ hn hℓ' f hf A hA x hx
  have hn' : 1 ≤ δ₀ * n := by
    have h1 := (div_le_iff₀ hδ₀).mp hn
    linarith
  have hxN : ∀ i : Fin n, ((i : ℕ) : ℝ) + 1 ≤ δ₀ * n → (N : ℤ) < |x i| := by
    intro i hi
    have hi' : ((i : ℕ) : ℝ) + 1 ≤ δ * n :=
      hi.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n))
    have hnot := (hA.twoIntervals i hi').2.2 (x i) (hx i)
    rw [mem_Icc] at hnot
    by_contra hcon
    exact hnot (abs_le.mp (not_lt.mp hcon))
  obtain ⟨h1, h2⟩ := simpleAC_core (C := C) hlkr hℓ hp0 hp1 hN hn' hℓ' hf x hxN
  refine ⟨h1, fun a b hcard => (h2 a b hcard).trans (le_of_eq ?_)⟩
  have hmin : 0 < min p (1 - p) := lt_min hp0 (by linarith)
  have hD : 0 < Real.sqrt (δ₀ * n * min p (1 - p)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) hmin)
  have hN0 : (N : ℝ) ≠ 0 := by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    exact hNr.ne'
  have hD0 : Real.sqrt (δ₀ * n * min p (1 - p)) ≠ 0 := hD.ne'
  field_simp

/-- **Lemma 4.4** (TeX 683-693) from the Lévy–Kolmogorov–Rogozin inequality for
weighted Bernoulli sums. -/
theorem auxSimpleAC_of_lkrBernoulli (h : Statements.lkrBernoulli) : Statements.auxSimpleAC := by
  obtain ⟨C, hC, hmain⟩ := auxSimpleAC_le_one_of_lkrBernoulli h
  exact ⟨C, hC, fun p δ₀ δ K N n ℓ hℓ hp0 hp1 hδ₀ hδ₀1 hδ hδ1 =>
    hmain p δ₀ δ K N n ℓ hℓ hp0 hp1 hδ₀ hδ₀1 hδ hδ1.le⟩

end

end Tikhomirov.Averaging
