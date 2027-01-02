module

public import Review.ExpansionReduceProof.FrameTests
public import Review.ExpansionReduceProof.Head

@[expose] public section

/-! # From approximate structure to a bounded head -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

/-- Both factors of a product below `c` can be enlarged. -/
theorem exists_mul_lt {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : A * B < c) :
    ∃ a b, A < a ∧ B < b ∧ a * b < c := by
  let t : ℝ := min 1 ((c - A * B) / (A + B + 2))
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (A + B + 2) ≤ c - A * B := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  refine ⟨A + t, B + t, by linarith, by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left ht1 ht0.le]

/-- A test on frames that live on the rows in `S` is visible from these rows. -/
theorem visible_test (S : Finset (Fin m)) (F : Finset (Matrix (Fin m) (Fin d) ℝ))
    (hF : ∀ P ∈ F, ∀ i ∉ S, P i = 0) (t : ℝ) :
    Visible S {x : Draw m n | ∃ P ∈ F, normF univ (Pᵀ * real x) ≤ t} := by
  intro x y hxy
  have key (P : Matrix (Fin m) (Fin d) ℝ) (hP : P ∈ F) : Pᵀ * real x = Pᵀ * real y := by
    ext k j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [show real x i j = real y i j from congrArg letter (congrFun (hxy i hi) j)]
    · simp only [Matrix.transpose_apply, hF P hP i hi, Pi.zero_apply, zero_mul]
  constructor
  · rintro ⟨P, hP, h⟩
    exact ⟨P, hP, by rwa [← key P hP]⟩
  · rintro ⟨P, hP, h⟩
    exact ⟨P, hP, by rwa [key P hP]⟩

/-- The rank event with a kernel frame that is concentrated on at most `s` rows, without a listed left
witness and on the good norm event. A net point on the head passes a test that is visible from the head.
Then the two cases of the head rank apply. -/
theorem near_rate (h : Regime ρ δ) (j d : ℕ) {θ K c : ℝ} (hθ : 1/2 ≤ θ) (hK : 0 < K)
    (hc : θ * (1/2) ^ d < c) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≤ τ₀, ∀ s : ℕ, ∀ᶠ n : ℕ in atTop,
      pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧ ¬ HasListed θ d (real x) ∧
        NormLe (real x) (K * √n) ∧ ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧
          Qᵀ * real x = 0 ∧ ∃ S : Finset (Fin (n - j)), S.card ≤ s ∧ normF Sᶜ Q ≤ τ} ≤ c ^ n := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  have hpos : (0 : ℝ) < (1/2) ^ d := by positivity
  have hb0 : 0 ≤ b := le_trans (mul_nonneg (by linarith) hpos.le) hb1.le
  have hhalf : (1/2 : ℝ) ^ d * (1/2) < b := by nlinarith
  obtain ⟨a, c₂, ha, hc₂, hac⟩ := exists_mul_lt hpos.le (by norm_num) hhalf
  have ha0 : 0 < a := hpos.trans ha
  obtain ⟨t, ht, htest⟩ := net_test h j d hK (sub_pos.mpr ha)
  refine ⟨min (t / 4) (1/4), by positivity, fun τ hτ s => ?_⟩
  have hτ1 : τ ≤ t / 4 := hτ.trans (min_le_left _ _)
  have hτ2 : τ < 1/2 := lt_of_le_of_lt (hτ.trans (min_le_right _ _)) (by norm_num)
  obtain ⟨L, hL⟩ := net_exists s d (half_pos ht)
  filter_upwards [htest L, high_head_rate (d := d) h j s hc₂, low_uniform h j d s hb1 hb0,
    poly_absorb hb0 hb2 (1 + 2 ^ 3 ^ s) s] with n h1 h2 h3 h4
  have hl := h.law n
  choose! F hF using fun (S : Finset (Fin (n - j))) (hS : S.card ≤ s) => hL (n - j) S hS
  let E : Finset (Fin (n - j)) → Set (Draw (n - j) n) := fun S =>
    {x | ∃ P ∈ F S, normF univ (Pᵀ * real x) ≤ t * K * √n}
  let Hi : Finset (Fin (n - j)) → Set (Draw (n - j) n) := fun S =>
    {x | x ∈ E S ∧ (real x).rank + d ≤ n - j ∧ S.card < headRank S (real x) + d}
  let Lo : Finset (Fin (n - j)) → Set (Draw (n - j) n) := fun S =>
    {x | headRank S (real x) + d ≤ S.card ∧ ¬ HasListed θ d (real x)}
  have hcover : {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧ ¬ HasListed θ d (real x) ∧
      NormLe (real x) (K * √n) ∧ ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧
        Qᵀ * real x = 0 ∧ ∃ S : Finset (Fin (n - j)), S.card ≤ s ∧ normF Sᶜ Q ≤ τ} ⊆
      {x | ∃ S ∈ univ.filter (fun S : Finset (Fin (n - j)) => S.card ≤ s), x ∈ Hi S ∪ Lo S} := by
    rintro x ⟨hx1, hx2, hx3, Q, hQ1, hQ2, S, hS, hQS⟩
    refine ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩, ?_⟩
    obtain ⟨-, -, P, hP1, hP2, -, hP3⟩ := head_frame hQ1 hQ2 hτ2 hQS hx3
    obtain ⟨-, -, hnet⟩ := hF S hS
    obtain ⟨P', hP', hu⟩ := hnet P hP1 hP2
    have hE : x ∈ E S := by
      refine ⟨P', hP', (near_point hx3 hP3 hu).trans ?_⟩
      have h0 := hx3.scale_nonneg
      have h5 : (2 * τ + t / 2) * (K * √n) ≤ t * (K * √n) :=
        mul_le_mul_of_nonneg_right (by linarith) h0
      linarith
    by_cases hr : headRank S (real x) + d ≤ S.card
    · exact Or.inr ⟨hr, hx2⟩
    · exact Or.inl ⟨hE, hx1, not_le.mp hr⟩
  refine (pr_mono hl hcover).trans ((pr_exists hl _ _ (b := (1 + 2 ^ 3 ^ s) * b ^ n)
    fun S hS => ?_).trans ?_)
  · have hS' := (mem_filter.mp hS).2
    obtain ⟨hF1, hF2, -⟩ := hF S hS'
    have hE : pr (ρ n) (δ n) (E S) ≤ a ^ n := by
      have := h1 (F S) hF1 fun P hP => (hF2 P hP).1
      rwa [add_sub_cancel] at this
    have hvis : Visible S (E S) := visible_test S (F S) (fun P hP => (hF2 P hP).2) _
    have hHi : pr (ρ n) (δ n) (Hi S) ≤ b ^ n := by
      refine (h2 S hS' (E S) hvis).trans ?_
      have hc0 : 0 ≤ c₂ := by linarith
      calc c₂ ^ n * pr (ρ n) (δ n) (E S) ≤ c₂ ^ n * a ^ n :=
            mul_le_mul_of_nonneg_left hE (pow_nonneg hc0 n)
        _ = (a * c₂) ^ n := by rw [mul_pow, mul_comm]
        _ ≤ b ^ n := pow_le_pow_left₀ (mul_nonneg ha0.le hc0) hac.le n
    refine (pr_union hl _ _).trans ?_
    have := h3 S hS'
    rw [add_mul, one_mul]
    exact add_le_add hHi this
  · refine le_trans ?_ h4
    calc _ ≤ ((n : ℝ) + 1) ^ s * ((1 + 2 ^ 3 ^ s) * b ^ n) :=
          mul_le_mul_of_nonneg_right (card_small' n j s) (by positivity)
      _ = _ := by ring

end FiniteMath.Verification.ExpansionReduceSteps
end
