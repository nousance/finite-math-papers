module

public import Review.ExpansionProof.Cube
public import Review.ExpansionProof.CubeLimit
public import Review.ExpansionProof.Singularity

@[expose] public section

/-!
# Corollary 10 in ambient dimension n

Use a direct average over Boolean arrays for fair signs and the full weighted
ternary grid otherwise. The common exponential errors are expressed in n.
-/

noncomputable section
namespace FiniteMath.Boundary.Cube

open Filter Finset Topology
open scoped Classical

variable {m n : ℕ}

private theorem rate {b : ℝ} (hb : 0 < b) (hb' : b < 1) (hn : 2 ≤ n) :
    b^(n-1) ≤ Real.exp (-((-Real.log b / 2) * n)) := by
  have hl := Real.log_neg hb hb'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ = Real.exp (((n-1 : ℕ) : ℝ) * Real.log b) := by
      rw [Real.exp_natCast_mul, Real.exp_log hb]
    _ ≤ _ := by
      rw [Real.exp_le_exp, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      nlinarith

theorem ternary_bound :
    ∀ T : ℝ, 0 ≤ T →
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
        (∑ x : Sample (n-1) n, if cubeS x ≠ cubeX x then weight ρ (pos ρ δ) (neg ρ δ) x
          else 0) ≤ Real.exp (-(c*n)) ∧
        |(∑ x : Sample (n-1) n, weight ρ (pos ρ δ) (neg ρ δ) x * cubeS x) -
          cubeMeanApprox ρ δ n| ≤ Real.exp (-(c*n)) := by
  intro T hT
  obtain ⟨w, b, hw, hb, hb', h⟩ := cube_gap square_gap T hT
  refine ⟨w, -Real.log b / 2, hw, by linarith [Real.log_neg hb hb'], ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually h, eventually_ge_atTop 2]
    with n hgap hn ρ δ hr hr' hd
  have hd' : ((n-1 : ℕ) : ℝ) * δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) (sq_nonneg _)).trans hd
  have he := hgap ρ δ hr hr' hd'
  unfold cubeMean at he
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  have hr := rate hb hb' hn
  refine ⟨le_trans (le_of_eq ?_) (he.1.trans hr), he.2.trans hr⟩
  exact sum_congr rfl fun x _ => by congr 1

def booleanSection (x : SignArray m n) : ℕ :=
  (univ.filter fun b : Fin n → Bool =>
    (fun j => if b j then (1 : ℝ) else -1) ∈
      Submodule.span ℝ (Set.range fun i j => if x i j then (1 : ℝ) else -1)).card

theorem boolean_section (x : SignArray m n) :
    cubeS (signSample x) = booleanSection x := by
  have he : cubeRow (signSample x) = fun i j => if x i j then (1 : ℝ) else -1 := by
    funext i j
    exact congrFun (congrFun (realMat_signSample x) i) j
  rw [cubeS, cubeSpan, he]
  rfl

theorem fair_mean (m n : ℕ) :
    (∑ x : Sample m n, weight 0 (1/2) (1/2) x * cubeS x) =
      (∑ x : SignArray m n, (booleanSection x : ℝ)) / 2^(m*n) := by
  let S := (univ : Finset (SignArray m n)).image signSample
  rw [← sum_subset (s₁ := S) (subset_univ _) (by
    intro x _ hx
    have h : weight 0 (1/2) (1/2) x = 0 := by
      by_contra hn
      obtain ⟨y, rfl⟩ := exists_signSample_of_nonzero hn
      exact hx (mem_image_of_mem _ (mem_univ y))
    rw [h, zero_mul])]
  rw [show S = _ from rfl, sum_image signSample_injective.injOn, sum_div]
  exact sum_congr rfl fun x _ => by rw [weight_signSample, boolean_section, one_div, div_eq_inv_mul]

theorem fair_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (((univ : Finset (SignArray (n-1) n)).filter fun x =>
          booleanSection x ≠ 2*(n-1)).card : ℝ) / 2^((n-1)*n) ≤ Real.exp (-(c*n)) ∧
      |(∑ x : SignArray (n-1) n, (booleanSection x : ℝ)) / 2^((n-1)*n) -
        ((n-1 : ℕ) : ℝ) * (n+2)| ≤ Real.exp (-(c*n)) := by
  obtain ⟨b, hb, hb', h⟩ := fair_cube_gap square_gap
  refine ⟨-Real.log b / 2, by linarith [Real.log_neg hb hb'], ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually h, eventually_ge_atTop 2] with n hg hn
  have hr := rate hb hb' hn
  have he : ((n-1 : ℕ) : ℝ) + 3 = n + 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  unfold cubeMean at hg
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), prob_fair_eq_card, he] at hg
  simp only [pos, neg, sub_zero, add_zero, one_mul, fair_mean, boolean_section] at hg
  refine ⟨le_trans (le_of_eq ?_) (hg.1.trans hr), hg.2.trans hr⟩
  congr 3

theorem transition {ρ δ : ℕ → ℝ} {y s : ℝ}
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    (∀ t : ℝ, Tendsto (fun n => ∑ x : Sample (n-1) n,
      if (cubeS x : ℝ) ≤ t then weight (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n)) x else 0) atTop
        (𝓝 (∑' k : ℕ, if 2 * (k : ℝ) ≤ t then cubePoisson (Real.exp (-y)) k else 0))) ∧
    Tendsto (fun n => ∑ x : Sample (n-1) n,
      weight (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n)) x * cubeS x) atTop
        (𝓝 (2 * Real.exp (-y) + Real.exp (-y)^2 * Real.cosh (4 * s))) := by
  obtain ⟨hc, hm⟩ := cube_transition (cube_gap square_gap) hw hs
  constructor
  · intro t
    apply (hc t).congr
    exact fun n => sum_congr rfl fun x _ => by congr 1
  · apply hm.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [cubeMean, Nat.sub_add_cancel hn]

end FiniteMath.Boundary.Cube
end
