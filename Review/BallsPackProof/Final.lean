module

public import Review.BallsPackProof.Converse
public import Review.BallsPackProof.Bound

@[expose] public section

/-! Theorem 6.1 and the second estimate of Theorem 1.1. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open BallsRows (Table Regular tables cnt level rate)
open scoped Classical

lemma allowed_down {n h : ℕ} {K : Finset (Table n)} (H : Allowed 2 h K) : Allowed 1 h K := ⟨H.1, fun q => by omega⟩

lemma allowed_rank {n d r : ℕ} {K : Finset (Table n)} (hK : K ⊆ tables n d) (H : Separated r K) : Allowed 2 (r + 1) K := by
  refine ⟨fun I hI X hX Y hY e => ?_, fun _ I hI X hX Y hY e => ?_⟩
  · by_contra q
    exact not_le.2 (H X hX Y hY q) (BallsFill.row_rank (mem_filter.1 (hK hX)).2 (mem_filter.1 (hK hY)).2 I hI fun i hi j => (e i hi j).symm)
  · by_contra q
    exact not_le.2 (H X hX Y hY q) (BallsFill.col_rank (mem_filter.1 (hK hX)).2 (mem_filter.1 (hK hY)).2 I hI fun i hi j => (e i hi j).symm)

lemma nonempty_of {η : ℝ} (hη : 0 < η) {n d : ℕ} (h2 : d ≤ (1 - η) * n) : (tables n d).Nonempty := by
  refine BallsGumbel.tables_nonempty ?_
  have : (d : ℝ) ≤ n := h2.trans (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  exact_mod_cast this

/-- The order alpha_r <= beta_2 <= beta_1. -/
theorem order (n d r : ℕ) : largest n d (Separated r) ≤ largest n d (Allowed 2 (r + 1)) ∧ largest n d (Allowed 2 (r + 1)) ≤ largest n d (Allowed 1 (r + 1)) :=
  ⟨largest_mono fun _ hK H => allowed_rank hK H, largest_mono fun _ _ H => allowed_down H⟩

/-- All three formulas at once. -/
theorem pack {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → 0 < largest n d (Separated r) ∧
    |-Real.log (largest n d (Allowed 1 (r + 1))) - price 1 (r + 1) n (d / n)| ≤ ε * b0 (r + 1) n ∧
    |-Real.log (largest n d (Allowed 2 (r + 1))) - price 2 (r + 1) n (d / n)| ≤ ε * b0 (r + 1) n ∧
    |-Real.log (largest n d (Separated r)) - price 2 (r + 1) n (d / n)| ≤ ε * b0 (r + 1) n := by
  have h2 : 2 ≤ r + 1 := by omega
  filter_upwards [below_one hη h2 hε, below_two hη hr hε, above one_bound hη h2 hε] with n B1 B2 A d d1 d2
  obtain ⟨p1, b1⟩ := B1 d d1 d2
  obtain ⟨p2, b2⟩ := B2 d d1 d2
  obtain ⟨o1, o2⟩ := order n d r
  have up : ∀ m : ℕ, 1 ≤ m → m ≤ 2 → 0 < largest n d (Allowed m (r + 1)) → price m (r + 1) n (d / n) - ε * b0 (r + 1) n ≤ -Real.log (largest n d (Allowed m (r + 1))) := by
    intro m m1 m2 pos
    have := Real.log_le_log pos (largest_le (Real.exp_pos _).le (A d d1 d2 m m1 m2))
    rw [Real.log_exp] at this; linarith
  have p3 := p2.trans_le o1
  have u1 := up 1 le_rfl one_le_two p1
  have u2 := up 2 one_le_two le_rfl p3
  have l1 := Real.log_le_log p2 o1
  refine ⟨p2, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

/-- The leading terms on the scale sqrt(n log n). -/
theorem second_scale {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → 0 < largest n d (Separated r) ∧
    |-Real.log (largest n d (Separated r)) - (n * BallsFill.mean (r + 1) (d / n) + tau (r + 1) (d / n) * √(2 * (r + 1 : ℕ) - 1) * √(n * Real.log n))| ≤ ε * √(n * Real.log n) := by
  have h2 : 2 ≤ r + 1 := by omega
  obtain ⟨t₀, t₁, t00, t01, T⟩ := tau_bounds hη h2
  obtain ⟨x₁, x0, X⟩ := best_bounded (t₀ := t₀) (t₁ := t₁) t00 (r + 1)
  have t10 : 0 < t₁ := by linarith
  filter_upwards [pack hη hr one_pos, log_top.eventually_ge_atTop (max 1 ((t₁ * (1 + x₁) + 1) / ε)), eventually_ge_atTop 1, logs (h := r + 1) (by omega) zero_le_one one_pos] with n P l n1 lb d d1 d2
  obtain ⟨p, -, -, H⟩ := P d d1 d2
  refine ⟨p, ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have l1 : 1 ≤ Real.log n := (le_max_left _ _).trans l
  have l2 := (le_max_right _ _).trans l
  rw [div_le_iff₀ hε] at l2
  obtain ⟨p1, p2⟩ := p_range (by omega) d1 d2
  obtain ⟨a1, a2⟩ := T _ p1 p2
  have hx := X 2 _ one_le_two le_rfl a1 a2
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have s1 : √n * u0 (r + 1) n = √(2 * (r + 1 : ℕ) - 1) * √(n * Real.log n) := by
    unfold u0
    rw [Real.sqrt_mul (by push_cast; linarith), Real.sqrt_mul n0.le]; ring
  have s2 : b0 (r + 1) n * Real.log n ≤ √(n * Real.log n) := by
    have g := u0_ge (h := r + 1) (n := n) (by omega) (by linarith)
    have s0 : 0 < √(Real.log n) := Real.sqrt_pos.2 (by linarith)
    have ss := Real.mul_self_sqrt (show 0 ≤ Real.log n by linarith)
    unfold b0
    rw [Real.sqrt_mul n0.le, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    calc √n * Real.log n = √n * √(Real.log n) * √(Real.log n) := by rw [mul_assoc, ss]
      _ ≤ _ := by gcongr
  have b := lb.1
  have e : price 2 (r + 1) n (d / n) - (n * BallsFill.mean (r + 1) (d / n) + tau (r + 1) (d / n) * √(2 * (r + 1 : ℕ) - 1) * √(n * Real.log n)) =
      tau (r + 1) (d / n) * b0 (r + 1) n * (1 + Real.log ((2 : ℕ) * c1 (r + 1) / tau (r + 1) (d / n))) := by
    unfold price; rw [s1]; ring
  have k : |tau (r + 1) (d / n) * b0 (r + 1) n * (1 + Real.log ((2 : ℕ) * c1 (r + 1) / tau (r + 1) (d / n)))| ≤ t₁ * (1 + x₁) * b0 (r + 1) n := by
    have t0 : 0 < tau (r + 1) (d / n) := by linarith
    rw [abs_mul, abs_of_pos (mul_pos t0 b)]
    have : |1 + Real.log ((2 : ℕ) * c1 (r + 1) / tau (r + 1) (d / n))| ≤ 1 + x₁ := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    calc _ ≤ t₁ * b0 (r + 1) n * (1 + x₁) := by gcongr
      _ = _ := by ring
  have fin : (t₁ * (1 + x₁) + 1) * b0 (r + 1) n ≤ ε * √(n * Real.log n) := by
    calc _ ≤ (Real.log n * ε) * b0 (r + 1) n := by gcongr
      _ = ε * (b0 (r + 1) n * Real.log n) := by ring
      _ ≤ _ := by gcongr
  rw [← e] at k
  have := abs_le.1 k
  have := abs_le.1 H
  rw [abs_le]; constructor <;> linarith

end BallsPack
