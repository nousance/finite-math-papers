module

public import Review.BallsGumbelProof.Rates
public import Review.BallsGumbelProof.Gap
public import Review.BallsNormalProof.Normal

@[expose] public section

/-! # Probabilities of tuples, uniformly in the degree and the tuple -/

noncomputable section
namespace BallsGumbel
open Finset Filter Topology MeasureTheory
open scoped Classical Nat

/-- Large orders and allowed degrees. -/
def reg (η : ℝ) : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓
  𝓟 {a | η * a.1 ≤ a.2 ∧ (a.2 : ℝ) ≤ (1 - η) * a.1 ∧ (BallsStrip.tables a.1 a.2).Nonempty}

lemma reg_iff {η : ℝ} {P : ℕ × ℕ → Prop} : (∀ᶠ a in reg η, P a) ↔
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → (d : ℝ) ≤ (1 - η) * n → (BallsStrip.tables n d).Nonempty → P (n, d) := by
  unfold reg
  rw [eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨n₀, H⟩; exact ⟨n₀, fun n d hn a b c => H n hn (n, d) rfl ⟨a, b, c⟩⟩
  · rintro ⟨n₀, H⟩; refine ⟨n₀, ?_⟩
    rintro n hn ⟨m, d⟩ rfl ⟨a, b, c⟩
    exact H m d hn a b c

lemma reg_fst {η : ℝ} : Tendsto Prod.fst (reg η) atTop := tendsto_comap.mono_left inf_le_left

variable {sides : Finset Bool} {h k : ℕ} {f : ℕ → ℝ} {η : ℝ}

/-- The score over the square root of n. -/
def root (h : ℕ) (f : ℕ → ℝ) (a : ℕ × ℕ) (X : BallsStrip.Table a.1) (I : Index a.1) : ℝ :=
  BallsNormal.score h (a.2 / a.1) f X I / Real.sqrt a.1

abbrev tab (a : ℕ × ℕ) : Finset (BallsStrip.Table a.1) := BallsStrip.tables a.1 a.2

lemma error_small (K : ℝ) (k m : ℕ) :
    Tendsto (fun n : ℕ => (number sides h n : ℝ) ^ k * (n : ℝ) ^ m * (K / (n : ℝ) ^ (h * k + m + 1))) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => 2 ^ k * |K| / (n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_gt_atTop 0] with n n0
  have n0 : (0 : ℝ) < n := by exact_mod_cast n0
  have c : (number sides h n : ℝ) ^ k ≤ (2 * (n : ℝ) ^ h) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) (number_le n) k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (h * k + m + 1)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (number sides h n : ℝ) ^ k * (n : ℝ) ^ m)]
  calc _ ≤ (2 * (n : ℝ) ^ h) ^ k * (n : ℝ) ^ m * (|K| / (n : ℝ) ^ (h * k + m + 1)) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, pow_succ, pow_add]; field_simp

theorem tuple_uniform (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) (x : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a : ℕ × ℕ in reg η, ∀ L ∈ apart sides h a.1 k,
      |(number sides h a.1 : ℝ) ^ k * prb (tab a) (fun X => ∀ i, level sides h (x i) a.1 < root h f a X (L i).1) - Real.exp (-∑ i, x i)| ≤ δ := by
  obtain ⟨C, C0, H⟩ := BallsNormal.normal hη zero_le_one h k k hf
  obtain ⟨K, H⟩ := H (h * k + 0 + 1)
  set P := Real.exp (-∑ i, x i) with hP
  have P0 : 0 < P := Real.exp_pos _
  set ε := min 1 (δ / (5 * (P + 1))) with hε
  have ε0 : 0 < ε := lt_min one_pos (by positivity)
  have ε1 : ε ≤ 1 := min_le_left _ _
  have ε2 : ε * (5 * (P + 1)) ≤ δ := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨n₀, H⟩ := H ε ε0
  have lim : ∀ C : ℝ, Tendsto (fun n : ℕ => ∏ i, ((number sides h n : ℝ) * Q (level sides h (x i) n + C / Real.sqrt n))) atTop (𝓝 P) := fun C => by
    have := tendsto_finsetProd univ fun i _ => level_tail h0 hs (x i) C
    rwa [← Real.exp_sum, sum_neg_distrib] at this
  have er := error_small (sides := sides) (h := h) K k 0
  have a1 := (reg_fst (η := η)).eventually ((lim (-C)).eventually_lt_const (lt_add_of_pos_right P ε0))
  have a2 := (reg_fst (η := η)).eventually ((lim C).eventually_const_lt (sub_lt_self P ε0))
  have a3 := (reg_fst (η := η)).eventually (er.eventually_lt_const ε0)
  have a4 : ∀ᶠ a in reg η, 1 ≤ a.1 ∧ n₀ ≤ a.1 ∧ η * a.1 ≤ a.2 ∧ (a.2 : ℝ) ≤ (1 - η) * a.1 ∧ (tab a).Nonempty :=
    reg_iff.2 ⟨max 1 n₀, fun n d hn u v w => ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn, u, v, w⟩⟩
  filter_upwards [a1, a2, a3, a4] with a b1 b2 b3 b4 L hL
  obtain ⟨n, d⟩ := a
  obtain ⟨n1, c1, c2, c3, c4⟩ := b4
  dsimp only at *
  have ap := (mem_filter.1 hL).2
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have p0 : (0 : ℝ) < d / n := lt_of_lt_of_le hη (by rwa [le_div_iff₀ n0])
  have p1 : (d : ℝ) / n < 1 := lt_of_le_of_lt (by rwa [div_le_iff₀ n0] : (d : ℝ) / n ≤ 1 - η) (by linarith)
  obtain ⟨u, v⟩ := H n d c1 c2 c3 c4 (fun i => (L i).1) (fun i => idx_card _) (fun a i => if i = a then 1 else 0)
    (fun a i => by split_ifs <;> simp) (fun i => level sides h (x i) n)
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at u v
  rw [disjoint_tail p0 p1 hf _ (fun i => idx_card _) ap] at u v
  set N : ℝ := (number sides h n : ℝ)
  have N0 : 0 ≤ N ^ k := pow_nonneg (Nat.cast_nonneg _) _
  change |N ^ k * BallsNormal.prob n d _ - P| ≤ δ
  set q := BallsNormal.prob n d fun X => ∀ i, level sides h (x i) n < BallsNormal.score h (d / n) f X (L i).1 / Real.sqrt n
  change |N ^ k * q - P| ≤ δ
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at b1 b2
  simp only [neg_div, ← sub_eq_add_neg] at b1
  rw [pow_zero, mul_one] at b3
  have u := mul_le_mul_of_nonneg_left u N0
  have v := mul_le_mul_of_nonneg_left v N0
  set U := ∏ i, Q (level sides h (x i) n - C / Real.sqrt n)
  set V := ∏ i, Q (level sides h (x i) n + C / Real.sqrt n)
  set E := K / (n : ℝ) ^ (h * k + 0 + 1)
  have w1 : N ^ k * q ≤ (1 + ε) * (P + ε) + ε := by nlinarith
  have w2 : P - ε ≤ (1 + ε) * (N ^ k * q) + ε := by nlinarith
  rw [abs_le]
  constructor
  · have : ε * (N ^ k * q) ≤ ε * (2 * (P + 1) + 1) := mul_le_mul_of_nonneg_left (by nlinarith) ε0.le
    nlinarith
  · nlinarith

theorem tuple_sum (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) (x : Fin k → ℝ) :
    Tendsto (fun a : ℕ × ℕ => ∑ L ∈ apart sides h a.1 k, prb (tab a) fun X => ∀ i, level sides h (x i) a.1 < root h f a X (L i).1)
      (reg η) (𝓝 (Real.exp (-∑ i, x i))) := by
  set P := Real.exp (-∑ i, x i) with hP
  have r := ((apart_all (h := h) h0 hs k).comp (reg_fst (η := η))).const_mul P
  rw [mul_one] at r
  refine tendsto_of_tendsto_of_dist r (Metric.tendsto_nhds.2 fun δ hδ => ?_)
  filter_upwards [tuple_uniform h0 hs hη hf x (half_pos hδ), (reg_fst (η := η)).eventually ((number_top (h := h) h0 hs).eventually_gt_atTop 0)] with a H N0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq, Function.comp_apply]
  have Np : (0 : ℝ) < (number sides h a.1 : ℝ) ^ k := pow_pos N0 k
  rw [abs_sub_comm]
  have e : (∑ L ∈ apart sides h a.1 k, prb (tab a) fun X => ∀ i, level sides h (x i) a.1 < root h f a X (L i).1) -
      P * (#(apart sides h a.1 k) / (number sides h a.1 : ℝ) ^ k) = (∑ L ∈ apart sides h a.1 k,
        ((number sides h a.1 : ℝ) ^ k * (prb (tab a) fun X => ∀ i, level sides h (x i) a.1 < root h f a X (L i).1) - P)) / (number sides h a.1 : ℝ) ^ k := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; field_simp
  rw [e, abs_div, abs_of_pos Np, div_lt_iff₀ Np]
  calc _ ≤ ∑ L ∈ apart sides h a.1 k, δ / 2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum H)
    _ = #(apart sides h a.1 k) * (δ / 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (number sides h a.1 : ℝ) ^ k * (δ / 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast apart_le) (by positivity)
    _ < _ := by nlinarith

end BallsGumbel
