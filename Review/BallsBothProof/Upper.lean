module

public import Review.BallsBothProof.Levels
public import Review.BallsBothProof.Average

@[expose] public section

/-! The upper bound for both orientations, from the uniform one-sided bound in one environment. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology
open scoped Classical

/-- The one-sided bound in one environment under any admissible law, Section 8.2 of the paper. -/
def OneBound : Prop := ∀ {η : ℝ}, 0 < η → ∀ {h : ℕ} {f : ℕ → ℝ}, BallsNormal.Nonaffine h f → ∀ (x₁ : ℝ) {ε : ℝ}, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∃ D n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G),
    BallsGroup.Grouped (BallsGroup.width n) ρ → (#{i | ρ i = none} : ℝ) ≤ δ * √(n / Real.log n) → ∀ X₀ ∈ tables n d, BallsGroup.Frequent h (d / n) ρ X₀ →
      ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ → ∀ W : Table n → ℝ, Admissible ρ d X₀ W (2 * h) δ (1 / (n : ℝ) ^ D) →
        ∑ X ∈ env ρ d X₀ with (∀ I ∈ BallsGroup.places ρ h, BallsGroup.W h (d / n) f X I ≤ √n * level h n x), W X ≤ Real.exp (-((1 - ε) * rate h n x))

variable {n d : ℕ}

def flip (X : Table n) : Table n := fun i j => X j i

lemma prob_flip (E : Table n → Prop) : BallsNormal.prob n d (fun X => E (flip X)) = BallsNormal.prob n d E := BallsGroup.prob_view false E

lemma prob_mono {E F : Table n → Prop} (h : ∀ X ∈ tables n d, E X → F X) : BallsNormal.prob n d E ≤ BallsNormal.prob n d F := by
  unfold BallsNormal.prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hX
  exact mem_filter.2 ⟨h1, h X h1 h2⟩

/-- The bad environments are rare, and the additive error is absorbed. -/
lemma small_tail {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x, |x| ≤ x₁ →
    C ≤ ε * rate h n x ∧ C * rate h n x ≤ (n : ℝ) ^ (3 / 4 - 1 / 8 : ℝ) := by
  have t : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [rate_ge hh x₁, rate_le hh x₁, t.eventually_ge_atTop (C / ε), t2.eventually_ge_atTop (|C| * Real.exp x₁), eventually_gt_atTop 0] with n h1 h2 h3 h4 n0 x hx
  have n0 : (0 : ℝ) < n := by exact_mod_cast n0
  refine ⟨?_, ?_⟩
  · have := h3.trans (h1 x hx)
    rwa [div_le_iff₀' hε] at this
  · calc C * rate h n x ≤ |C| * (Real.exp x₁ * √n) := by
          have := h2 x (abs_le.1 hx).1
          have := rate_nonneg h n x
          exact (mul_le_mul_of_nonneg_right (le_abs_self C) this).trans (by gcongr)
      _ = (|C| * Real.exp x₁) * √n := by ring
      _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) * √n := by gcongr
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add n0]; norm_num

lemma x_range (x₁ : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x, |x| ≤ x₁ → -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x := by
  have L := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [L.eventually_ge_atTop x₁, L.eventually_ge_atTop 0] with n h1 h2 x hx
  simp only [Function.comp] at h1 h2
  have := Int.le_ceil (2 * Real.log (Real.log n))
  linarith [(abs_le.1 hx).1]

/-- The uniform law on the environments is admissible. -/
lemma uniform_admissible (l A : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G) (d : ℕ), (∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1) → ∀ X₀ ∈ tables n d,
      Admissible ρ d X₀ (fun _ => 1 / #(env ρ d X₀)) l ε (1 / (n : ℝ) ^ A) := by
  obtain ⟨δ, d0, H⟩ := rows_tilt l A hε
  filter_upwards [H] with n H G _ ρ d hρ X₀ h₀
  have := H G ρ d hρ X₀ h₀ (fun _ => 0) (fun _ => 1) (fun _ _ _ _ _ _ => by simp; positivity) (fun _ _ => one_pos) (fun _ _ _ _ _ _ _ => by linarith)
  simpa using this

lemma width_pos : ∀ᶠ n : ℕ in atTop, 0 < BallsGroup.width n ∧ BallsGroup.width n * BallsGroup.width n + BallsGroup.width n ≤ n := by
  filter_upwards [BallsGroup.width_facts, BallsTilt.ev_log 4 2 (s := 1 / 2) (by norm_num), BallsTilt.ev_log 2 1 (s := 1 / 2) (by norm_num), eventually_ge_atTop 16] with n h1 h2 h3 h4
  refine ⟨h1.2.1, ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have w := h1.2.2
  have s : √(n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  rw [← s] at h2 h3
  have s4 : 4 ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast h4)
  have ss := Real.mul_self_sqrt n0.le
  have w0 : (0 : ℝ) ≤ BallsGroup.width n := Nat.cast_nonneg _
  have : (BallsGroup.width n : ℝ) * BallsGroup.width n + BallsGroup.width n ≤ n := by nlinarith
  exact_mod_cast this

/-- The one-sided bound for a uniform table, with a set J of o(b₀) rows omitted. -/
theorem one_sided (B : OneBound) {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → ∀ J : Finset (Fin n), (#J : ℝ) ≤ δ * √(n / Real.log n) → ∀ x, |x| ≤ x₁ →
      BallsNormal.prob n d (fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) ≤ Real.exp (-((1 - ε) * rate h n x)) := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  obtain ⟨δ, d0, D, n₀, H⟩ := B hη hf x₁ (half_pos hε)
  obtain ⟨n₁, F⟩ := BallsGroup.frequency hη h (ε := 1 / 8) (by norm_num)
  refine ⟨min δ 1, by positivity, ?_⟩
  filter_upwards [uniform_admissible (2 * h) D d0, eventually_ge_atTop n₀, eventually_ge_atTop n₁, small_tail hh x₁ (half_pos hε) (Real.log 2), small_tail hh x₁ hε 1, width_pos, x_range x₁,
    BallsGroup.width_facts, eventually_ge_atTop 1, BallsTilt.ev_log 8 2 (s := 1 / 2) (by norm_num), eventually_ge_atTop 16] with n hu hn0 hn1 ht ht' hw hxr hwf n1 hl n16 d d1 d2 J hJ x hx
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  by_cases ne : (tables n d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne
    have : BallsNormal.prob n d (fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) = 0 := by
      unfold BallsNormal.prob
      rw [show BallsStrip.tables n d = ∅ from ne]; simp
    rw [this]; exact (Real.exp_pos _).le
  have Jn : BallsGroup.width n * BallsGroup.width n + #J ≤ n := by
    have a1 : (#J : ℝ) ≤ √(n : ℝ) := by
      refine hJ.trans ?_
      calc min δ 1 * √(n / Real.log n) ≤ 1 * √n := by
            gcongr
            · exact min_le_right _ _
            · exact div_le_self n0.le hwf.1
        _ = _ := one_mul _
    have w := hwf.2.2
    rw [← Real.sqrt_eq_rpow] at hl
    have s4 : 4 ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast n16)
    have ss := Real.mul_self_sqrt n0.le
    have w0 : (0 : ℝ) ≤ BallsGroup.width n := Nat.cast_nonneg _
    have : (BallsGroup.width n : ℝ) * BallsGroup.width n + #J ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨q, ρ, hρ, hJρ⟩ := groups_exist hw.1 J Jn
  have grouped : BallsGroup.Grouped (BallsGroup.width n) ρ := hρ
  have cJ : (#{i | ρ i = none} : ℝ) ≤ δ * √(n / Real.log n) := by
    have : ({i | ρ i = none} : Finset (Fin n)) = J := by ext i; simp [hJρ]
    rw [this]; refine hJ.trans ?_; gcongr; exact min_le_left _ _
  have hρ' : ∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1 := fun g => by
    have e : BallsTilt.size n = BallsGroup.width n := rfl
    have := hw.1
    rw [e]; rcases hρ g with h | h <;> omega
  let E : Table n → Prop := fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → BallsGroup.W h (d / n) f X I ≤ √n * level h n x
  have c0 : 0 ≤ Real.exp (-((1 - ε / 2) * rate h n x)) := (Real.exp_pos _).le
  have av := average_le (d := d) ρ (F := fun X => if E X then (1 : ℝ) else 0) (H := fun _ => 1) (c := Real.exp (-((1 - ε / 2) * rate h n x)))
    (fun X => by split_ifs <;> norm_num) (fun _ => zero_le_one) c0 (BallsGroup.Frequent h (d / n) ρ) (fun X₀ h₀ g => by
      have p : (0 : ℝ) < #(env ρ d X₀) := by exact_mod_cast card_pos.2 ⟨X₀, env_self h₀⟩
      have := H n d hn0 d1 d2 (Fin q) ρ grouped cJ X₀ h₀ g x (hxr x hx) (abs_le.1 hx).2 _ (hu (Fin q) ρ d hρ' X₀ h₀)
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ p] at this
      rw [sum_ind, sum_const, nsmul_eq_mul, mul_one]
      unfold cnt
      refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) this
      obtain ⟨h1, h2⟩ := mem_f.1 hX
      refine mem_f.2 ⟨h1, fun I hI => h2 I (mem_filter.1 hI).2.1 ?_⟩
      rw [disjoint_left]; intro i hi hiJ
      exact (mem_filter.1 hI).2.2 i hi ((hJρ i).2 hiJ))
  have fr := F n d hn1 d1 d2 (Fin q) ρ grouped
  have tp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  rw [sum_ind, sum_const, nsmul_eq_mul, mul_one] at av
  have m1 : BallsNormal.prob n d E ≤ Real.exp (-((1 - ε / 2) * rate h n x)) + Real.exp (-(n : ℝ) ^ (3 / 4 - 1 / 8 : ℝ)) := by
    have e1 : BallsNormal.prob n d E = cnt (tables n d) E / #(tables n d) := rfl
    have e2 : BallsNormal.prob n d (fun X => ¬ BallsGroup.Frequent h (d / n) ρ X) = cnt (tables n d) (fun X => ¬ BallsGroup.Frequent h (d / n) ρ X) / #(tables n d) := rfl
    rw [e2] at fr
    rw [e1, div_le_iff₀ tp, add_mul]
    refine av.trans ?_
    rw [div_le_iff₀ tp] at fr
    linarith
  refine m1.trans ?_
  have t1 := (ht x hx).1
  have t2 := (ht' x hx).2
  have r0 := rate_nonneg h n x
  have a1 : Real.exp (-((1 - ε / 2) * rate h n x)) ≤ Real.exp (-((1 - ε) * rate h n x)) / 2 := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_sub, Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith
  have a2 : Real.exp (-(n : ℝ) ^ (3 / 4 - 1 / 8 : ℝ)) ≤ Real.exp (-((1 - ε / 2) * rate h n x)) := by
    rw [Real.exp_le_exp]; nlinarith [mul_nonneg hε.le r0]
  linarith

end BallsRows
