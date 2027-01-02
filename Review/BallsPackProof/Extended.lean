module

public import Review.BallsPackProof.Rates
public import Review.BallsBothProof.Upper

@[expose] public section

/-! The one-sided upper bound in the extended range of x. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open BallsRows
open scoped Classical

lemma tail_ext {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ →
    C ≤ ε * rate h n x ∧ 1 * rate h n x ≤ (n : ℝ) ^ (3 / 4 - 1 / 8 : ℝ) := by
  filter_upwards [small_tail hh |x₁| hε C, rate_asymp hh x₁ one_pos, BallsTilt.ev_log (2 * c1 h * Real.exp 1) 2 (s := 1 / 8) (by norm_num), log_top.eventually_ge_atTop 1, eventually_ge_atTop 1,
    (u0_top hh).eventually_ge_atTop 1] with n hs ha hl l1 n1 u1 x hx hx1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have ce := Int.ceil_lt_add_one (2 * Real.log (Real.log n))
  refine ⟨(hs x₁ le_rfl).1.trans (mul_le_mul_of_nonneg_left ?_ hε.le), ?_⟩
  · unfold rate
    refine mul_le_mul_of_nonneg_left (Q_anti ?_) (Nat.cast_nonneg _)
    unfold level; gcongr
  · have a := (abs_le.1 (ha x (by linarith) hx1)).2
    have c0 := c1_pos h
    have b1 : b0 h n ≤ √n := div_le_self (Real.sqrt_nonneg _) u1
    have b00 : 0 ≤ b0 h n := div_nonneg (Real.sqrt_nonneg _) (by linarith)
    have e1 : Real.exp (-x) ≤ Real.exp 1 * Real.log n ^ 2 := by
      have : Real.log n ^ 2 = Real.exp (2 * Real.log (Real.log n)) := by
        rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
      rw [this, ← Real.exp_add, Real.exp_le_exp]; linarith
    have e2 : c1 h * b0 h n * Real.exp (-x) ≤ c1 h * √n * (Real.exp 1 * Real.log n ^ 2) := by gcongr
    calc _ ≤ 2 * (c1 h * √n * (Real.exp 1 * Real.log n ^ 2)) := by linarith
      _ = (2 * c1 h * Real.exp 1) * Real.log n ^ 2 * √n := by ring
      _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) * √n := by gcongr
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add n0]; norm_num

/-- The one-sided bound for a uniform table, with a set J of o(b₀) rows omitted, for all x between -ceil(2 log log n) and a constant. -/
theorem one_sided_ext (B : OneBound) {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → ∀ J : Finset (Fin n), (#J : ℝ) ≤ δ * √(n / Real.log n) → ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ →
      BallsNormal.prob n d (fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → _root_.BallsGroup.W h (d / n) f X I ≤ √n * level h n x) ≤ Real.exp (-((1 - ε) * rate h n x)) := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  obtain ⟨δ, d0, D, n₀, H⟩ := B hη hf x₁ (half_pos hε)
  obtain ⟨n₁, F⟩ := _root_.BallsGroup.frequency hη h (ε := 1 / 8) (by norm_num)
  refine ⟨min δ 1, by positivity, ?_⟩
  filter_upwards [uniform_admissible (2 * h) D d0, eventually_ge_atTop n₀, eventually_ge_atTop n₁, tail_ext hh x₁ (half_pos hε) (Real.log 2), tail_ext hh x₁ hε 1, width_pos,
    _root_.BallsGroup.width_facts, eventually_ge_atTop 1, BallsTilt.ev_log 8 2 (s := 1 / 2) (by norm_num), eventually_ge_atTop 16] with n hu hn0 hn1 ht ht' hw hwf n1 hl n16 d d1 d2 J hJ x hx hx1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  by_cases ne : (tables n d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne
    have : BallsNormal.prob n d (fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → _root_.BallsGroup.W h (d / n) f X I ≤ √n * level h n x) = 0 := by
      unfold BallsNormal.prob
      rw [show BallsStrip.tables n d = ∅ from ne]; simp
    rw [this]; exact (Real.exp_pos _).le
  have Jn : _root_.BallsGroup.width n * _root_.BallsGroup.width n + #J ≤ n := by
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
    have w0 : (0 : ℝ) ≤ _root_.BallsGroup.width n := Nat.cast_nonneg _
    have : (_root_.BallsGroup.width n : ℝ) * _root_.BallsGroup.width n + #J ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨q, ρ, hρ, hJρ⟩ := groups_exist hw.1 J Jn
  have grouped : _root_.BallsGroup.Grouped (_root_.BallsGroup.width n) ρ := hρ
  have cJ : (#{i | ρ i = none} : ℝ) ≤ δ * √(n / Real.log n) := by
    have : ({i | ρ i = none} : Finset (Fin n)) = J := by ext i; simp [hJρ]
    rw [this]; refine hJ.trans ?_; gcongr; exact min_le_left _ _
  have hρ' : ∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1 := fun g => by
    have e : BallsTilt.size n = _root_.BallsGroup.width n := rfl
    have := hw.1
    rw [e]; rcases hρ g with h | h <;> omega
  let E : Table n → Prop := fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → _root_.BallsGroup.W h (d / n) f X I ≤ √n * level h n x
  have c0 : 0 ≤ Real.exp (-((1 - ε / 2) * rate h n x)) := (Real.exp_pos _).le
  have av := average_le (d := d) ρ (F := fun X => if E X then (1 : ℝ) else 0) (H := fun _ => 1) (c := Real.exp (-((1 - ε / 2) * rate h n x)))
    (fun X => by split_ifs <;> norm_num) (fun _ => zero_le_one) c0 (_root_.BallsGroup.Frequent h (d / n) ρ) (fun X₀ h₀ g => by
      have p : (0 : ℝ) < #(env ρ d X₀) := by exact_mod_cast card_pos.2 ⟨X₀, env_self h₀⟩
      have := H n d hn0 d1 d2 (Fin q) ρ grouped cJ X₀ h₀ g x hx hx1 _ (hu (Fin q) ρ d hρ' X₀ h₀)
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
    have e2 : BallsNormal.prob n d (fun X => ¬ _root_.BallsGroup.Frequent h (d / n) ρ X) = cnt (tables n d) (fun X => ¬ _root_.BallsGroup.Frequent h (d / n) ρ X) / #(tables n d) := rfl
    rw [e2] at fr
    rw [e1, div_le_iff₀ tp, add_mul]
    refine av.trans ?_
    rw [div_le_iff₀ tp] at fr
    linarith
  refine m1.trans ?_
  have t1 := (ht x hx hx1).1
  have t2 := (ht' x hx hx1).2
  have r0 := rate_nonneg h n x
  have a1 : Real.exp (-((1 - ε / 2) * rate h n x)) ≤ Real.exp (-((1 - ε) * rate h n x)) / 2 := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_sub, Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith
  have a2 : Real.exp (-(n : ℝ) ^ (3 / 4 - 1 / 8 : ℝ)) ≤ Real.exp (-((1 - ε / 2) * rate h n x)) := by
    rw [Real.exp_le_exp]; nlinarith [mul_nonneg hε.le r0]
  linarith

end BallsPack
