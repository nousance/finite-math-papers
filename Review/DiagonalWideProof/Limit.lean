module

public import Review.DiagonalWideProof.Riemann
public import Review.DiagonalWideProof.Weight
public import Review.DiagonalWideProof.Lattice

@[expose] public section

/-! # The local limit theorem for products of reciprocal factorials on a lattice -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset MeasureTheory Filter Topology
open scoped Classical

variable {B : Type} [Fintype B] {D : ℕ}

/-- The weight of the count vector k + A z. -/
def Wt (a : Fin D → B → ℤ) (k : ℕ) (z : Fin D → ℤ) : ℝ := ∏ x, wt1 k (app a z x)

/-- √n for n = N k. -/
def sq (B : Type) [Fintype B] (k : ℕ) : ℝ := √((Fintype.card B : ℝ) * k)

theorem Wt_nonneg (a : Fin D → B → ℤ) (k : ℕ) (z : Fin D → ℤ) : 0 ≤ Wt a k z := prod_nonneg fun x _ => wt1_nonneg _ _

theorem appR_div (a : Fin D → B → ℤ) (y : Fin D → ℝ) (s : ℝ) (x : B) : appR a (fun j => y j / s) x = appR a y x / s := by
  simp only [appR]; rw [sum_div]; exact sum_congr rfl fun j _ => by ring

theorem Wt_le [Nonempty B] {a : Fin D → B → ℤ} (zero : ∀ z, ∑ x, app a z x = 0) {k : ℕ} (hk : 1 ≤ k) (z : Fin D → ℤ) :
    Wt a k z ≤ Real.exp (-(1 / 2 * ∑ x, appR a (fun j => (z j : ℝ) / sq B k) x ^ 2)) := by
  set n := Fintype.card B * k with hn
  have c1 : 1 ≤ Fintype.card B := Fintype.card_pos
  have kn : k ≤ n := Nat.le_mul_of_pos_left k c1
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases q : ∀ x, 0 ≤ (k : ℤ) + app a z x
  · have tot : ∑ x, ((k : ℤ) + app a z x) = n := by rw [sum_add_distrib, zero z, hn]; simp
    have le : ∀ x, (k : ℤ) + app a z x ≤ n := fun x => tot ▸ single_le_sum (fun y _ => q y) (mem_univ x)
    refine (Finset.prod_le_prod₀ (fun x _ => wt1_nonneg _ _) fun x _ => wt1_le hk kn (app a z x) (le x)).trans (le_of_eq ?_)
    rw [← Real.exp_sum]; congr 1
    have z0 : ∑ x, ((app a z x : ℤ) : ℝ) = 0 := by exact_mod_cast zero z
    have s2 : sq B k ^ 2 = n := by rw [sq, Real.sq_sqrt (by positivity), hn]; push_cast; ring
    simp only [appR_div, ← app_cast, div_pow, s2]
    rw [sum_sub_distrib, sum_neg_distrib, ← sum_div, ← sum_div, ← sum_div, z0]; field_simp; ring
  · push Not at q
    obtain ⟨x, hx⟩ := q
    have : Wt a k z = 0 := prod_eq_zero (mem_univ x) (by rw [wt1, if_neg (by omega)])
    rw [this]; positivity

theorem sq_tend (B : Type) [Fintype B] [Nonempty B] : Tendsto (fun k : ℕ => sq B (k + 1)) atTop atTop := by
  have c0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  refine Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop c0 ?_)
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem fl_tend {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (y : Fin D → ℝ) (i : Fin D) :
    Tendsto (fun k => (fl (s k) y i : ℝ) / s k) atTop (𝓝 (y i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun k => 1 / s k) atTop (𝓝 0) := by
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp hs
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((hs.eventually_ge_atTop 1).mono fun k hk => ?_) l
  exact fl_near hk y i

theorem app_tend (a : Fin D → B → ℤ) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (y : Fin D → ℝ) (x : B) :
    Tendsto (fun k => ((app a (fl (s k) y) x : ℤ) : ℝ) / s k) atTop (𝓝 (appR a y x)) := by
  have e : ∀ k, ((app a (fl (s k) y) x : ℤ) : ℝ) / s k = appR a (fun j => (fl (s k) y j : ℝ) / s k) x := fun k => by rw [appR_div, app_cast]
  simp only [e, appR]
  exact tendsto_finsetSum _ fun j _ => (fl_tend hs y j).mul_const _

theorem wt1_tend [Nonempty B] (a : Fin D → B → ℤ) (y : Fin D → ℝ) (x : B) :
    Tendsto (fun k : ℕ => wt1 (k + 1) (app a (fl (sq B (k + 1)) y) x)) atTop (𝓝 (Real.exp (-(Fintype.card B / 2 * appR a y x ^ 2)))) := by
  have hs := sq_tend B
  have ht := app_tend a hs y x
  set N : ℝ := ((Fintype.card B : ℕ) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set h : ℕ → ℤ := fun k => app a (fl (sq B (k + 1)) y) x with hh
  set e : ℕ → ℝ := fun k => (h k : ℝ) / sq B (k + 1) with he
  have spos : ∀ k : ℕ, 0 < sq B (k + 1) := fun k => Real.sqrt_pos.mpr (mul_pos N0 (Nat.cast_pos.mpr k.succ_pos))
  have ss : ∀ k : ℕ, sq B (k + 1) ^ 2 = N * ((k + 1 : ℕ) : ℝ) := fun k => Real.sq_sqrt (by positivity)
  have hk : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) = sq B (k + 1) ^ 2 / N := fun k => by rw [ss]; field_simp
  have hv : ∀ k, (h k : ℝ) = e k * sq B (k + 1) := fun k => by rw [he]; have := (spos k).ne'; field_simp
  have inv : Tendsto (fun k : ℕ => (sq B (k + 1))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have b1 : Tendsto (fun k => N * |e k| * (sq B (k + 1))⁻¹ + 2 * N ^ 2 * |e k| ^ 3 * (sq B (k + 1))⁻¹) atTop (𝓝 0) := by
    have t1 := (ht.abs.const_mul N).mul inv
    have t2 := ((ht.abs.pow 3).const_mul (2 * N ^ 2)).mul inv
    simpa using t1.add t2
  have small : ∀ᶠ k in atTop, 2 * |(h k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) := by
    have t1 := (ht.abs.const_mul (2 * N)).mul inv
    rw [mul_zero] at t1
    filter_upwards [t1.eventually (gt_mem_nhds one_pos)] with k q
    have p := spos k
    rw [hv, abs_mul, abs_of_pos p, hk, le_div_iff₀ N0]
    change 2 * N * |e k| * (sq B (k + 1))⁻¹ < 1 at q
    rw [← div_eq_mul_inv, div_lt_one p] at q
    nlinarith
  have bound : ∀ᶠ k in atTop, |wt1 (k + 1) (h k) * Real.exp (N / 2 * e k ^ 2) - 1| ≤
      2 * (N * |e k| * (sq B (k + 1))⁻¹ + 2 * N ^ 2 * |e k| ^ 3 * (sq B (k + 1))⁻¹) := by
    filter_upwards [small, b1.eventually (gt_mem_nhds one_pos)] with k q q1
    obtain ⟨θ, h1, h2⟩ := wt1_near (by omega : 1 ≤ k + 1) (h k) q
    have p := spos k
    have e1 : (h k : ℝ) ^ 2 / (2 * ((k + 1 : ℕ) : ℝ)) = N / 2 * e k ^ 2 := by rw [hv, hk]; field_simp
    have e2 : |(h k : ℝ)| / ((k + 1 : ℕ) : ℝ) + |(h k : ℝ)| ^ 3 * 2 / ((k + 1 : ℕ) : ℝ) ^ 2 =
        N * |e k| * (sq B (k + 1))⁻¹ + 2 * N ^ 2 * |e k| ^ 3 * (sq B (k + 1))⁻¹ := by
      rw [hv, hk, abs_mul, abs_of_pos p]; field_simp
    rw [e2] at h2
    rw [h1, e1, ← Real.exp_add, show -(N / 2 * e k ^ 2) + θ + N / 2 * e k ^ 2 = θ by ring]
    exact (Real.abs_exp_sub_one_le (h2.trans q1.le)).trans (by linarith)
  have b2 : Tendsto (fun k => 2 * (N * |e k| * (sq B (k + 1))⁻¹ + 2 * N ^ 2 * |e k| ^ 3 * (sq B (k + 1))⁻¹)) atTop (𝓝 0) := by
    simpa using b1.const_mul 2
  have l1 : Tendsto (fun k => wt1 (k + 1) (h k) * Real.exp (N / 2 * e k ^ 2)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) bound b2
  have l2 : Tendsto (fun k => Real.exp (-(N / 2 * e k ^ 2))) atTop (𝓝 (Real.exp (-(N / 2 * appR a y x ^ 2)))) :=
    (Real.continuous_exp.tendsto _).comp ((ht.pow 2).const_mul (N / 2)).neg
  have l3 := l1.mul l2
  rw [one_mul] at l3
  refine l3.congr fun k => ?_
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The local limit theorem. -/
theorem limit [Nonempty B] {a : Fin D → B → ℤ} (zero : ∀ z, ∑ x, app a z x = 0) (inj : ∀ z, app a z = 0 → z = 0)
    {φ : (B → ℝ) → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ v, |φ v| ≤ M) :
    Tendsto (fun k : ℕ => (sq B (k + 1) ^ D)⁻¹ * ∑' z : Fin D → ℤ, Wt a (k + 1) z * φ fun x => ((app a z x : ℤ) : ℝ) / sq B (k + 1)) atTop
      (𝓝 (∫ y : Fin D → ℝ, Real.exp (-(Fintype.card B / 2 * ∑ x, appR a y x ^ 2)) * φ (appR a y))) := by
  obtain ⟨c, c0, hc⟩ := lower inj
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine riemann (c := c / 2) (C := M) (by positivity) (fun k => sq B (k + 1)) (sq_tend B) _ _ ?_ (Eventually.of_forall fun y => ?_)
  · intro k z
    rw [abs_mul, abs_of_nonneg (Wt_nonneg _ _ _), mul_comm]
    refine mul_le_mul (hM _) ((Wt_le zero (by omega) z).trans ?_) (Wt_nonneg _ _ _) M0
    rw [gau]
    apply Real.exp_le_exp.mpr
    have := hc fun j => (z j : ℝ) / sq B (k + 1)
    linarith
  · refine Tendsto.mul ?_ ?_
    · have := tendsto_finsetProd (univ : Finset B) fun x _ => wt1_tend a y x
      rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum] at this
      exact this
    · exact (hφ.tendsto _).comp (tendsto_pi_nhds.mpr fun x => app_tend a (sq_tend B) y x)

end DiagonalWide
