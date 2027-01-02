module

public import Review.BallsBalanceProof.Gauss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! The characteristic function of a uniform letter from a finite list. -/

noncomputable section
namespace BallsBalance
open Finset MeasureTheory Matrix
open scoped Real

variable {r : ℕ}

def dotp (θ : Fin r → ℝ) (x : Fin r → ℕ) : ℝ := ∑ a, θ a * x a

@[fun_prop] theorem dotp_cont (x : Fin r → ℕ) : Continuous fun θ : Fin r → ℝ => dotp θ x := by
  unfold dotp; fun_prop

def phi (L : Finset (Fin r → ℕ)) (θ : Fin r → ℝ) : ℂ := (∑ x ∈ L, Complex.exp (dotp θ x * Complex.I)) / #L

@[fun_prop] theorem phi_cont (L : Finset (Fin r → ℕ)) : Continuous (phi L) := by
  unfold phi; fun_prop

/-- Half the variance of the letter in the direction θ, doubled over pairs. -/
def q (L : Finset (Fin r → ℕ)) (θ : Fin r → ℝ) : ℝ :=
  (∑ x ∈ L, ∑ y ∈ L, (dotp θ x - dotp θ y) ^ 2) / (2 * (#L : ℝ) ^ 2)

@[fun_prop] theorem q_cont (L : Finset (Fin r → ℕ)) : Continuous (q L) := by unfold q; fun_prop

theorem q_nonneg (L : Finset (Fin r → ℕ)) (θ : Fin r → ℝ) : 0 ≤ q L θ := by
  unfold q; exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem phi_sq (L : Finset (Fin r → ℕ)) (θ : Fin r → ℝ) :
    ‖phi L θ‖ ^ 2 = (∑ x ∈ L, ∑ y ∈ L, Real.cos (dotp θ x - dotp θ y)) / (#L : ℝ) ^ 2 := by
  unfold phi
  rw [norm_div, div_pow, Complex.norm_natCast, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  congr 1
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => (Real.cos_sub _ _).symm

theorem phi_le_one (L : Finset (Fin r → ℕ)) (θ : Fin r → ℝ) : ‖phi L θ‖ ≤ 1 := by
  unfold phi
  rw [norm_div, Complex.norm_natCast]
  refine div_le_one_of_le₀ ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp [Complex.norm_exp_ofReal_mul_I]

/-- What is used about the alphabet. -/
structure Good (L : Finset (Fin r → ℕ)) : Prop where
  zero : 0 ∈ L
  unit : ∀ a, Pi.single a 1 ∈ L

theorem dotp_zero (θ : Fin r → ℝ) : dotp θ 0 = 0 := by simp [dotp]
theorem dotp_single (θ : Fin r → ℝ) (a : Fin r) : dotp θ (Pi.single a 1) = θ a := by
  unfold dotp; rw [sum_eq_single a] <;> simp +contextual [Pi.single_apply]

variable {L : Finset (Fin r → ℕ)}

theorem Good.card_pos (h : Good L) : 0 < (#L : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, h.zero⟩

/-- The pairs with zero alone bound a double sum from below. -/
theorem Good.pairs (h : Good L) (g : ℝ → ℝ) (g0 : ∀ u, 0 ≤ g u) (θ : Fin r → ℝ) :
    ∑ a, g (θ a) ≤ ∑ x ∈ L, ∑ y ∈ L, g (dotp θ x - dotp θ y) := by
  have inj : Function.Injective (fun a : Fin r => (Pi.single a 1 : Fin r → ℕ)) := by
    intro a b e; by_contra ne
    have := congrFun e a; simp [Pi.single_apply, ne] at this
  calc ∑ a, g (θ a) = ∑ x ∈ univ.map ⟨_, inj⟩, g (dotp θ x) := by
        rw [sum_map]; exact sum_congr rfl fun a _ => by rw [Function.Embedding.coeFn_mk, dotp_single]
    _ ≤ ∑ x ∈ L, g (dotp θ x) := sum_le_sum_of_subset_of_nonneg
        (fun x hx => by obtain ⟨a, -, rfl⟩ := mem_map.mp hx; exact h.unit a) (fun _ _ _ => g0 _)
    _ ≤ _ := sum_le_sum fun x _ => by
        have := single_le_sum (f := fun y => g (dotp θ x - dotp θ y)) (fun y _ => g0 _) h.zero
        simpa [dotp_zero] using this

theorem Good.phi_upper (h : Good L) {θ : Fin r → ℝ} (hθ : θ ∈ cube r) :
    ‖phi L θ‖ ≤ Real.exp (-(1 / (π ^ 2 * (#L : ℝ) ^ 2) * nrm θ)) := by
  have m0 := h.card_pos
  have key : ‖phi L θ‖ ^ 2 ≤ 1 - 2 / (π ^ 2 * (#L : ℝ) ^ 2) * nrm θ := by
    rw [phi_sq]
    have p := h.pairs (fun u => 1 - Real.cos u) (fun u => by linarith [Real.cos_le_one u]) θ
    have low : 2 / π ^ 2 * nrm θ ≤ ∑ a, (1 - Real.cos (θ a)) := by
      unfold nrm; rw [mul_sum]
      exact sum_le_sum fun a _ => by linarith [Real.cos_le_one_sub_mul_cos_sq (cube_mem hθ a)]
    have e : ∑ x ∈ L, ∑ y ∈ L, (1 - Real.cos (dotp θ x - dotp θ y)) =
        (#L : ℝ) ^ 2 - ∑ x ∈ L, ∑ y ∈ L, Real.cos (dotp θ x - dotp θ y) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
    rw [e] at p
    rw [div_le_iff₀ (by positivity)]
    have : (1 - 2 / (π ^ 2 * (#L : ℝ) ^ 2) * nrm θ) * (#L : ℝ) ^ 2 = (#L : ℝ) ^ 2 - 2 / π ^ 2 * nrm θ := by
      field_simp
    rw [this]; linarith
  have k2 := Real.add_one_le_exp (-(2 / (π ^ 2 * (#L : ℝ) ^ 2) * nrm θ))
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [← Real.exp_nat_mul]
  refine key.trans ?_
  have : ((2 : ℕ) : ℝ) * -(1 / (π ^ 2 * (#L : ℝ) ^ 2) * nrm θ) = -(2 / (π ^ 2 * (#L : ℝ) ^ 2) * nrm θ) := by
    push_cast; ring
  rw [this]; linarith

theorem Good.q_lower (h : Good L) (θ : Fin r → ℝ) : 1 / (2 * (#L : ℝ) ^ 2) * nrm θ ≤ q L θ := by
  have m0 := h.card_pos
  have p := h.pairs (fun u => u ^ 2) (fun u => sq_nonneg _) θ
  unfold q
  rw [one_div_mul_eq_div]
  gcongr; exact p

/-- The size of the letters. -/
def size (L : Finset (Fin r → ℕ)) : ℝ := ∑ x ∈ L, ∑ a, (x a : ℝ) ^ 2

theorem size_nonneg (L : Finset (Fin r → ℕ)) : 0 ≤ size L := by unfold size; positivity

theorem dotp_sq {x : Fin r → ℕ} (hx : x ∈ L) (θ : Fin r → ℝ) : dotp θ x ^ 2 ≤ size L * nrm θ := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ θ (fun a => (x a : ℝ))
  have h2 : ∑ a, (x a : ℝ) ^ 2 ≤ size L :=
    single_le_sum (f := fun x : Fin r → ℕ => ∑ a, (x a : ℝ) ^ 2) (fun _ _ => by positivity) hx
  calc _ ≤ nrm θ * ∑ a, (x a : ℝ) ^ 2 := h1
    _ ≤ nrm θ * size L := mul_le_mul_of_nonneg_left h2 (nrm_nonneg _)
    _ = _ := mul_comm _ _

theorem diff_sq {x y : Fin r → ℕ} (hx : x ∈ L) (hy : y ∈ L) (θ : Fin r → ℝ) :
    (dotp θ x - dotp θ y) ^ 2 ≤ 4 * size L * nrm θ := by
  have h1 := dotp_sq hx θ; have h2 := dotp_sq hy θ
  nlinarith [sq_nonneg (dotp θ x + dotp θ y)]

theorem Good.avg (h : Good L) {g : (Fin r → ℕ) → (Fin r → ℕ) → ℝ} {M : ℝ}
    (b : ∀ x ∈ L, ∀ y ∈ L, g x y ≤ M) : (∑ x ∈ L, ∑ y ∈ L, g x y) / (#L : ℝ) ^ 2 ≤ M := by
  have m0 := h.card_pos
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ x ∈ L, ∑ y ∈ L, M := sum_le_sum fun x hx => sum_le_sum fun y hy => b x hx y hy
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem Good.q_upper (h : Good L) (θ : Fin r → ℝ) : q L θ ≤ 2 * size L * nrm θ := by
  have := h.avg (g := fun x y => (dotp θ x - dotp θ y) ^ 2) fun x hx y hy => diff_sq hx hy θ
  have e : q L θ = (∑ x ∈ L, ∑ y ∈ L, (dotp θ x - dotp θ y) ^ 2) / (#L : ℝ) ^ 2 / 2 := by
    unfold q; rw [div_div]; ring
  rw [e]; linarith

theorem Good.phi_lower (h : Good L) (θ : Fin r → ℝ) : 1 - q L θ ≤ ‖phi L θ‖ ^ 2 := by
  have m0 := h.card_pos
  have := h.avg (g := fun x y => 1 - (dotp θ x - dotp θ y) ^ 2 / 2 - Real.cos (dotp θ x - dotp θ y)) (M := 0)
    fun x _ y _ => by linarith [Real.one_sub_sq_div_two_le_cos (x := dotp θ x - dotp θ y)]
  have e : (∑ x ∈ L, ∑ y ∈ L, (1 - (dotp θ x - dotp θ y) ^ 2 / 2 - Real.cos (dotp θ x - dotp θ y))) / (#L : ℝ) ^ 2 =
      1 - q L θ - ‖phi L θ‖ ^ 2 := by
    rw [phi_sq]; unfold q
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div]
    field_simp
  rw [e] at this; linarith

theorem cos_upper (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 := by
  by_cases h : |x| ≤ 1
  · have := (abs_le.mp (Real.cos_bound h)).2
    have e : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [e] at this
    nlinarith [show 0 ≤ x ^ 4 by positivity]
  · have : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [not_le.mp h]
    nlinarith [Real.cos_le_one x, sq_nonneg (x ^ 2)]

theorem Good.phi_quart (h : Good L) (θ : Fin r → ℝ) : ‖phi L θ‖ ^ 2 ≤ 1 - q L θ + 16 * size L ^ 2 * nrm θ ^ 2 := by
  have m0 := h.card_pos
  have := h.avg (g := fun x y => Real.cos (dotp θ x - dotp θ y) - 1 + (dotp θ x - dotp θ y) ^ 2 / 2)
    (M := 16 * size L ^ 2 * nrm θ ^ 2) fun x hx y hy => by
      have h1 := cos_upper (dotp θ x - dotp θ y)
      have h2 := pow_le_pow_left₀ (sq_nonneg _) (diff_sq hx hy θ) 2
      nlinarith
  have e : (∑ x ∈ L, ∑ y ∈ L, (Real.cos (dotp θ x - dotp θ y) - 1 + (dotp θ x - dotp θ y) ^ 2 / 2)) / (#L : ℝ) ^ 2 =
      ‖phi L θ‖ ^ 2 - 1 + q L θ := by
    rw [phi_sq]; unfold q
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div]
    field_simp
  rw [e] at this; linarith

theorem one_sub_phi (L : Finset (Fin r → ℕ)) (θ : Fin r → ℝ) : 1 - ‖phi L θ‖ ≤ 1 - ‖phi L θ‖ ^ 2 := by
  nlinarith [phi_le_one L θ, norm_nonneg (phi L θ)]

/-- On the cube the modulus is close to the Gaussian. -/
theorem Good.near (h : Good L) : ∃ C, 0 ≤ C ∧ ∀ θ ∈ cube r, |‖phi L θ‖ - Real.exp (-(q L θ / 2))| ≤ C * nrm θ ^ 2 := by
  set K := 16 * size L ^ 2 + (2 * size L) ^ 2 with hK
  refine ⟨Real.exp (size L * (r * π ^ 2)) * K, by positivity, fun θ hθ => ?_⟩
  set f := ‖phi L θ‖
  set g := Real.exp (-(q L θ / 2)) with hg
  have g0 : 0 < g := Real.exp_pos _
  have q0 := q_nonneg L θ
  have g2 : g ^ 2 = Real.exp (-q L θ) := by rw [hg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have q2 : q L θ ^ 2 ≤ (2 * size L) ^ 2 * nrm θ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ q0 (h.q_upper θ) 2
  have e1 : 1 - q L θ ≤ g ^ 2 := by rw [g2]; linarith [Real.add_one_le_exp (-q L θ)]
  have e2 : g ^ 2 ≤ 1 - q L θ + q L θ ^ 2 := by
    rw [g2, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by nlinarith [sq_nonneg (q L θ - 1)])]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (q L θ - 1)])]
    nlinarith [pow_nonneg q0 3]
  have sq : |f ^ 2 - g ^ 2| ≤ K * nrm θ ^ 2 := by
    have := h.phi_lower θ; have := h.phi_quart θ
    have n0 : 0 ≤ size L ^ 2 * nrm θ ^ 2 := by positivity
    rw [abs_le]; constructor <;> rw [hK] <;> nlinarith
  have low : Real.exp (-(size L * (r * π ^ 2))) ≤ g := by
    rw [hg, Real.exp_le_exp]
    have := h.q_upper θ
    have := mul_le_mul_of_nonneg_left (cube_nrm hθ) (size_nonneg L)
    linarith
  have f0 : 0 ≤ f := norm_nonneg _
  have m : |f - g| * g ≤ K * nrm θ ^ 2 := by
    refine le_trans ?_ sq
    rw [show f ^ 2 - g ^ 2 = (f - g) * (f + g) by ring, abs_mul, abs_of_pos (by linarith : 0 < f + g)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have fin : |f - g| * Real.exp (-(size L * (r * π ^ 2))) ≤ K * nrm θ ^ 2 :=
    (mul_le_mul_of_nonneg_left low (abs_nonneg _)).trans m
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at fin
  linarith

end BallsBalance
