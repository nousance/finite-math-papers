module

public import Review.DiagonalBoundaryProof.Cut
public import Review.DiagonalBoundaryProof.Split
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # The permanent when the spectral norm approaches one -/

set_option autoImplicit false

noncomputable section
namespace DiagonalBoundary
open Finset
open scoped Nat Classical Matrix.Norms.L2Operator

/-! ## Factorials -/

lemma factorial_low {n : ℕ} (hn : 1 ≤ n) : Real.sqrt (2 * Real.pi * n) * Real.exp (-(n : ℝ)) ≤ (n ! : ℝ) / (n : ℝ) ^ n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := Stirling.le_factorial_stirling n
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) this
  rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]; field_simp

lemma factorial_high {n : ℕ} (hn : 1 ≤ n) : (n ! : ℝ) / (n : ℝ) ^ n ≤ Real.exp 1 * Real.sqrt n * Real.exp (-(n : ℝ)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at h
  rw [Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  set n := k + 1
  have s2 : 0 < Real.sqrt 2 := by positivity
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  rw [div_le_iff₀ (by positivity), Real.sqrt_mul (by norm_num), div_pow, ← Real.exp_nat_mul, mul_one] at h
  rw [div_le_iff₀ (by positivity), Real.exp_neg]
  refine h.trans (le_of_eq ?_)
  field_simp

lemma ratio {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    2 * Real.sqrt (s * t / ((s + t : ℕ) : ℝ)) * (((s + t) ! : ℕ) / ((s + t : ℕ) : ℝ) ^ (s + t)) ≤
      ((s ! : ℝ) / (s : ℝ) ^ s) * ((t ! : ℝ) / (t : ℝ) ^ t) := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  have n0 : (0 : ℝ) < ((s + t : ℕ) : ℝ) := by push_cast; positivity
  have h1 := mul_le_mul (factorial_low hs) (factorial_low ht) (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (factorial_high (n := s + t) (by omega))
    (show 0 ≤ 2 * Real.sqrt (s * t / ((s + t : ℕ) : ℝ)) by positivity)
  refine h2.trans (le_trans ?_ h1)
  have e1 : Real.sqrt (s * t / ((s + t : ℕ) : ℝ)) * Real.sqrt ((s + t : ℕ) : ℝ) = Real.sqrt (s * t) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ n0.ne']
  have e2 : Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t) = 2 * Real.pi * Real.sqrt (s * t) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * s * (2 * Real.pi * t) = (2 * Real.pi) ^ 2 * (s * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have e3 : Real.exp (-((s + t : ℕ) : ℝ)) = Real.exp (-(s : ℝ)) * Real.exp (-(t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc _ = 2 * Real.exp 1 * Real.sqrt (s * t) * (Real.exp (-(s : ℝ)) * Real.exp (-(t : ℝ))) := by rw [← e1, e3]; ring
    _ ≤ 2 * Real.pi * Real.sqrt (s * t) * (Real.exp (-(s : ℝ)) * Real.exp (-(t : ℝ))) := by
        have := Real.exp_one_lt_three; have := Real.pi_gt_three
        gcongr; linarith
    _ = _ := by rw [← e2]; ring

variable {n : ℕ}

/-- The permanent. -/
def per (C : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ τ : Equiv.Perm (Fin n), ∏ i, C i (τ i)

/-- The bound for a set of columns. -/
lemma cut_set {C : Matrix (Fin n) (Fin n) ℝ} (C0 : ∀ i j, 0 ≤ C i j) (row : ∀ i, ∑ j, C i j = 1) (col : ∀ j, ∑ i, C i j = 1)
    (S : Finset (Fin n)) (h1 : 1 ≤ #S) (h2 : 1 ≤ #Sᶜ) :
    1 / (18 * Real.sqrt (1 + ∑ i, (∑ j ∈ S, C i j) * (1 - ∑ j ∈ S, C i j))) *
      (((#S) ! : ℝ) / (#S : ℝ) ^ #S) * (((#Sᶜ) ! : ℝ) / (#Sᶜ : ℝ) ^ #Sᶜ) ≤ per C := by
  let e : {j // j ∈ S} ⊕ {j // ¬ j ∈ S} ≃ Fin n := Equiv.sumCompl (fun j => j ∈ S)
  have cA : Fintype.card {j // j ∈ S} = #S := Fintype.card_coe S
  have cB : Fintype.card {j // ¬ j ∈ S} = #Sᶜ := by
    rw [Fintype.card_subtype]; congr 1; ext j; simp
  have : Nonempty {j // j ∈ S} := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty {j // ¬ j ∈ S} := Fintype.card_pos_iff.1 (by omega)
  have h := cut (a := fun i j => C (e i) (e j)) (fun i j => C0 _ _)
    (fun i => by rw [Equiv.sum_comp e (C (e i))]; exact row _) (fun j => by rw [Equiv.sum_comp e fun i => C i (e j)]; exact col _)
  have p : ∀ i, ∑ j : {j // j ∈ S}, C (e i) (e (Sum.inl j)) = ∑ j ∈ S, C (e i) j := fun i => sum_coe_sort S (C (e i))
  simp only [p] at h
  rw [Equiv.sum_comp e fun i => (∑ j ∈ S, C i j) * (1 - ∑ j ∈ S, C i j), cA, cB] at h
  refine h.trans (le_of_eq ?_)
  unfold per
  rw [← Equiv.sum_comp e.permCongr]
  apply sum_congr rfl; intro τ _
  rw [← Equiv.prod_comp e]
  apply prod_congr rfl; intro i _
  simp [Equiv.permCongr_apply]

/-- The constant for a singular vector at r >= 1/2. -/
def con (K : ℝ) : ℝ := 1 / 9 * Real.sqrt (1 / (32 * K * (1 + gap K)))

lemma near_split {C : Matrix (Fin n) (Fin n) ℝ} {K r : ℝ} (hn : 0 < n) (C0 : ∀ i j, 0 ≤ C i j) (CK : ∀ i j, C i j ≤ K / n)
    (K0 : 0 < K) (row : ∀ i, ∑ j, C i j = 1) (col : ∀ j, ∑ i, C i j = 1) {f : Fin n → ℝ} (f0 : ∑ j, f j = 0) (f2 : ∑ j, f j ^ 2 = n)
    (r2 : 1 / 2 ≤ r) (eig : ∀ j, ∑ i, C i j * ∑ k, C i k * f k = r * f j) :
    con K / Real.sqrt (1 - r + 1 / n) ≤ (n : ℝ) ^ n * per C / n ! := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨S, h1, h2, r1, hV⟩ := split hn C0 CK row col f0 f2 r2 eig
  have s0 : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) h1
  have t0 : (0 : ℝ) < #Sᶜ := lt_of_lt_of_le (by positivity) h2
  have s1 : 1 ≤ #S := by exact_mod_cast s0
  have t1 : 1 ≤ #Sᶜ := by exact_mod_cast t0
  have st : #S + #Sᶜ = n := by rw [card_add_card_compl]; simp
  have st' : (#S : ℝ) + #Sᶜ = n := by exact_mod_cast st
  have g0 : 0 ≤ gap K := by unfold gap; positivity
  set V := ∑ i, (∑ j ∈ S, C i j) * (1 - ∑ j ∈ S, C i j) with hVd
  have V0 : 0 ≤ V := by
    apply sum_nonneg; intro i _
    have := sum_add_sum_compl S (C i)
    rw [row] at this
    have := sum_nonneg fun j (_ : j ∈ Sᶜ) => C0 i j
    exact mul_nonneg (sum_nonneg fun j _ => C0 i j) (by linarith)
  have h := cut_set C0 row col S s1 t1
  have q := ratio s1 t1
  rw [st] at q
  have v1 : 0 < Real.sqrt (1 + V) := Real.sqrt_pos.2 (by linarith)
  have nf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have np : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  -- the two estimates together
  have main : 1 / (18 * Real.sqrt (1 + V)) * (2 * Real.sqrt (#S * #Sᶜ / n)) ≤ (n : ℝ) ^ n * per C / n ! := by
    rw [le_div_iff₀ nf]
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ (n : ℝ) ^ n * (1 / (18 * Real.sqrt (1 + V))) by positivity)
    have h' := mul_le_mul_of_nonneg_left h np.le
    refine le_trans (le_of_eq ?_) (this.trans (le_trans (le_of_eq (by ring)) h'))
    field_simp
  refine le_trans ?_ main
  have big : (n : ℝ) / (32 * K) ≤ #S * #Sᶜ / n := by
    rw [le_div_iff₀ n0]
    have a := h1; have b := h2
    set κ := (n : ℝ) / (16 * K) with hκ
    have κ0 : 0 < κ := by positivity
    have e : (n : ℝ) / (32 * K) * n = κ * n / 2 := by rw [hκ]; field_simp; ring
    rw [e]
    rcases le_total (#S : ℝ) (#Sᶜ : ℝ) with c | c
    · nlinarith [mul_le_mul_of_nonneg_right a t0.le]
    · nlinarith [mul_le_mul_of_nonneg_right b s0.le]
  have small : 1 + V ≤ (1 + gap K) * (n * (1 - r + 1 / n)) := by
    have : (n : ℝ) * (1 - r + 1 / n) = n * (1 - r) + 1 := by field_simp
    rw [this]
    nlinarith [mul_nonneg g0 (mul_nonneg n0.le r1), mul_nonneg n0.le r1]
  have x0 : 0 < 1 - r + 1 / (n : ℝ) := by positivity
  have G : 0 < 1 + gap K := by linarith
  have final : Real.sqrt (1 / (32 * K * (1 + gap K))) * Real.sqrt (1 + V) ≤ Real.sqrt (#S * #Sᶜ / n) * Real.sqrt (1 - r + 1 / n) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc _ ≤ 1 / (32 * K * (1 + gap K)) * ((1 + gap K) * (n * (1 - r + 1 / n))) := by gcongr
      _ = n / (32 * K) * (1 - r + 1 / n) := by field_simp
      _ ≤ _ := by gcongr
  have y0 : 0 < Real.sqrt (1 - r + 1 / n) := Real.sqrt_pos.2 x0
  unfold con
  rw [one_div_mul_eq_div, div_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A maximizer of a positive form gives a singular vector. -/
lemma critical {T : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (h : ∀ g : Fin n → ℝ, ∑ i, (∑ j, T i j * g j) ^ 2 ≤ r * ∑ j, g j ^ 2)
    {f : Fin n → ℝ} (e : ∑ i, (∑ j, T i j * f j) ^ 2 = r * ∑ j, f j ^ 2) (g : Fin n → ℝ) :
    ∑ i, (∑ j, T i j * f j) * ∑ j, T i j * g j = r * ∑ j, f j * g j := by
  set b := r * ∑ j, f j * g j - ∑ i, (∑ j, T i j * f j) * ∑ j, T i j * g j with hb
  set Q := r * ∑ j, g j ^ 2 - ∑ i, (∑ j, T i j * g j) ^ 2 with hQ
  have Q0 : 0 ≤ Q := by have := h g; linarith
  have q : ∀ u : ℝ, 0 ≤ 2 * u * b + u ^ 2 * Q := by
    intro u
    have := h fun j => f j + u * g j
    have e1 : ∑ j, (f j + u * g j) ^ 2 = ∑ j, f j ^ 2 + 2 * u * ∑ j, f j * g j + u ^ 2 * ∑ j, g j ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, (∑ j, T i j * (f j + u * g j)) ^ 2 = ∑ i, (∑ j, T i j * f j) ^ 2 +
        2 * u * ∑ i, (∑ j, T i j * f j) * (∑ j, T i j * g j) + u ^ 2 * ∑ i, (∑ j, T i j * g j) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro i _
      have : ∑ j, T i j * (f j + u * g j) = ∑ j, T i j * f j + u * ∑ j, T i j * g j := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [this]; ring
    rw [e1, e2, e] at this
    rw [hb, hQ]; linarith
  have := q (-b / (Q + 1))
  have e3 : 2 * (-b / (Q + 1)) * b + (-b / (Q + 1)) ^ 2 * Q = -(b ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by field_simp; ring
  rw [e3, neg_div, neg_nonneg] at this
  have b0 : b = 0 := by
    by_contra c
    have : 0 < b ^ 2 * (Q + 2) / (Q + 1) ^ 2 := by positivity
    linarith
  linarith

/-- The norm of a matrix is attained. -/
lemma attained (T : Matrix (Fin n) (Fin n) ℝ) (hT : 0 < ‖T‖) :
    (∀ g : Fin n → ℝ, ∑ i, (∑ j, T i j * g j) ^ 2 ≤ ‖T‖ ^ 2 * ∑ j, g j ^ 2) ∧
      ∃ f : Fin n → ℝ, 0 < ∑ j, f j ^ 2 ∧ ∑ i, (∑ j, T i j * f j) ^ 2 = ‖T‖ ^ 2 * ∑ j, f j ^ 2 := by
  let A := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) T
  have nA : ‖T‖ = ‖A‖ := rfl
  have sq : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 = ∑ j, x j ^ 2 := fun x => EuclideanSpace.real_norm_sq_eq x
  have ap : ∀ (x : EuclideanSpace ℝ (Fin n)) i, A x i = ∑ j, T i j * x j := fun x i => rfl
  constructor
  · intro g
    have := A.le_opNorm (WithLp.toLp 2 g)
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [mul_pow, sq, sq] at this
    rw [nA]; exact this
  · obtain ⟨x, hx, mx⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn ⟨0, by simp⟩
      (f := fun x => ‖A x‖) (by fun_prop)
    have hx : ‖x‖ ≤ 1 := by simpa using hx
    have le : ‖A‖ ≤ ‖A x‖ := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
      intro y hy
      exact mx (by simp [hy])
    have le2 := A.le_opNorm x
    have A0 : 0 < ‖A‖ := hT
    have x1 : ‖x‖ = 1 := by
      apply le_antisymm hx
      by_contra c; push Not at c
      nlinarith
    refine ⟨x, ?_, ?_⟩
    · have := sq x; rw [x1] at this; rw [← this]; norm_num
    · have e : ‖A x‖ = ‖A‖ := le_antisymm (by rw [x1, mul_one] at le2; exact le2) le
      have h1 := sq (A x)
      have h2 := sq x
      rw [x1] at h2
      rw [← h2, nA, ← e]
      rw [h1]
      simp only [ap]; ring

/-- The number under the square root is positive. -/
lemma norm_gap (hn : 1 ≤ n) {C : Matrix (Fin n) (Fin n) ℝ} (C0 : ∀ i j, 0 ≤ C i j) (row : ∀ i, ∑ j, C i j = 1)
    (col : ∀ j, ∑ i, C i j = 1) : 0 < 1 - ‖C - Matrix.of fun _ _ => (1 : ℝ) / n‖ ^ 2 + 1 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set T := C - Matrix.of fun _ _ => (1 : ℝ) / n with hT
  have Tij : ∀ i j, T i j = C i j - 1 / n := fun i j => rfl
  have pos : 0 < 1 / (n : ℝ) := by positivity
  suffices ‖T‖ ^ 2 ≤ 1 by linarith
  rcases (norm_nonneg T).eq_or_lt with e | e
  · rw [← e]; norm_num
  obtain ⟨-, f, fp, h⟩ := attained T e
  set μ := (∑ j, f j) / n with hμ
  -- replacing f by f - μ does not change T f
  have Tf : ∀ i, ∑ j, T i j * f j = ∑ j, C i j * (f j - μ) := by
    intro i
    simp only [Tij, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, row, one_mul]
    rw [hμ]; ring
  have one : ∀ i, (∑ j, C i j * (f j - μ)) ^ 2 ≤ ∑ j, C i j * (f j - μ) ^ 2 := by
    intro i
    have := vari_nonneg (f := fun j => f j - μ) (C0 i) (row i)
    unfold vari at this; linarith
  have : ∑ i, (∑ j, T i j * f j) ^ 2 ≤ ∑ j, f j ^ 2 := by
    calc _ ≤ ∑ i, ∑ j, C i j * (f j - μ) ^ 2 := sum_le_sum fun i _ => by rw [Tf]; exact one i
      _ = ∑ j, (f j - μ) ^ 2 := by rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← sum_mul, col, one_mul]
      _ = ∑ j, f j ^ 2 - n * μ ^ 2 := by
          have e1 : ∀ j, (f j - μ) ^ 2 = f j ^ 2 - 2 * μ * f j + μ ^ 2 := fun j => by ring
          simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : ∑ j, f j = n * μ := by rw [hμ]; field_simp
          rw [this]; ring
      _ ≤ _ := by nlinarith [mul_nonneg n0.le (sq_nonneg μ)]
  rw [h] at this
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact this) fp

/-- Lemma B.1. -/
theorem near {K : ℝ} (K0 : 0 < K) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ C : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, 0 ≤ C i j) → (∀ i, ∑ j, C i j = 1) → (∀ j, ∑ i, C i j = 1) → (∀ i j, C i j ≤ K / n) →
    c / Real.sqrt (1 - ‖C - Matrix.of fun _ _ => (1 : ℝ) / n‖ ^ 2 + 1 / n) ≤ (n : ℝ) ^ n * per C / n ! := by
  have g0 : 0 ≤ gap K := by unfold gap; positivity
  have k0 : 0 < con K := by unfold con; positivity
  refine ⟨min (con K) (1 / 2), lt_min k0 (by norm_num), ?_⟩
  intro n hn C C0 row col CK
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set T := C - Matrix.of fun _ _ => (1 : ℝ) / n with hT
  have Tij : ∀ i j, T i j = C i j - 1 / n := fun i j => rfl
  rcases lt_or_ge (‖T‖ ^ 2) (1 / 2) with h | h
  · have vdw := Matching.falikman (a := C) C0 row col
    rw [Fintype.card_fin] at vdw
    have nf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    have one : 1 ≤ (n : ℝ) ^ n * per C / n ! := by
      rw [le_div_iff₀ nf, one_mul]
      rwa [div_le_iff₀ (by positivity), mul_comm] at vdw
    refine le_trans ?_ one
    have : 1 / 2 ≤ Real.sqrt (1 - ‖T‖ ^ 2 + 1 / n) := by
      apply Real.le_sqrt_of_sq_le
      have : 0 < 1 / (n : ℝ) := by positivity
      rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]; linarith
    rw [div_le_one (by linarith)]
    exact (min_le_right _ _).trans this
  · have T0 : 0 < ‖T‖ := by
      rcases (norm_nonneg T).eq_or_lt with e | e
      · rw [← e] at h; norm_num at h
      · exact e
    obtain ⟨a1, f, fp, a2⟩ := attained T T0
    have crit := critical a1 a2
    have Trow : ∀ i, ∑ j, T i j = 0 := by
      intro i; simp only [Tij, sum_sub_distrib, row]; simp [n0.ne']
    have f0 : ∑ j, f j = 0 := by
      have := crit fun _ => 1
      simp only [mul_one, Trow, mul_zero, sum_const_zero] at this
      rcases mul_eq_zero.1 this.symm with e | e
      · rw [e] at h; norm_num at h
      · exact e
    have CT : ∀ i, ∑ k, T i k * f k = ∑ k, C i k * f k := by
      intro i; simp only [Tij, sub_mul, sum_sub_distrib, ← mul_sum, f0, mul_zero, sub_zero]
    have eig : ∀ j, ∑ i, C i j * ∑ k, C i k * f k = ‖T‖ ^ 2 * f j := by
      intro j
      have := crit fun k => if k = j then 1 else 0
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, CT] at this
      rw [← this]
      simp only [Tij, mul_sub, sum_sub_distrib, ← sum_mul]
      have z : ∑ i, ∑ k, C i k * f k = 0 := by
        rw [sum_comm, ← f0]; exact sum_congr rfl fun k _ => by rw [← sum_mul, col, one_mul]
      rw [z, zero_mul, sub_zero]
      exact sum_congr rfl fun i _ => mul_comm _ _
    -- scale f
    set N := ∑ j, f j ^ 2 with hN
    set l := Real.sqrt (n / N) with hl
    have l2 : l ^ 2 = n / N := Real.sq_sqrt (by positivity)
    have := near_split (f := fun j => l * f j) hn C0 CK K0 row col (by rw [← mul_sum, f0, mul_zero])
      (by simp only [mul_pow]; rw [← mul_sum, l2, ← hN]; field_simp) h (by
        intro j
        have : ∀ i, ∑ k, C i k * (l * f k) = l * ∑ k, C i k * f k := by
          intro i; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        simp only [this]
        calc _ = l * ∑ i, C i j * ∑ k, C i k * f k := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
          _ = _ := by rw [eig]; ring)
    refine le_trans ?_ this
    exact div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)

end DiagonalBoundary
