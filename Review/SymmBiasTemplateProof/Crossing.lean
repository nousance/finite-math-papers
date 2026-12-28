module

public import Review.SymmBiasTemplateProof.Optimum

@[expose] public section

/-! # Where the two templates change order -/

noncomputable section
namespace FiniteMath.SymmBias

/-- The constant `c_p` in terms of `L` and `D`. -/
def shift (L D : ℝ) : ℝ := 2*((3/5:ℝ)^(3/2:ℝ) - 1/5*√(8/5))*√(D/L)

theorem sqrt_lip {x y : ℝ} (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) : |√x - √y| ≤ |x-y| := by
  have h1 : 1/2 ≤ √x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h2 : 1/2 ≤ √y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have e : x - y = (√x - √y)*(√x + √y) := by
    have a := Real.sq_sqrt (by linarith : 0 ≤ x)
    have b := Real.sq_sqrt (by linarith : 0 ≤ y)
    linear_combination b - a
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √x + √y)]
  nlinarith [abs_nonneg (√x - √y)]

theorem prod_lip {a x a' x' : ℝ} (hx : 1/4 ≤ x) (hx' : 1/4 ≤ x') (x1 : x ≤ 1) (ha : |a'| ≤ 1) :
    |a*√x - a'*√x'| ≤ |a-a'| + |x-x'| := by
  have s : √x ≤ 1 := Real.sqrt_le_one.2 x1
  have s0 := Real.sqrt_nonneg x
  have l := sqrt_lip hx hx'
  have e : a*√x - a'*√x' = (a-a')*√x + a'*(√x-√x') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg s0]
  nlinarith [abs_nonneg (a-a'), abs_nonneg (√x-√x'), abs_nonneg a']

/-- The two square-root terms, compared at density `ρ` and at `4/5`. -/
theorem slope_shift {L D : ℝ} (hL : 0 < L) (hD : 0 < D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 3/5 ≤ ρ → ρ ≤ 1 →
    |((1-ρ)*√(2*L*ρ*D) - (1-ρ/2)*√(1-ρ/2)*√(L*D)) + L/2*shift L D| ≤ C*|ρ-4/5| := by
  refine ⟨2*√(2*(L*D)) + √(L*D), by positivity, fun ρ h1 h2 => ?_⟩
  have e1 : √(2*L*ρ*D) = √(2*(L*D))*√ρ := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have e2 : L*√(D/L) = √(L*D) := by
    have : L*√(D/L) = √(L^2*(D/L)) := by
      rw [Real.sqrt_mul (show 0 ≤ L^2 by positivity), Real.sqrt_sq hL.le]
    rw [this]; congr 1; field_simp
  have e3 : (3/5:ℝ)^(3/2:ℝ) = 3/5*√(3/5) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have e4 : √(2*(L*D))*√(4/5) = √(8/5)*√(L*D) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
  have e5 : L/2*shift L D = 3/5*√(3/5)*√(L*D) - 1/5*(√(2*(L*D))*√(4/5)) := by
    unfold shift; rw [e3, e4, ← e2]; ring
  rw [e5, e1]
  have l1 := prod_lip (a := 1-ρ) (a' := 1/5) (x := ρ) (x' := 4/5) (by linarith) (by norm_num) h2
    (by rw [abs_of_pos] <;> norm_num)
  have l2 := prod_lip (a := 1-ρ/2) (a' := 3/5) (x := 1-ρ/2) (x' := 3/5) (by linarith) (by norm_num)
    (by linarith) (by rw [abs_of_pos] <;> norm_num)
  have n1 : |1-ρ-1/5| = |ρ-4/5| := by rw [abs_sub_comm ρ]; congr 1; ring
  have n2 : |1-ρ/2-3/5| = |ρ-4/5|/2 := by
    rw [abs_sub_comm ρ, show 1-ρ/2-3/5 = (4/5-ρ)/2 by ring, abs_div]; norm_num
  rw [n1] at l1
  rw [n2] at l2
  have e : (1-ρ)*(√(2*(L*D))*√ρ) - (1-ρ/2)*√(1-ρ/2)*√(L*D) +
      (3/5*√(3/5)*√(L*D) - 1/5*(√(2*(L*D))*√(4/5))) =
      √(2*(L*D))*((1-ρ)*√ρ - 1/5*√(4/5)) - √(L*D)*((1-ρ/2)*√(1-ρ/2) - 3/5*√(3/5)) := by ring
  rw [e]
  have s1 := Real.sqrt_nonneg (2*(L*D))
  have s2 := Real.sqrt_nonneg (L*D)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg s1, abs_of_nonneg s2]
  have m1 := mul_le_mul_of_nonneg_left l1 s1
  have m2 := mul_le_mul_of_nonneg_left l2 s2
  linarith

/-- The difference of the two optimised costs at `t = 4n/5 - u √n`. -/
theorem difference {L D : ℝ} (hL : 0 < L) (hD : 0 < D) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (n t : ℕ) (u I J : ℝ), 1 ≤ n → |(t:ℝ)/n-4/5| ≤ 1/5 → (t:ℝ) = 4*n/5 - u*√n →
      IsMin (twCost L D n t) t I → IsMin (indCost L D n t) t J →
      |I - J - L/2*(n*√n)*(u - shift L D)| ≤ K*(1+u^2)*n := by
  obtain ⟨K₁, k1, h1⟩ := tw_optimum hL hD
  obtain ⟨K₂, k2, h2⟩ := ind_optimum hL hD
  obtain ⟨C, hC, h3⟩ := slope_shift hL hD
  refine ⟨K₁+K₂+C+5*L/8+1, by linarith, fun n t u I J hn hρ ht hI hJ => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 n0
  have ss : √(n:ℝ)*√n = n := Real.mul_self_sqrt n0.le
  obtain ⟨r1, r2⟩ := abs_le.1 hρ
  have r1' : 3/5*(n:ℝ) ≤ t := by rw [← le_div_iff₀ n0]; linarith
  have r2' : (t:ℝ) ≤ n := by rw [← div_le_one n0]; linarith
  have t1 : 1 ≤ t := by
    have : (0:ℝ) < t := by linarith
    exact_mod_cast this
  have tn : t ≤ n := by exact_mod_cast r2'
  have nt : n ≤ 2*t := by
    have : (n:ℝ) ≤ 2*t := by linarith
    exact_mod_cast this
  have a := h1 n t I t1 tn nt hI
  have b := h2 n t J t1 tn nt hJ
  have c := h3 ((t:ℝ)/n) (by linarith) (by linarith)
  have hu : |(t:ℝ)/n-4/5| * (n*√n) = (|u|)*n := by
    have : (t:ℝ)/n-4/5 = -(u*√n)/n := by rw [ht]; field_simp; ring
    rw [this, abs_div, abs_neg, abs_mul, abs_of_pos s0, abs_of_pos n0]
    field_simp
    rw [sq, ss]
  set X := (1-(t:ℝ)/n)*√(2*L*(t/n)*D) with hX
  set Y := (1-(t:ℝ)/n/2)*√(1-(t:ℝ)/n/2)*√(L*D) with hY
  have c' : |(X - Y + L/2*shift L D)*(n*√n)| ≤ C*((|u|)*n) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ)*√n)]
    refine (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (n:ℝ)*√n)).trans (le_of_eq ?_)
    rw [mul_assoc, hu]
  have quad : L*(n*(n-1)/2 - (t:ℝ)^2/2) - L*(n*(n-1)/2 - (n*t/2 - (t:ℝ)^2/8)) =
      L/2*(n*√n)*u - 5*L/8*(u^2*n) := by
    rw [ht]
    linear_combination (-(5*L/8)*u^2)*ss
  have hu2 : |u| ≤ 1+u^2 := by nlinarith [sq_abs u, sq_nonneg (|u|-1), abs_nonneg u]
  have e : I - J - L/2*(n*√n)*(u - shift L D) =
      (I - (L*(n*(n-1)/2 - (t:ℝ)^2/2) + n*√n*X)) - (J - (L*(n*(n-1)/2 - (n*t/2 - (t:ℝ)^2/8)) + n*√n*Y))
        + (X - Y + L/2*shift L D)*(n*√n) - 5*L/8*(u^2*n) := by
    linear_combination quad
  rw [e]
  have q0 : 0 ≤ 5*L/8*(u^2*n) := by positivity
  have q1 : 5*L/8*(u^2*n) ≤ 5*L/8*((1+u^2)*n) := by gcongr; linarith
  have q2 : C*((|u|)*n) ≤ C*((1+u^2)*n) := by gcongr
  have q3 : (n:ℝ) ≤ (1+u^2)*n := by nlinarith [sq_nonneg u]
  have q4 : K₁*n ≤ K₁*((1+u^2)*n) := by gcongr
  have q5 : K₂*n ≤ K₂*((1+u^2)*n) := by gcongr
  have q6 : 0 ≤ (1+u^2)*(n:ℝ) := by positivity
  have q7 : (K₁+K₂+C+5*L/8+1)*(1+u^2)*n = K₁*((1+u^2)*n) + K₂*((1+u^2)*n) + C*((1+u^2)*n)
      + 5*L/8*((1+u^2)*n) + (1+u^2)*n := by ring
  rw [q7]
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨b1, b2⟩ := abs_le.1 b
  obtain ⟨c1, c2⟩ := abs_le.1 c'
  rw [abs_le]
  constructor <;> linarith

/-- For bounded `u` the error is a multiple of `n`. -/
theorem bounded_shift {L D : ℝ} (hL : 0 < L) (hD : 0 < D) (U : ℝ) : ∃ K : ℝ, ∃ n₀ : ℕ,
    ∀ (n t : ℕ) (u I J : ℝ), n₀ ≤ n → |u| ≤ U → (t:ℝ) = 4*n/5 - u*√n →
      IsMin (twCost L D n t) t I → IsMin (indCost L D n t) t J →
      |I - J - L/2*(n*√n)*(u - shift L D)| ≤ K*n := by
  obtain ⟨K, hK, h⟩ := difference hL hD
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((5*U)^2)
  refine ⟨K*(1+U^2), n₀+1, fun n t u I J hn hu ht hI hJ => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have U0 : 0 ≤ U := (abs_nonneg u).trans hu
  have hs : 5*U ≤ √(n:ℝ) := by
    refine Real.le_sqrt_of_sq_le (hn₀.le.trans ?_)
    exact_mod_cast (by omega : n₀ ≤ n)
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 n0
  have ss : √(n:ℝ)*√n = n := Real.mul_self_sqrt n0.le
  have hd : |(t:ℝ)/n-4/5| ≤ 1/5 := by
    have : (t:ℝ)/n-4/5 = -(u*√n)/n := by rw [ht]; field_simp; ring
    rw [this, abs_div, abs_neg, abs_mul, abs_of_pos s0, abs_of_pos n0, div_le_iff₀ n0]
    nlinarith
  refine (h n t u I J (by omega) hd ht hI hJ).trans ?_
  have : u^2 ≤ U^2 := sq_le_sq' (by linarith [neg_abs_le u]) ((le_abs_self u).trans hu)
  gcongr

/-- The two costs change order only within a bounded distance of `4n/5 - c_p √n`. -/
theorem one_crossing {L D : ℝ} (hL : 0 < L) (hD : 0 < D) : ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∃ n₀ : ℕ,
    ∀ (n t : ℕ) (I J : ℝ), n₀ ≤ n → |(t:ℝ)/n-4/5| ≤ δ →
      IsMin (twCost L D n t) t I → IsMin (indCost L D n t) t J →
      ((t:ℝ) < 4*n/5 - shift L D*√n - K → J < I) ∧ (4*n/5 - shift L D*√n + K < t → I < J) := by
  obtain ⟨K, hK, h⟩ := difference hL hD
  set c := shift L D
  let δ := min (1/5) (L/(16*K))
  have d0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have d1 : δ ≤ 1/5 := min_le_left _ _
  have d2 : 16*K*δ ≤ L := by
    have : δ ≤ L/(16*K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  let K₁ := 4*K*(1+2*c^2)/L + 1
  have hK₁ : L/4*K₁ = K*(1+2*c^2) + L/4 := by simp only [K₁]; field_simp
  have K₁0 : 0 < K₁ := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((|c|/δ)^2)
  refine ⟨δ, d0, K₁, n₀+1, fun n t I J hn hρ hI hJ => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 n0
  have ss : √(n:ℝ)*√n = n := Real.mul_self_sqrt n0.le
  have hs : |c| ≤ δ*√(n:ℝ) := by
    have : |c|/δ ≤ √(n:ℝ) := by
      refine Real.le_sqrt_of_sq_le (hn₀.le.trans ?_)
      exact_mod_cast (by omega : n₀ ≤ n)
    rwa [div_le_iff₀ d0, mul_comm] at this
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (4*n/5 - t)/√n := ⟨_, rfl⟩
  have ut : (t:ℝ) = 4*n/5 - u*√n := by rw [hu]; field_simp; ring
  have main := h n t u I J (by omega) (hρ.trans d1) ut hI hJ
  have ub : |u| ≤ δ*√n := by
    have : (|u|)*√n = (|(t:ℝ)/n-4/5|)*n := by
      have e : (t:ℝ)/n-4/5 = -(u*√n)/n := by rw [ut]; field_simp; ring
      rw [e, abs_div, abs_neg, abs_mul, abs_of_pos s0, abs_of_pos n0]; field_simp
    have h2 : (|u|)*√n ≤ δ*√n*√n := by
      rw [this, mul_assoc, ss]; exact mul_le_mul_of_nonneg_right hρ n0.le
    exact le_of_mul_le_mul_right h2 s0
  have vb : |u-c| ≤ 2*δ*√n := by
    have := abs_sub u c
    linarith
  have err : ∀ v : ℝ, v = |u-c| → K₁ ≤ v*√n → K*(1+u^2)*n < L/2*(n*√n)*v := by
    intro v hv hv1
    have v0 : 0 ≤ v := hv ▸ abs_nonneg _
    have u2 : u^2 ≤ 2*v^2 + 2*c^2 := by
      rw [hv, sq_abs]; nlinarith [sq_nonneg (u-2*c)]
    have a1 : K*(1+u^2)*n ≤ K*(1+2*c^2)*n + 2*K*v^2*n := by
      have : K*(1+u^2) ≤ K*(1+2*c^2) + 2*K*v^2 := by nlinarith
      nlinarith
    have a2 : 2*K*v^2*n ≤ L/4*(n*√n)*v := by
      have : 2*K*v ≤ L/4*√n := by
        have e1 : 2*K*v ≤ 2*K*(2*δ*√n) := mul_le_mul_of_nonneg_left (hv ▸ vb) (by positivity)
        have e2 : 2*K*(2*δ*√n) = 16*K*δ/4*√n := by ring
        rw [e2] at e1
        exact e1.trans (mul_le_mul_of_nonneg_right (by linarith) s0.le)
      calc 2*K*v^2*n = (2*K*v)*(v*n) := by ring
        _ ≤ (L/4*√n)*(v*n) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have a3 : K*(1+2*c^2)*n < L/4*(n*√n)*v := by
      calc K*(1+2*c^2)*n < (L/4*K₁)*n := by rw [hK₁]; nlinarith
        _ ≤ (L/4*(v*√n))*n := by gcongr
        _ = _ := by ring
    linarith
  obtain ⟨m1, m2⟩ := abs_le.1 main
  constructor
  · intro hlt
    have pos : K₁ < (u-c)*√n := by rw [ut] at hlt; linarith
    have p : 0 < u-c := pos_of_mul_pos_left (K₁0.trans pos) s0.le
    have := err (u-c) (abs_of_pos p).symm pos.le
    linarith
  · intro hlt
    have pos : K₁ < (c-u)*√n := by rw [ut] at hlt; linarith
    have p : 0 < c-u := pos_of_mul_pos_left (K₁0.trans pos) s0.le
    have := err (c-u) (by rw [abs_sub_comm, abs_of_pos p]) pos.le
    have e : L/2*(n*√n)*(u-c) = -(L/2*(n*√n)*(c-u)) := by ring
    linarith

end FiniteMath.SymmBias
