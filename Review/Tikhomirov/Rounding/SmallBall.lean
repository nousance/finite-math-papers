module

public import Review.Tikhomirov.Rounding.Round

@[expose] public section

/-!
# Lemma 5.3, first part: the small-ball bound survives the rounding

Proof of the second property of Lemma 5.3 (TeX 1641-1716). Write `Y_v = ∑ v_i y_i`
and `Ỹ_v(ω) = ∑ v_i ξ_i(ω)`. For a scale `t > 0` the *defect* of the rounding
outcome `ω` is

`defect p y λ t ω = P_b{ |Y_b - λ| > 2t and |Ỹ_b(ω) - λ| ≤ t }`,

the Bernoulli weight of `S(2t) \ S̃(t)` in the paper's notation (TeX 1667-1668).

* `expect_defect_le`: `E defect ≤ 2 n L / t` for `t ≥ √n` (TeX 1666-1682). The
  paper sums over all dyadic shells `2^j t < |Y_v - λ| ≤ 2^{j+1} t`, `j ≥ 1`.
  Here the sum is finite: the finitely many numbers `|Y_v - λ|` are all at most
  `2^{J+1} t` for some `J` (`exists_pow_bound`), every `v` with
  `|Y_v - λ| > 2t` lies in one of the shells `j = 1, …, J` (`exists_shell`),
  and `∑_{j ≤ J} 2^{-j} ≤ 1`.
* `prob_defect_ge_le`: Markov at the scale `t_k = 2^k √n`,
  `P{defect(t_k) ≥ 8 L t_k} ≤ 4^{-k} / 4` (TeX 1698-1709).
* `prob_bad_scales_le`: the union over `k < K` has probability at most `1/3`,
  for every `K`. The paper takes the union over all `k ≥ 0`; since a defect is
  at most `1`, the event is empty for the scales with `8 L t_k > 1`
  (`exists_scale_bound`, `good_of_not_bad`), so a finite union is the same
  event.
* `smallBall_of_good`: outside that event,
  `P_b{|Ỹ_b - λ| ≤ t} ≤ 20 L t` for every `t ≥ √n`: at a dyadic scale the
  bound is `2 L t_k + 8 L t_k = 10 L t_k` (TeX 1711-1716), and a general `t`
  lies between two consecutive dyadic scales.
-/

namespace Tikhomirov.Rounding

open Finset

noncomputable section

/-- `∑_{j<J} 2^{-j} = 2 - 2 · 2^{-J}`. -/
theorem sum_range_half_pow (J : ℕ) :
    ∑ j ∈ range J, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem sum_range_half_pow_le (J : ℕ) : ∑ j ∈ range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [sum_range_half_pow]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := pow_nonneg (by norm_num) J
  linarith

/-- Every `u > 2t` that is at most `2^{J+1} t` lies in a dyadic shell
`(2^{j+1} t, 2^{j+2} t]` with `j < J`. -/
theorem exists_shell {t u : ℝ} (hu : 2 * t < u) :
    ∀ J : ℕ, u ≤ 2 ^ (J + 1) * t → ∃ j < J, 2 ^ (j + 1) * t < u ∧ u ≤ 2 ^ (j + 2) * t := by
  intro J
  induction J with
  | zero =>
    intro h
    rw [zero_add, pow_one] at h
    exact absurd h (not_le.mpr hu)
  | succ J ih =>
    intro h
    rcases le_or_gt u (2 ^ (J + 1) * t) with h1 | h1
    · obtain ⟨j, hj, hj'⟩ := ih h1
      exact ⟨j, Nat.lt_succ_of_lt hj, hj'⟩
    · exact ⟨J, Nat.lt_succ_self J, h1, h⟩

theorem shell_algebra (N L t a : ℝ) (ht : t ≠ 0) (ha : a ≠ 0) :
    N / (2 * a * t) ^ 2 * (L * (4 * a * t)) = N * L / t * (1 / a) := by
  have h1 : (2 * a * t) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero ha) ht)
  rw [div_mul_eq_mul_div, mul_one_div, div_div, div_eq_div_iff h1 (mul_ne_zero ht ha)]
  ring

theorem markov_algebra (N L a s : ℝ) (hL : L ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) (hN : s ^ 2 = N) :
    2 * N * L / (a * s) / (8 * L * (a * s)) = 1 / 4 * (1 / a ^ 2) := by
  subst hN
  have h1 : a * s * (8 * L * (a * s)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hs)
      (mul_ne_zero (mul_ne_zero (by norm_num) hL) (mul_ne_zero ha hs))
  rw [div_div, mul_one_div, div_eq_div_iff h1 (pow_ne_zero 2 ha)]
  ring

variable {n : ℕ}

/-- The defect of the rounding outcome `ω` at the scale `t`: the Bernoulli
weight of the `v ∈ {0,1}^n` with `|∑ v_i y_i - λ| > 2t` and
`|∑ v_i ξ_i - λ| ≤ t` (the set `S(2t) \ S̃(t)` of TeX 1641-1651). -/
def defect (p : ℝ) (y : Fin n → ℝ) (lam t : ℝ) (ω : Fin n → Bool) : ℝ :=
  prob (bernVec p (Fin n)) fun v =>
    2 * t < |bsum y v - lam| ∧ |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t

theorem defect_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) (lam t : ℝ)
    (ω : Fin n → Bool) : 0 ≤ defect p y lam t ω :=
  (isLaw_bernVec hp0 hp1 (Fin n)).prob_nonneg _

theorem defect_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) (lam t : ℝ)
    (ω : Fin n → Bool) : defect p y lam t ω ≤ 1 :=
  (isLaw_bernVec hp0 hp1 (Fin n)).prob_le_one _

/-- The weight given to `v` in the `j`-th dyadic shell: `n / (2^{j+1} t)²` if
`u ≤ 2^{j+2} t` and `0` otherwise. -/
def shellBd (n : ℕ) (t u : ℝ) (j : ℕ) : ℝ :=
  (n : ℝ) / (2 ^ (j + 1) * t) ^ 2 * ind (u ≤ 2 ^ (j + 2) * t)

theorem shellBd_nonneg (n : ℕ) (t u : ℝ) (j : ℕ) : 0 ≤ shellBd n t u j :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (ind_nonneg _)

/-- If `|∑ v_i y_i - λ| > s ≥ 2t` then the rounded sum is within `t` of `λ`
with probability at most `n / s²` (TeX 1646-1649 with `w = s/2`). -/
theorem prob_rnd_near_le (y : Fin n → ℝ) (lam : ℝ) (v : Fin n → Bool) {t s : ℝ} (ht : 0 < t)
    (hs : 2 * t ≤ s) (hu : s < |bsum y v - lam|) :
    prob (rndW y) (fun ω => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
      ≤ (n : ℝ) / s ^ 2 := by
  have hs0 : 0 < s / 2 := by linarith
  refine (prob_mono (isLaw_rndW y).nonneg fun ω hω => ?_).trans
    ((prob_rnd_far_le y v hs0).trans (le_of_eq ?_))
  · have h := abs_sub_le (bsum y v) (bsum (fun i => (rnd y ω i : ℝ)) v) lam
    linarith
  · congr 1
    ring

/-- All the numbers `|∑ v_i y_i - λ|` are at most `2^{J+1} t` for some `J`. -/
theorem exists_pow_bound (y : Fin n → ℝ) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ J : ℕ, ∀ v : Fin n → Bool, |bsum y v - lam| ≤ 2 ^ (J + 1) * t := by
  obtain ⟨J, hJ⟩ :=
    pow_unbounded_of_one_lt ((∑ v : Fin n → Bool, |bsum y v - lam|) / t) one_lt_two
  refine ⟨J, fun v => ?_⟩
  have h1 : |bsum y v - lam| ≤ ∑ v : Fin n → Bool, |bsum y v - lam| :=
    single_le_sum (f := fun v : Fin n → Bool => |bsum y v - lam|)
      (fun v _ => abs_nonneg _) (mem_univ v)
  have h2 : ∑ v : Fin n → Bool, |bsum y v - lam| < 2 ^ J * t := (div_lt_iff₀ ht).mp hJ
  have h3 : (2 : ℝ) ^ (J + 1) * t = 2 * (2 ^ J * t) := by
    rw [pow_succ]
    ring
  have h4 : 0 < (2 : ℝ) ^ J * t := mul_pos (pow_pos two_pos J) ht
  linarith

/-- The expected defect at a scale `t ≥ √n` is at most `2 n L / t`
(TeX 1666-1682). -/
theorem expect_defect_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) {L : ℝ}
    (lam : ℝ)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ t) ≤ L * t)
    {t : ℝ} (ht : 0 < t) (htn : Real.sqrt n ≤ t) :
    expect (rndW y) (defect p y lam t) ≤ 2 * n * L / t := by
  have hβ := (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
  have hL : 0 ≤ L := by
    have h1 := hyp t htn
    have h2 := (isLaw_bernVec hp0 hp1 (Fin n)).prob_nonneg fun v => |bsum y v - lam| ≤ t
    by_contra hc
    have h3 : L * t < 0 := mul_neg_of_neg_of_pos (not_le.mp hc) ht
    linarith
  obtain ⟨J, hJ⟩ := exists_pow_bound y lam ht
  have hpt : ∀ v : Fin n → Bool,
      prob (rndW y) (fun ω =>
          2 * t < |bsum y v - lam| ∧ |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
        ≤ ∑ j ∈ range J, shellBd n t |bsum y v - lam| j := by
    intro v
    by_cases hu : 2 * t < |bsum y v - lam|
    · obtain ⟨j, hj, hj1, hj2⟩ := exists_shell hu J (hJ v)
      have h1j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
      have hs : 2 * t ≤ 2 ^ (j + 1) * t := by
        rw [pow_succ]
        linarith [mul_nonneg (sub_nonneg.mpr h1j) ht.le]
      calc prob (rndW y) (fun ω =>
              2 * t < |bsum y v - lam| ∧ |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
          ≤ prob (rndW y) (fun ω => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t) :=
            prob_mono (isLaw_rndW y).nonneg fun ω h => h.2
        _ ≤ (n : ℝ) / (2 ^ (j + 1) * t) ^ 2 := prob_rnd_near_le y lam v ht hs hj1
        _ = shellBd n t |bsum y v - lam| j := by
            unfold shellBd
            rw [ind_of hj2, mul_one]
        _ ≤ ∑ j ∈ range J, shellBd n t |bsum y v - lam| j :=
            single_le_sum (f := fun j => shellBd n t |bsum y v - lam| j)
              (fun j _ => shellBd_nonneg _ _ _ _) (mem_range.mpr hj)
    · rw [prob_eq_zero _ fun ω h => hu h.1]
      exact sum_nonneg fun j _ => shellBd_nonneg _ _ _ _
  have e : expect (rndW y) (defect p y lam t)
      = ∑ v, bernVec p (Fin n) v * prob (rndW y) (fun ω =>
          2 * t < |bsum y v - lam| ∧ |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t) :=
    expect_prob_comm (rndW y) (bernVec p (Fin n)) fun ω v =>
      2 * t < |bsum y v - lam| ∧ |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t
  rw [e]
  calc ∑ v, bernVec p (Fin n) v * prob (rndW y) (fun ω =>
          2 * t < |bsum y v - lam| ∧ |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
      ≤ ∑ v, bernVec p (Fin n) v * ∑ j ∈ range J, shellBd n t |bsum y v - lam| j :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpt v) (hβ v)
    _ = ∑ j ∈ range J, ∑ v, bernVec p (Fin n) v * shellBd n t |bsum y v - lam| j := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => mul_sum _ _ _
    _ = ∑ j ∈ range J, (n : ℝ) / (2 ^ (j + 1) * t) ^ 2 *
          prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ 2 ^ (j + 2) * t) :=
        sum_congr rfl fun j _ => by
          unfold prob shellBd
          rw [mul_sum]
          exact sum_congr rfl fun v _ => by ring
    _ ≤ ∑ j ∈ range J, (n : ℝ) / (2 ^ (j + 1) * t) ^ 2 * (L * (2 ^ (j + 2) * t)) :=
        sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (hyp _ (htn.trans (le_mul_of_one_le_left ht.le (one_le_pow₀ one_le_two))))
            (div_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
    _ = ∑ j ∈ range J, (n : ℝ) * L / t * (1 / 2 : ℝ) ^ j :=
        sum_congr rfl fun j _ => by
          have e1 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
          have e2 : (2 : ℝ) ^ (j + 2) = 4 * 2 ^ j := by
            rw [pow_add]
            ring
          have e3 : (1 / 2 : ℝ) ^ j = 1 / 2 ^ j := one_div_pow 2 j
          rw [e1, e2, e3]
          exact shell_algebra _ _ _ _ ht.ne' (pow_pos two_pos j).ne'
    _ = (n : ℝ) * L / t * ∑ j ∈ range J, (1 / 2 : ℝ) ^ j := (mul_sum _ _ _).symm
    _ ≤ (n : ℝ) * L / t * 2 :=
        mul_le_mul_of_nonneg_left (sum_range_half_pow_le J)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hL) ht.le)
    _ = 2 * n * L / t := by ring

/-- Markov at the scale `t_k = 2^k √n` (TeX 1698-1709):
`P{defect(t_k) ≥ 8 L t_k} ≤ 4^{-k} / 4`. -/
theorem prob_defect_ge_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (y : Fin n → ℝ)
    {L : ℝ} (hL : 0 < L) (lam : ℝ)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ t) ≤ L * t)
    (k : ℕ) :
    prob (rndW y) (fun ω =>
        8 * L * (2 ^ k * Real.sqrt n) ≤ defect p y lam (2 ^ k * Real.sqrt n) ω)
      ≤ 1 / 4 * (1 / 4 : ℝ) ^ k := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hk : (0 : ℝ) < 2 ^ k := pow_pos two_pos k
  have ht : 0 < 2 ^ k * Real.sqrt n := mul_pos hk hsq
  have htn : Real.sqrt n ≤ 2 ^ k * Real.sqrt n :=
    le_mul_of_one_le_left hsq.le (one_le_pow₀ one_le_two)
  have ha : 0 < 8 * L * (2 ^ k * Real.sqrt n) := mul_pos (mul_pos (by norm_num) hL) ht
  refine (prob_ge_le_expect_div (isLaw_rndW y).nonneg
    (fun ω => defect_nonneg hp0 hp1 y lam _ ω) ha).trans ?_
  refine (div_le_div_of_nonneg_right (expect_defect_le hp0 hp1 y lam hyp ht htn) ha.le).trans
    (le_of_eq ?_)
  have e4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [one_div_pow, ← e4]
  exact markov_algebra _ _ _ _ hL.ne' hk.ne' hsq.ne' (Real.sq_sqrt (Nat.cast_nonneg n))

/-- The union bound over the scales `k < K` (TeX 1698-1709): the probability
that some defect is large is at most `1/3`, uniformly in `K`. -/
theorem prob_bad_scales_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (y : Fin n → ℝ)
    {L : ℝ} (hL : 0 < L) (lam : ℝ)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ t) ≤ L * t)
    (K : ℕ) :
    prob (rndW y) (fun ω => ∃ k ∈ range K,
        8 * L * (2 ^ k * Real.sqrt n) ≤ defect p y lam (2 ^ k * Real.sqrt n) ω)
      ≤ 1 / 3 := by
  refine (prob_exists_le (isLaw_rndW y).nonneg (range K) fun k ω =>
    8 * L * (2 ^ k * Real.sqrt n) ≤ defect p y lam (2 ^ k * Real.sqrt n) ω).trans ?_
  calc ∑ k ∈ range K, prob (rndW y) (fun ω =>
          8 * L * (2 ^ k * Real.sqrt n) ≤ defect p y lam (2 ^ k * Real.sqrt n) ω)
      ≤ ∑ k ∈ range K, 1 / 4 * (1 / 4 : ℝ) ^ k :=
        sum_le_sum fun k _ => prob_defect_ge_le hp0 hp1 hn y hL lam hyp k
    _ = 1 / 4 * ∑ k ∈ range K, (1 / 4 : ℝ) ^ k := (mul_sum _ _ _).symm
    _ ≤ 1 / 4 * (4 / 3) :=
        mul_le_mul_of_nonneg_left (sum_range_quarter_pow_le K) (by norm_num)
    _ = 1 / 3 := by norm_num

/-- Beyond some scale the threshold `8 L t_k` exceeds `1`. -/
theorem exists_scale_bound {L : ℝ} (hL : 0 < L) (hn : 0 < n) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 1 < 8 * L * (2 ^ k * Real.sqrt n) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hc : 0 < 8 * L * Real.sqrt n := mul_pos (mul_pos (by norm_num) hL) hsq
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / (8 * L * Real.sqrt n)) one_lt_two
  refine ⟨K, fun k hk => ?_⟩
  have h1 : 1 / (8 * L * Real.sqrt n) < 2 ^ k :=
    lt_of_lt_of_le hK (pow_le_pow_right₀ one_le_two hk)
  have h2 : 1 < 2 ^ k * (8 * L * Real.sqrt n) := (div_lt_iff₀ hc).mp h1
  have e : 8 * L * (2 ^ k * Real.sqrt n) = 2 ^ k * (8 * L * Real.sqrt n) := by ring
  rw [e]
  exact h2

/-- Outside the finite union of bad scales, every scale is good: a defect is at
most `1`, so the scales `k ≥ K` cannot be bad. -/
theorem good_of_not_bad {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) {L : ℝ} (lam : ℝ)
    {K : ℕ} (hK : ∀ k : ℕ, K ≤ k → 1 < 8 * L * (2 ^ k * Real.sqrt n)) (ω : Fin n → Bool)
    (hω : ¬∃ k ∈ range K,
      8 * L * (2 ^ k * Real.sqrt n) ≤ defect p y lam (2 ^ k * Real.sqrt n) ω) :
    ∀ k : ℕ, defect p y lam (2 ^ k * Real.sqrt n) ω < 8 * L * (2 ^ k * Real.sqrt n) := by
  intro k
  rcases lt_or_ge k K with h | h
  · by_contra hc
    exact hω ⟨k, mem_range.mpr h, not_lt.mp hc⟩
  · exact lt_of_le_of_lt (defect_le_one hp0 hp1 y lam _ ω) (hK k h)

/-- The small ball of the rounded sum is covered by the small ball of the
original sum at twice the radius and the defect (TeX 1692-1697). -/
theorem prob_rnd_le_add_defect {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ)
    (lam t : ℝ) (ω : Fin n → Bool) :
    prob (bernVec p (Fin n)) (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
      ≤ prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ 2 * t) + defect p y lam t ω := by
  have hβ := (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
  refine (prob_mono hβ fun v hv => ?_).trans
    (prob_or_le hβ (fun v => |bsum y v - lam| ≤ 2 * t) fun v =>
      2 * t < |bsum y v - lam| ∧ |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
  by_cases h : |bsum y v - lam| ≤ 2 * t
  · exact Or.inl h
  · exact Or.inr ⟨not_le.mp h, hv⟩

/-- At a good dyadic scale the rounded sum has small-ball probability at most
`10 L t_k` (TeX 1711-1716). -/
theorem smallBall_dyadic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) {L : ℝ}
    (lam : ℝ)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ t) ≤ L * t)
    (ω : Fin n → Bool) (k : ℕ)
    (hω : defect p y lam (2 ^ k * Real.sqrt n) ω < 8 * L * (2 ^ k * Real.sqrt n)) :
    prob (bernVec p (Fin n))
        (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ 2 ^ k * Real.sqrt n)
      ≤ 10 * L * (2 ^ k * Real.sqrt n) := by
  have h1 := prob_rnd_le_add_defect hp0 hp1 y lam (2 ^ k * Real.sqrt n) ω
  have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hs := Real.sqrt_nonneg (n : ℝ)
  have h2 := hyp (2 * (2 ^ k * Real.sqrt n))
    (by linarith [mul_nonneg (sub_nonneg.mpr h1k) hs])
  linarith

/-- On the good event the rounded vector satisfies the small-ball bound with
constant `20` at every `t ≥ √n` (second property of Lemma 5.3). -/
theorem smallBall_of_good {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (y : Fin n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (lam : ℝ)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ t) ≤ L * t)
    (ω : Fin n → Bool)
    (hω : ∀ k : ℕ, defect p y lam (2 ^ k * Real.sqrt n) ω < 8 * L * (2 ^ k * Real.sqrt n)) :
    ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
        ≤ 20 * L * t := by
  have hβ := (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have key : ∀ m : ℕ, ∀ t : ℝ, Real.sqrt n ≤ t → t ≤ 2 ^ m * Real.sqrt n →
      prob (bernVec p (Fin n)) (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
        ≤ 20 * L * t := by
    intro m
    induction m with
    | zero =>
      intro t ht1 ht2
      rw [pow_zero, one_mul] at ht2
      have e : (2 : ℝ) ^ 0 * Real.sqrt n = t := by
        rw [pow_zero, one_mul]
        exact le_antisymm ht1 ht2
      have h := smallBall_dyadic hp0 hp1 y lam hyp ω 0 (hω 0)
      rw [e] at h
      have h0 : 0 ≤ L * t := mul_nonneg hL (hsq.le.trans ht1)
      linarith
    | succ m ih =>
      intro t ht1 ht2
      rcases le_or_gt t (2 ^ m * Real.sqrt n) with h1 | h1
      · exact ih t ht1 h1
      · have h := smallBall_dyadic hp0 hp1 y lam hyp ω (m + 1) (hω (m + 1))
        have hmono : prob (bernVec p (Fin n))
              (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
            ≤ prob (bernVec p (Fin n))
              (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ 2 ^ (m + 1) * Real.sqrt n) :=
          prob_mono hβ fun v hv => hv.trans ht2
        have e : (2 : ℝ) ^ (m + 1) * Real.sqrt n = 2 * (2 ^ m * Real.sqrt n) := by
          rw [pow_succ]
          ring
        have h3 : L * (2 ^ m * Real.sqrt n) ≤ L * t := mul_le_mul_of_nonneg_left h1.le hL
        have h4 : 10 * L * (2 ^ (m + 1) * Real.sqrt n) = 20 * (L * (2 ^ m * Real.sqrt n)) := by
          rw [e]
          ring
        linarith
  intro t ht
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / Real.sqrt n) one_lt_two
  exact key m t ht ((div_lt_iff₀ hsq).mp hm).le

end

end Tikhomirov.Rounding
