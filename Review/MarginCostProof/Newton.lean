module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Independent bits hit their mean at least as often as equal bits

The coefficients of a product of linear factors, divided by binomial
coefficients, are log-concave. Hence a sum of independent bits with integer mean k
equals k with probability at least that of the binomial law with the same mean. -/

noncomputable section
namespace MarginCost
open Finset Polynomial

/-- The generating polynomial of a sum of independent bits. -/
def gen {n : ℕ} (u v : Fin n → ℝ) : ℝ[X] := ∏ j, (C (u j) + C (v j) * X)

/-- One more factor keeps the normalized coefficients log-concave. -/
lemma newton_step {p j u v x y z w : ℝ} (hp : 1 ≤ p) (hj : 1 ≤ j)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : x * z ≤ y ^ 2) (h2 : y * w ≤ z ^ 2) (h3 : x * w ≤ y * z) :
    ((p + 1) * u * y + (j - 1) * v * x) * ((p - 1) * u * w + (j + 1) * v * z) ≤
      (p * u * z + j * v * y) ^ 2 := by
  have a1 : 0 ≤ (p ^ 2 - 1) * u ^ 2 * (z ^ 2 - y * w) := by
    have : 0 ≤ p ^ 2 - 1 := by nlinarith
    have := sub_nonneg.2 h2
    positivity
  have a2 : 0 ≤ (j ^ 2 - 1) * v ^ 2 * (y ^ 2 - x * z) := by
    have : 0 ≤ j ^ 2 - 1 := by nlinarith
    have := sub_nonneg.2 h1
    positivity
  have a3 : 0 ≤ (j - 1) * (p - 1) * (u * v) * (y * z - x * w) := by
    have := sub_nonneg.2 hj
    have := sub_nonneg.2 hp
    have := sub_nonneg.2 h3
    positivity
  nlinarith [sq_nonneg (u * z - v * y)]

/-- Normalized coefficients with positive log-concave values. -/
structure Normal (n : ℕ) (P : ℝ[X]) (c : ℕ → ℝ) : Prop where
  coeff : ∀ j, P.coeff j = n.choose j * c j
  pos : ∀ j ≤ n, 0 < c j
  concave : ∀ j, j + 2 ≤ n → c j * c (j + 2) ≤ c (j + 1) ^ 2

lemma Normal.cross {n : ℕ} {P : ℝ[X]} {c : ℕ → ℝ} (h : Normal n P c) {j : ℕ}
    (hj : j + 3 ≤ n) : c j * c (j + 3) ≤ c (j + 1) * c (j + 2) := by
  have p0 := h.pos j (by omega)
  have p1 := h.pos (j + 1) (by omega)
  have p2 := h.pos (j + 2) (by omega)
  have p3 := h.pos (j + 3) (by omega)
  have a := h.concave j (by omega)
  have b := h.concave (j + 1) (by omega)
  have : (c j * c (j + 2)) * (c (j + 1) * c (j + 3)) ≤ c (j + 1) ^ 2 * c (j + 2) ^ 2 := by
    apply mul_le_mul a b (by positivity) (by positivity)
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_right hc (mul_pos p1 p2)
  nlinarith

lemma Normal.step {n : ℕ} {P : ℝ[X]} {c : ℕ → ℝ} (h : Normal n P c) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    Normal (n + 1) ((C u + C v * X) * P)
      (fun j => ((n + 1 - j : ℝ) * u * c j + j * v * c (j - 1)) / (n + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have e : ((C u + C v * X) * P).coeff j =
        u * P.coeff j + v * (if j = 0 then 0 else P.coeff (j - 1)) := by
      rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
      congr 2
      cases j with
      | zero => simp
      | succ j => simp [coeff_X_mul]
    rw [e, h.coeff]
    cases j with
    | zero => simp; field_simp
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, h.coeff]
      have a : ((n + 1).choose (j + 1) : ℝ) * (j + 1) = (n + 1) * n.choose j := by
        have := Nat.add_one_mul_choose_eq n j
        exact_mod_cast this.symm
      have b : ((n + 1).choose (j + 1) : ℝ) = n.choose j + n.choose (j + 1) := by
        exact_mod_cast Nat.choose_succ_succ n j
      push_cast
      rw [mul_div_assoc', eq_div_iff hn.ne']
      have d : ((n + 1).choose (j + 1) : ℝ) * (n - j) = (n + 1) * n.choose (j + 1) := by
        linear_combination (n + 1 : ℝ) * b - a
      linear_combination -(u * c (j + 1)) * d - (v * c j) * a
  · intro j hj
    apply div_pos _ hn
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · have := h.pos j (by omega)
      have h1 : (0 : ℝ) < n + 1 - j := by
        have : (j : ℝ) < n + 1 := by exact_mod_cast hlt
        linarith
      have h2 : 0 ≤ (j : ℝ) * v * c (j - 1) := by
        have := (h.pos (j - 1) (by omega)).le
        positivity
      have : 0 < (n + 1 - j : ℝ) * u * c j := by positivity
      linarith
    · have e : j = n + 1 := by omega
      subst e
      have := h.pos n le_rfl
      simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, zero_add, Nat.add_sub_cancel]
      positivity
  · intro j hj
    simp only [Nat.add_sub_cancel]
    rw [div_mul_div_comm, div_pow, ← sq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e1 : j + 2 - 1 = j + 1 := by omega
    rw [e1]
    have hle : ((j : ℝ) + 1 + 1) ≤ n + 1 := by exact_mod_cast hj
    -- the outer entries may be replaced by zero when their weight vanishes
    have key := fun x w h1 h2 h3 => newton_step (p := n - j) (j := j + 1) (u := u) (v := v)
      (x := x) (y := c j) (z := c (j + 1)) (w := w) (by linarith)
      (by have : (0 : ℝ) ≤ j := by positivity
          linarith) hu.le hv.le h1 h2 h3
    push_cast
    have P0 := h.pos j (by omega)
    have P1 := h.pos (j + 1) (by omega)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0 <;> rcases Nat.lt_or_ge (j + 1) n with hjn | hjn
    · subst hj0
      have := key 0 (c 2) (by simpa using sq_nonneg _) (by simpa using h.concave 0 (by omega))
        (by simpa using (mul_pos P0 P1).le)
      simp at this ⊢
      nlinarith [this]
    · subst hj0
      have hn1 : (n : ℝ) = 1 := by
        have : n = 1 := by omega
        exact_mod_cast this
      have := key 0 0 (by simpa using sq_nonneg _) (by simpa using sq_nonneg _)
        (by simpa using (mul_pos P0 P1).le)
      simp [hn1] at this ⊢
      nlinarith [this]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := key (c i) (c (i + 1 + 2)) (h.concave i (by omega)) (h.concave (i + 1) (by omega))
        (h.cross (by omega))
      simp only [Nat.add_sub_cancel]
      push_cast at this ⊢
      calc _ = _ := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hn1 : (n : ℝ) = i + 2 := by
        have : n = i + 2 := by omega
        exact_mod_cast this
      have := key (c i) 0 (h.concave i (by omega)) (by simpa using sq_nonneg _)
        (by simpa using (mul_pos P0 P1).le)
      simp only [Nat.add_sub_cancel]
      push_cast at this ⊢
      rw [hn1] at this ⊢
      calc _ = _ := by ring
        _ ≤ _ := this
        _ = _ := by ring

lemma normal_gen {n : ℕ} {u v : Fin n → ℝ} (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    ∃ c, Normal n (gen u v) c := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, ?_, by simp, by simp⟩
    intro j
    cases j <;> simp [gen, coeff_one]
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih (u := fun j => u j.succ) (v := fun j => v j.succ)
      (fun _ => hu _) (fun _ => hv _)
    have := hc.step (hu 0) (hv 0)
    rw [show (C (u 0) + C (v 0) * X) * gen (fun j => u j.succ) (fun j => v j.succ) = gen u v by
      simp [gen, Fin.prod_univ_succ]] at this
    exact ⟨_, this⟩

/-- The tangent at k dominates all normalized coefficients. -/
lemma Normal.tangent {n : ℕ} {P : ℝ[X]} {c : ℕ → ℝ} (h : Normal n P c) {k : ℕ} (hk : k < n)
    {j : ℕ} (hj : j ≤ n) :
    c j * (c (k + 1) / c k) ^ k ≤ c k * (c (k + 1) / c k) ^ j := by
  set r := c (k + 1) / c k with hr
  have hk0 := h.pos k hk.le
  have hr0 : 0 < r := div_pos (h.pos _ hk) hk0
  -- ratios decrease
  have ratio : ∀ i l, i ≤ l → l + 1 ≤ n → c (l + 1) * c i ≤ c (i + 1) * c l := by
    intro i l hil
    induction l, hil using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ l hl ih =>
      intro hn
      have a := ih (by omega)
      have b := h.concave l (by omega)
      have p1 := h.pos l (by omega)
      have p2 := h.pos (l + 1) (by omega)
      have p3 := h.pos i (by omega)
      have p4 := h.pos (l + 2) (by omega)
      have p5 := h.pos (i + 1) (by omega)
      have : c l * (c (l + 2) * c i) ≤ c l * (c (i + 1) * c (l + 1)) := by nlinarith
      exact le_of_mul_le_mul_left this p1
  have rk : r * c k = c (k + 1) := by rw [hr]; field_simp
  rcases le_total k j with hkj | hjk
  · induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hkj ih =>
      have a := ih (by omega)
      have b := ratio k j hkj hj
      have : c (j + 1) ≤ r * c j := by
        rw [← rk] at b
        have : c k * c (j + 1) ≤ c k * (r * c j) := by nlinarith
        exact le_of_mul_le_mul_left this hk0
      calc c (j + 1) * r ^ k ≤ r * c j * r ^ k := by gcongr
        _ = r * (c j * r ^ k) := by ring
        _ ≤ r * (c k * r ^ j) := by gcongr
        _ = _ := by ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have aux : ∀ e i, i + e = j + d → c i * r ^ e ≤ c (j + d) := by
      intro e
      induction e with
      | zero => intro i hi; simp at hi; simp [hi]
      | succ e ih =>
        intro i hi
        have a := ih (i + 1) (by omega)
        have b := ratio i (j + d) (by omega) hk
        have : r * c i ≤ c (i + 1) := by
          rw [← rk] at b
          have : c (j + d) * (r * c i) ≤ c (j + d) * c (i + 1) := by nlinarith
          exact le_of_mul_le_mul_left this hk0
        calc c i * r ^ (e + 1) = (r * c i) * r ^ e := by ring
          _ ≤ c (i + 1) * r ^ e := by gcongr
          _ ≤ _ := a
    calc c j * r ^ (j + d) = c j * r ^ d * r ^ j := by ring
      _ ≤ c (j + d) * r ^ j := by gcongr; exact aux d j rfl

/-- The binomial probability of its integer mean. -/
def central (n k : ℕ) : ℝ := n.choose k * (k / n) ^ k * ((n - k : ℕ) / n) ^ (n - k)

lemma gen_eval {n : ℕ} {u v : Fin n → ℝ} (x : ℝ) :
    (gen u v).eval x = ∏ j, (u j + v j * x) := by
  simp [gen, eval_prod]

lemma gen_degree {n : ℕ} (u v : Fin n → ℝ) : (gen u v).natDegree < n + 1 := by
  apply Nat.lt_succ_of_le
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _j : Fin n, 1 := by
        apply sum_le_sum
        intro j _
        refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    _ = n := by simp

theorem central_le_interior {n k : ℕ} (hk0 : 0 < k) (hk : k < n) {v : Fin n → ℝ}
    (h0 : ∀ j, 0 < v j) (h1 : ∀ j, v j < 1) (hs : ∑ j, v j = k) :
    central n k ≤ (gen (fun j => 1 - v j) v).coeff k := by
  obtain ⟨c, hc⟩ := normal_gen (u := fun j => 1 - v j) (v := v) (fun j => by linarith [h1 j]) h0
  set r := c (k + 1) / c k with hr
  have ck := hc.pos k hk.le
  have hr0 : 0 < r := div_pos (hc.pos _ hk) ck
  have hnk : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn : (n : ℝ) = k + (n - k : ℕ) := by
    rw [Nat.cast_sub hk.le]; ring
  set y : ℝ := k / (n - k : ℕ) with hy
  have hy0 : 0 < y := by positivity
  set x := y / r with hx
  have hx0 : 0 < x := by positivity
  -- weighted arithmetic and geometric means
  have low : x ^ k ≤ (gen (fun j => 1 - v j) v).eval x := by
    rw [gen_eval, ← Real.rpow_natCast, ← hs, Real.rpow_sum_of_pos hx0]
    apply prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos hx0 _).le)
    intro j _
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - v j) (w₂ := v j) (p₁ := 1) (p₂ := x)
      (by linarith [h1 j]) (h0 j).le zero_le_one hx0.le (by ring)
    simpa using this
  have up : (gen (fun j => 1 - v j) v).eval x * r ^ k ≤ c k * (1 + y) ^ n := by
    rw [eval_eq_sum_range' (gen_degree _ _), sum_mul]
    calc _ ≤ ∑ j ∈ range (n + 1), c k * (y ^ j * n.choose j) := by
          apply sum_le_sum
          intro j hj
          rw [hc.coeff]
          have := hc.tangent hk (j := j) (by simpa [Nat.lt_succ_iff] using hj)
          rw [← hr] at this
          have e : y = r * x := by rw [hx]; field_simp
          calc _ = (n.choose j : ℝ) * x ^ j * (c j * r ^ k) := by ring
            _ ≤ (n.choose j : ℝ) * x ^ j * (c k * r ^ j) := by gcongr
            _ = _ := by rw [e, mul_pow]; ring
      _ = _ := by
          rw [← mul_sum, add_comm 1 y, add_pow]
          simp
  have key : y ^ k ≤ c k * (1 + y) ^ n := by
    refine le_trans ?_ up
    calc y ^ k = x ^ k * r ^ k := by rw [← mul_pow, hx]; congr 1; field_simp
      _ ≤ _ := by gcongr
  rw [hc.coeff, central]
  have hnp : (0 : ℝ) < n := by linarith
  have e : (1 + y) ^ n = (n / (n - k : ℕ) : ℝ) ^ n := by
    congr 1; rw [hy, hn]; field_simp; ring
  rw [e] at key
  have split : n = k + (n - k) := by omega
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p1 : (0 : ℝ) < ((n - k : ℕ) / n : ℝ) ^ n := by positivity
  calc ((k : ℝ) / n) ^ k * ((n - k : ℕ) / n : ℝ) ^ (n - k)
      = y ^ k * ((n - k : ℕ) / n : ℝ) ^ n := by
        conv_rhs => rw [split, pow_add]
        rw [← split, ← mul_assoc, ← mul_pow]
        congr 2
        rw [hy]; field_simp
    _ ≤ c k * (n / (n - k : ℕ) : ℝ) ^ n * ((n - k : ℕ) / n : ℝ) ^ n := by gcongr
    _ = c k := by
        rw [mul_assoc, ← mul_pow]
        have : (n / (n - k : ℕ) : ℝ) * ((n - k : ℕ) / n) = 1 := by field_simp
        rw [this]; simp

/-- Continuity removes the restriction to strict probabilities. -/
theorem central_le {n k : ℕ} (hk0 : 0 < k) (hk : k < n) {v : Fin n → ℝ}
    (h0 : ∀ j, 0 ≤ v j) (h1 : ∀ j, v j ≤ 1) (hs : ∑ j, v j = k) :
    central n k ≤ (gen (fun j => 1 - v j) v).coeff k := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast (hk0.trans hk)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  let w : ℝ → Fin n → ℝ := fun e j => (1 - e) * v j + e * (k / n)
  have cont : Continuous fun e => (gen (fun j => 1 - w e j) (w e)).coeff k := by
    have : ∀ (m : ℕ) (a b : ℝ → Fin m → ℝ), (∀ j, Continuous fun e => a e j) →
        (∀ j, Continuous fun e => b e j) → ∀ i, Continuous fun e => (gen (a e) (b e)).coeff i := by
      intro m
      induction m with
      | zero => intro a b _ _ i; simp only [gen, univ_eq_empty, prod_empty]; exact continuous_const
      | succ m ih =>
        intro a b ha hb i
        have e : ∀ e, gen (a e) (b e) =
            (C (a e 0) + C (b e 0) * X) * gen (fun j => a e j.succ) (fun j => b e j.succ) := by
          intro e; simp [gen, Fin.prod_univ_succ]
        have I := ih (fun e j => a e j.succ) (fun e j => b e j.succ) (fun j => ha _) (fun j => hb _)
        simp_rw [e, add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
        refine ((ha 0).mul (I i)).add ((hb 0).mul ?_)
        cases i with
        | zero => simpa using continuous_const
        | succ i => simpa [coeff_X_mul] using I i
    apply this <;> intro j <;> fun_prop
  have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have w0 : w 0 = v := by funext j; simp [w]
  simp only [w0] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e he
  have q1 : (k : ℝ) / n < 1 := (div_lt_one hnp).2 hkn
  have q0 : 0 < (k : ℝ) / n := by positivity
  apply central_le_interior hk0 hk
  · intro j
    have := mul_nonneg (sub_nonneg.2 he.2.le) (h0 j)
    have := mul_pos he.1 q0
    simp only [w]; linarith
  · intro j
    have a := mul_le_mul_of_nonneg_left (h1 j) (sub_nonneg.2 he.2.le)
    have b := mul_lt_mul_of_pos_left q1 he.1
    simp only [w]; linarith
  · simp only [w, sum_add_distrib, ← mul_sum, hs]
    simp; field_simp; ring

end MarginCost
