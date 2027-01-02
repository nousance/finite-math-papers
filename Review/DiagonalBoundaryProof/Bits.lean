module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # A sum of independent bits at its mean

The probability of the mean value is at least a constant over the square root of 1 + variance: the logarithms of the
probabilities are concave, a tangent at the mean gives the entropy as a lower bound, and the entropy is compared with
two-sided geometric weights. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalBoundary
open Finset

variable {ι : Type} [DecidableEq ι]

/-- The weight of the set t of rows that use the first form. -/
def wt (a b : ι → ℝ) (S t : Finset ι) : ℝ := (∏ i ∈ t, a i) * ∏ i ∈ S \ t, b i

/-- The coefficient of z^k in the product of a z + b. -/
def co (a b : ι → ℝ) (S : Finset ι) (k : ℕ) : ℝ := ∑ t ∈ S.powersetCard k, wt a b S t

variable {a b : ι → ℝ} {S : Finset ι}

lemma wt_skip {i : ι} (hi : i ∉ S) {t : Finset ι} (ht : t ⊆ S) : wt a b (insert i S) t = b i * wt a b S t := by
  have it : i ∉ t := fun h => hi (ht h)
  unfold wt
  rw [insert_sdiff_of_notMem _ it, prod_insert (fun h => hi (mem_sdiff.1 h).1)]; ring

lemma wt_take {i : ι} (hi : i ∉ S) {t : Finset ι} (ht : t ⊆ S) : wt a b (insert i S) (insert i t) = a i * wt a b S t := by
  have it : i ∉ t := fun h => hi (ht h)
  unfold wt
  have : insert i S \ insert i t = S \ t := by
    ext x; simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h | h, h1, h2⟩
      · exact absurd h h1
      · exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨Or.inr h, fun e => hi (e ▸ h), h2⟩
  rw [this, prod_insert it]; ring

lemma co_zero_insert {i : ι} (hi : i ∉ S) : co a b (insert i S) 0 = b i * co a b S 0 := by
  unfold co; rw [powersetCard_zero, powersetCard_zero, sum_singleton, sum_singleton, wt_skip hi (empty_subset _)]

lemma co_succ_insert {i : ι} (hi : i ∉ S) (k : ℕ) : co a b (insert i S) (k + 1) = b i * co a b S (k + 1) + a i * co a b S k := by
  unfold co
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum, mul_sum]
  · congr 1
    · exact sum_congr rfl fun t ht => wt_skip hi (mem_powersetCard.1 ht).1
    · exact sum_congr rfl fun t ht => wt_take hi (mem_powersetCard.1 ht).1
  · intro t ht t' ht' e
    have h1 : i ∉ t := fun h => hi ((mem_powersetCard.1 (mem_coe.1 ht)).1 h)
    have h2 : i ∉ t' := fun h => hi ((mem_powersetCard.1 (mem_coe.1 ht')).1 h)
    rw [← erase_insert h1, e, erase_insert h2]
  · rw [disjoint_left]; intro t ht ht'
    obtain ⟨u, -, rfl⟩ := mem_image.1 ht'
    exact hi ((mem_powersetCard.1 ht).1 (mem_insert_self _ _))

lemma co_nonneg (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : ℕ) : 0 ≤ co a b S k :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun i _ => (ha i).le) (prod_nonneg fun i _ => (hb i).le)

lemma co_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {k : ℕ} (hk : k ≤ #S) : 0 < co a b S k :=
  sum_pos (fun _ _ => mul_pos (prod_pos fun i _ => ha i) (prod_pos fun i _ => hb i)) (powersetCard_nonempty.2 hk)

/-- Newton's inequalities, in the form that survives another factor. -/
lemma concave (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∀ i j : ℕ, i ≤ j → co a b S i * co a b S (j + 1) ≤ co a b S (i + 1) * co a b S j := by
  induction S using Finset.induction_on with
  | empty =>
    intro i j _
    have : ∀ k, co a b ∅ (k + 1) = 0 := by intro k; unfold co; rw [powersetCard_eq_empty.2 (by simp), sum_empty]
    rw [this, this]; simp
  | insert r S hr ih =>
    intro i j hij
    have A := ha r
    have B := hb r
    have p := fun k => co_nonneg (S := S) ha hb k
    rcases i with _ | i
    · rcases j with _ | j
      · rw [mul_comm]
      · rw [co_zero_insert hr, co_succ_insert hr, co_succ_insert hr, co_succ_insert hr]
        have h := ih 0 (j + 1) (by omega)
        have h1 := mul_le_mul_of_nonneg_left h (mul_pos B B).le
        have h2 := mul_nonneg (mul_pos A B).le (mul_nonneg (p 1) (p j))
        have h3 := mul_nonneg (mul_pos A A).le (mul_nonneg (p 0) (p j))
        simp only [zero_add] at *
        nlinarith
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [co_succ_insert hr, co_succ_insert hr, co_succ_insert hr, co_succ_insert hr]
      have h1 := mul_le_mul_of_nonneg_left (ih (i + 1) (j + 1) (by omega)) (mul_pos B B).le
      have h2 := mul_le_mul_of_nonneg_left (ih i j (by omega)) (mul_pos A A).le
      have h3 : co a b S i * co a b S (j + 2) ≤ co a b S (i + 2) * co a b S j := by
        rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl | c
        · rw [mul_comm]
        · exact (ih i (j + 1) (by omega)).trans (ih (i + 1) j (by omega))
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos A B).le
      nlinarith

/-- Total mass, mean and second moment. -/
lemma moments {q : ι → ℝ} : ∑ t ∈ S.powerset, wt q (fun i => 1 - q i) S t = 1 ∧ ∀ c : ℝ,
    ∑ t ∈ S.powerset, wt q (fun i => 1 - q i) S t * ((#t : ℝ) - c) = ∑ i ∈ S, q i - c ∧
    ∑ t ∈ S.powerset, wt q (fun i => 1 - q i) S t * ((#t : ℝ) - c) ^ 2 = ∑ i ∈ S, q i * (1 - q i) + (∑ i ∈ S, q i - c) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [wt]
  | insert r S hr ih =>
    obtain ⟨h0, h⟩ := ih
    have st : ∀ g : ℝ → ℝ, ∑ t ∈ (insert r S).powerset, wt q (fun i => 1 - q i) (insert r S) t * g #t =
        (1 - q r) * ∑ t ∈ S.powerset, wt q (fun i => 1 - q i) S t * g #t +
          q r * ∑ t ∈ S.powerset, wt q (fun i => 1 - q i) S t * g (#t + 1) := by
      intro g
      rw [sum_powerset_insert hr, mul_sum, mul_sum]
      congr 1
      · exact sum_congr rfl fun t ht => by rw [wt_skip hr (mem_powerset.1 ht)]; ring
      · refine sum_congr rfl fun t ht => ?_
        rw [wt_take hr (mem_powerset.1 ht), card_insert_of_notMem fun h => hr (mem_powerset.1 ht h)]; push_cast; ring
    refine ⟨?_, fun c => ⟨?_, ?_⟩⟩
    · have := st fun _ => 1
      simp only [mul_one, h0] at this
      rw [this]; ring
    · have := st fun x => x - c
      have e : ∀ t : Finset ι, (#t : ℝ) + 1 - c = #t - (c - 1) := by intro t; ring
      simp only [e] at this
      rw [this, (h c).1, (h (c - 1)).1, sum_insert hr]; ring
    · have := st fun x => (x - c) ^ 2
      have e : ∀ t : Finset ι, (#t : ℝ) + 1 - c = #t - (c - 1) := by intro t; ring
      simp only [e] at this
      rw [this, (h c).2, (h (c - 1)).2, sum_insert hr, sum_insert hr]; ring

lemma by_size (f : ℕ → ℝ) : ∑ k ∈ range (#S + 1), co a b S k * f k = ∑ t ∈ S.powerset, wt a b S t * f #t := by
  rw [sum_powerset]
  apply sum_congr rfl; intro k _
  unfold co; rw [sum_mul]
  exact sum_congr rfl fun t ht => by rw [(mem_powersetCard.1 ht).2]

lemma geometric {τ : ℝ} (t0 : 0 < τ) (N : ℕ) : ∑ j ∈ range N, Real.exp (-((j : ℝ) + 1) / τ) ≤ τ * (1 - Real.exp (-(N : ℝ) / τ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have e : Real.exp (-(N : ℝ) / τ) = Real.exp (-((N : ℝ) + 1) / τ) * Real.exp (1 / τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have h := Real.add_one_le_exp (1 / τ)
    have x0 := Real.exp_pos (-((N : ℝ) + 1) / τ)
    have : Real.exp (-((N : ℝ) + 1) / τ) * (1 + τ) ≤ τ * Real.exp (-(N : ℝ) / τ) := by
      rw [e]
      have : 1 + τ ≤ τ * Real.exp (1 / τ) := by
        have := mul_le_mul_of_nonneg_left h t0.le
        rw [mul_add, mul_one_div_cancel t0.ne'] at this; linarith
      nlinarith
    push_cast
    linarith

lemma two_sided {τ : ℝ} (t0 : 0 < τ) {s n : ℕ} (hs : s ≤ n) :
    ∑ k ∈ range (n + 1), Real.exp (-(|(k : ℝ) - s| / τ)) ≤ 1 + 2 * τ := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hs
  have g := fun N => (geometric t0 N).trans (show τ * (1 - Real.exp (-(N : ℝ) / τ)) ≤ τ by nlinarith [Real.exp_pos (-(N : ℝ) / τ)])
  rw [add_assoc, sum_range_add, sum_range_succ', ← sum_range_reflect]
  have e1 : ∑ j ∈ range s, Real.exp (-(|((s - 1 - j : ℕ) : ℝ) - s| / τ)) = ∑ j ∈ range s, Real.exp (-((j : ℝ) + 1) / τ) := by
    apply sum_congr rfl; intro j hj
    have hj := mem_range.1 hj
    have : ((s - 1 - j : ℕ) : ℝ) = s - 1 - j := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this, show (s : ℝ) - 1 - j - s = -((j : ℝ) + 1) by ring, abs_neg, abs_of_pos (by positivity)]; congr 1; ring
  have e2 : ∑ j ∈ range N, Real.exp (-(|((s + (j + 1) : ℕ) : ℝ) - s| / τ)) = ∑ j ∈ range N, Real.exp (-((j : ℝ) + 1) / τ) := by
    apply sum_congr rfl; intro j _
    push_cast
    rw [show (s : ℝ) + (j + 1) - s = (j : ℝ) + 1 by ring, abs_of_pos (by positivity)]; congr 1; ring
  rw [e1, e2]
  have := g s; have := g N
  simp only [add_zero, sub_self, abs_zero, zero_div, neg_zero, Real.exp_zero]
  linarith

/-- Tangent at s of the concave sequence of logarithms. -/
lemma tangent {l : ℕ → ℝ} {n s : ℕ} (h : ∀ i j, i ≤ j → j < n → l (j + 1) - l j ≤ l (i + 1) - l i) (hs : s < n) :
    ∀ k ≤ n, l k ≤ l s + (l (s + 1) - l s) * ((k : ℝ) - s) := by
  intro k hk
  rcases le_total s k with c | c
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
    clear c
    induction j with
    | zero => simp
    | succ j ih =>
      have := ih (by omega)
      have := h s (s + j) (by omega) (by omega)
      push_cast at *
      rw [show s + (j + 1) = s + j + 1 by ring]
      linarith
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
    have key : ∀ i ≤ j, l (k + (j - i)) ≤ l (k + j) + (l (k + j + 1) - l (k + j)) * (-(i : ℝ)) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have := ih (by omega)
        have := h (k + (j - (i + 1))) (k + j) (by omega) hs
        rw [show k + (j - (i + 1)) + 1 = k + (j - i) by omega] at this
        push_cast
        linarith
    have := key j le_rfl
    simp only [Nat.sub_self, add_zero] at this
    refine this.trans (le_of_eq ?_)
    push_cast; ring

/-- The probability of the mean. -/
theorem at_mean {q : ι → ℝ} (q0 : ∀ i, 0 < q i) (q1 : ∀ i, q i < 1) {s : ℕ} (hs : s < #S) (mean : ∑ i ∈ S, q i = s) :
    1 / (9 * Real.sqrt (1 + ∑ i ∈ S, q i * (1 - q i))) ≤ co q (fun i => 1 - q i) S s := by
  set U := ∑ i ∈ S, q i * (1 - q i) with hU
  set τ := Real.sqrt (1 + U) with hτ
  have U0 : 0 ≤ U := sum_nonneg fun i _ => mul_nonneg (q0 i).le (by linarith [q1 i])
  have t1 : 1 ≤ τ := by rw [hτ]; exact Real.one_le_sqrt.2 (by linarith)
  have t0 : 0 < τ := by linarith
  have t2 : τ ^ 2 = 1 + U := Real.sq_sqrt (by linarith)
  set p := co q (fun i => 1 - q i) S with hp
  have r0 : ∀ i, 0 < 1 - q i := fun i => by linarith [q1 i]
  have pp : ∀ k ≤ #S, 0 < p k := fun k hk => co_pos q0 r0 hk
  have tan := tangent (l := fun k => Real.log (p k)) (n := #S) (s := s) (by
    intro i j hij hj
    have := Real.log_le_log (mul_pos (pp i (by omega)) (pp (j + 1) (by omega))) (concave (S := S) q0 r0 i j hij)
    rw [Real.log_mul (pp i (by omega)).ne' (pp (j + 1) (by omega)).ne', Real.log_mul (pp _ (by omega)).ne' (pp j (by omega)).ne'] at this
    linarith) hs
  obtain ⟨m0, m⟩ := moments (S := S) (q := q)
  have M0 : ∑ k ∈ range (#S + 1), p k = 1 := by
    have := by_size (S := S) (a := q) (b := fun i => 1 - q i) fun _ => 1
    simpa [m0] using this
  have M1 : ∑ k ∈ range (#S + 1), p k * ((k : ℝ) - s) = 0 := by
    rw [by_size (S := S) fun k => (k : ℝ) - s, (m s).1, mean, sub_self]
  have M2 : ∑ k ∈ range (#S + 1), p k * ((k : ℝ) - s) ^ 2 = U := by
    rw [by_size (S := S) fun k => ((k : ℝ) - s) ^ 2, (m s).2, mean, sub_self]; simp [hU]
  set L := Real.log (p (s + 1)) - Real.log (p s) with hL
  set Z := 1 + 2 * τ with hZ
  have Z0 : 0 < Z := by positivity
  have term : ∀ k ∈ range (#S + 1), p k - Real.exp (-(|(k : ℝ) - s| / τ)) / Z ≤
      p k * (Real.log (p s) + Real.log Z + 1 / 2) + L * (p k * ((k : ℝ) - s)) + p k * ((k : ℝ) - s) ^ 2 * (1 / (2 * τ ^ 2)) := by
    intro k hk
    have hk : k ≤ #S := by have := mem_range.1 hk; omega
    have P := pp k hk
    have T := mul_le_mul_of_nonneg_left (tan k hk) P.le
    have G : p k - Real.exp (-(|(k : ℝ) - s| / τ)) / Z ≤ p k * (Real.log (p k) + |(k : ℝ) - s| / τ + Real.log Z) := by
      have W : 0 < Real.exp (-(|(k : ℝ) - s| / τ)) / Z := by positivity
      have := Real.log_le_sub_one_of_pos (div_pos W P)
      rw [Real.log_div W.ne' P.ne', Real.log_div (Real.exp_pos _).ne' Z0.ne', Real.log_exp] at this
      have := mul_le_mul_of_nonneg_left this P.le
      rw [mul_sub (p k) _ 1, mul_div_cancel₀ _ P.ne'] at this
      linarith
    have A : |(k : ℝ) - s| / τ ≤ 1 / 2 + ((k : ℝ) - s) ^ 2 * (1 / (2 * τ ^ 2)) := by
      have := sq_nonneg (|(k : ℝ) - s| / τ - 1)
      rw [sub_sq, div_pow, sq_abs] at this
      have e : ((k : ℝ) - s) ^ 2 * (1 / (2 * τ ^ 2)) = ((k : ℝ) - s) ^ 2 / τ ^ 2 / 2 := by field_simp
      rw [e]; linarith
    have := mul_le_mul_of_nonneg_left A P.le
    linarith
  have tot := sum_le_sum term
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_div, ← mul_sum, M0, M1, M2] at tot
  have g := (div_le_one Z0).2 (two_sided t0 hs.le)
  have u : U * (1 / (2 * τ ^ 2)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity), t2]; linarith
  have fin : -(1 + Real.log Z) ≤ Real.log (p s) := by linarith
  have P := pp s hs.le
  have := Real.exp_le_exp.2 fin
  rw [Real.exp_log P, neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log Z0, Real.exp_neg] at this
  refine le_trans ?_ this
  rw [← mul_inv, one_div]
  apply inv_anti₀ (by positivity)
  have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have : Z ≤ 3 * τ := by rw [hZ]; linarith
  calc Real.exp 1 * Z ≤ 3 * (3 * τ) := by gcongr
    _ = 9 * τ := by ring

/-- The coefficient at the mean of the normalized rows. -/
theorem at_mean_scaled (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {s : ℕ} (hs : s < #S) (mean : ∑ i ∈ S, a i / (a i + b i) = s) :
    (∏ i ∈ S, (a i + b i)) * (1 / (9 * Real.sqrt (1 + ∑ i ∈ S, a i / (a i + b i) * (1 - a i / (a i + b i))))) ≤ co a b S s := by
  have c0 : ∀ i, 0 < a i + b i := fun i => add_pos (ha i) (hb i)
  have h := at_mean (S := S) (q := fun i => a i / (a i + b i)) (fun i => div_pos (ha i) (c0 i))
    (fun i => (div_lt_one (c0 i)).2 (by linarith [hb i])) hs mean
  have e : co a b S s = (∏ i ∈ S, (a i + b i)) * co (fun i => a i / (a i + b i)) (fun i => 1 - a i / (a i + b i)) S s := by
    unfold co; rw [mul_sum]
    apply sum_congr rfl; intro t ht
    have ht := (mem_powersetCard.1 ht).1
    have r : ∀ i, 1 - a i / (a i + b i) = b i / (a i + b i) := by intro i; rw [eq_div_iff (c0 i).ne', sub_mul, div_mul_cancel₀ _ (c0 i).ne']; ring
    unfold wt
    rw [← prod_sdiff ht, prod_congr (s₁ := S \ t) rfl (fun i _ => r i),
      prod_div_distrib, prod_div_distrib]
    have h1 : ∏ i ∈ t, (a i + b i) ≠ 0 := (prod_pos fun i _ => c0 i).ne'
    have h2 : ∏ i ∈ S \ t, (a i + b i) ≠ 0 := (prod_pos fun i _ => c0 i).ne'
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (prod_pos fun i _ => c0 i).le

end DiagonalBoundary
