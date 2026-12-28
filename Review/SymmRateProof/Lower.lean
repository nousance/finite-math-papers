module

public import Review.SymmRateProof.Box
public import Review.SymmRateProof.Ranks
public import Review.SymmCountLevelsProof.Upper

@[expose] public section

/-! # The lower probability constructions of Section 8.1 -/

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmBias
open scoped Classical

/-- Both constructions, for a law with likely bit `lik p`, `h` classes and unlikely entries at
most `Z` in each column above the diagonal. -/
structure Seeds (p : ℝ) (hol : Bool) (n t h : ℕ) (Z : ℝ) : Prop where
  /-- free leading block of order `t-h` -/
  first : ∃ (l : ℝ) (r : ℕ → ℕ → Bool), (hol = true → (2 ≤ t-h ∧ l = 0) ∨ 1 < l) ∧
    (∀ ω : Fin (t-h+(n-(t-h))) → Fin (t-h+(n-(t-h))) → Bool,
      (∀ i j : Fin (t-h+(n-(t-h))), i ≤ j → t-h ≤ (j:ℕ) → ω i j = r i j) →
        ((mat (ent hol) (t-h+(n-(t-h))) ω).submatrix (Fin.castAdd (n-(t-h))) (Fin.castAdd (n-(t-h))) -
          Matrix.of fun _ _ => l).det ≠ 0 → (mat (ent hol) (t-h+(n-(t-h))) ω).rank = t) ∧
    ∀ j < n, (((range j).filter fun i => (i ≤ j ∧ t-h ≤ j) ∧ r i j ≠ lik p).card : ℝ) ≤ Z

/-- A prescribed leading block of order `n-a`, with `a = (t-h)/2` hubs. -/
structure Hubs (p : ℝ) (hol : Bool) (n t a : ℕ) (Z : ℝ) : Prop where
  le : a ≤ n
  seed : ∃ r : ℕ → ℕ → Bool, (∀ i j, r i j = r j i) ∧
    (Matrix.of fun i j : Fin (n-a) => ent hol i j (r i j)).rank + 2*a = t ∧
    (Matrix.of fun i j : Fin (n-a) => ent hol i j (r i j)).rank + a ≤ n-a ∧
    ∀ j < n, (((range j).filter fun i => (i ≤ j ∧ j < n-a) ∧ r i j ≠ lik p).card : ℝ) ≤ Z

/-- The probability of rank `t`. -/
def rankProb (p : ℝ) (hol : Bool) (n t : ℕ) : ℝ :=
  ex (bern p) n fun ω => ind ((mat (ent hol) n ω).rank = t)

theorem seeds_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (hol : Bool) (n t h : ℕ) (Z : ℝ), 0 ≤ Z → 1 ≤ n → h ≤ t → t ≤ n → Seeds p hol n t h Z →
      0 < rankProb p hol n t ∧ -Real.logb 2 (rankProb p hol n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - (t:ℝ)^2/2) + K*(n*(Z+1+h)) := by
  have q1 : max p (1-p) < 1 := max_lt hp1 (by linarith)
  have q0 : 0 < max p (1-p) := lt_max_of_lt_left hp
  have m0 : 0 < min p (1-p) := lt_min hp (by linarith)
  obtain ⟨c, h0, H⟩ := free_branch q0.le q1
  set L := Real.logb 2 (1/max p (1-p)) with hL
  set D := Real.logb 2 (1/min p (1-p)) with hD
  have L0 : 0 ≤ L := Real.logb_nonneg (by norm_num) ((one_le_div q0).2 q1.le)
  have LD : L ≤ D := Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (one_div_le_one_div_of_le m0 (min_le_max))
  refine ⟨|Real.logb 2 c| + D + L*2, by have := L0.trans LD; positivity, fun hol n t h Z hZ hn ht htn S => ?_⟩
  obtain ⟨l, r, S1, S2, S3⟩ := S.first
  have hh := H (t-h) (n-(t-h)) t p l hol hp.le hp1.le le_rfl S1 r S2
  have en : t-h+(n-(t-h)) = n := by omega
  have hh' : c * boxProb p n (fun i j => i ≤ j ∧ t-h ≤ j) r ≤ rankProb p hol n t := by
    unfold rankProb
    rw [en] at hh
    exact hh
  have cf := count_free (t-h) (n-(t-h))
  rw [en] at cf
  obtain ⟨b0, b1⟩ := box_log hp hp1 n (fun i j => i ≤ j ∧ t-h ≤ j) r (fun i j h => h.1) Z
    (fun j hj => by convert S3 j hj) ((n:ℝ)*(n-1)/2 - ((t-h:ℕ):ℝ)*(((t-h:ℕ):ℝ)-1)/2) (by convert cf)
  refine ⟨(mul_pos h0 b0).trans_le hh', ?_⟩
  have g1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos h0 b0) hh'
  rw [Real.logb_mul h0.ne' b0.ne'] at g1
  have g2 := neg_abs_le (Real.logb 2 c)
  rw [Nat.cast_sub ht] at b1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have tn : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hc0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hct : (h:ℝ) ≤ t := by exact_mod_cast ht
  have D0 := L0.trans LD
  have e1 : L*((n:ℝ)*(n-1)/2 - ((t:ℝ)-h)*((t:ℝ)-h-1)/2) ≤
      L*((n:ℝ)*(n-1)/2 - (t:ℝ)^2/2) + L*(n*(1+h)) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ L0
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 tn), mul_nonneg hc0 t0, sq_nonneg (h:ℝ)]
  have w : (1:ℝ) ≤ n*(Z+1+h) := by nlinarith [mul_nonneg (zero_le_one.trans n1) hZ, mul_nonneg (zero_le_one.trans n1) hc0]
  have a1 : |Real.logb 2 c| ≤ |Real.logb 2 c| * (n*(Z+1+h)) := le_mul_of_one_le_right (abs_nonneg _) w
  have a2 : D*(n*(Z+1)) ≤ D*(n*(Z+1+h)) := mul_le_mul_of_nonneg_left (by nlinarith) D0
  have a3 : L*(n*(1+h)) ≤ L*2*(n*(Z+1+h)) := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ L0
    nlinarith [mul_nonneg (zero_le_one.trans n1) hZ, mul_nonneg (zero_le_one.trans n1) hc0]
  linarith

theorem hubs_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (hol : Bool) (n t a h : ℕ) (Z : ℝ), 0 ≤ Z → 1 ≤ n → 2*a+h = t → t ≤ n → Hubs p hol n t a Z →
      0 < rankProb p hol n t ∧ -Real.logb 2 (rankProb p hol n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - ((n:ℝ)*t/2 - (t:ℝ)^2/8)) + K*(n*(Z+1+h)) := by
  have q1 : max p (1-p) < 1 := max_lt hp1 (by linarith)
  have q0 : 0 < max p (1-p) := lt_max_of_lt_left hp
  have m0 : 0 < min p (1-p) := lt_min hp (by linarith)
  obtain ⟨c, h0, H⟩ := hub_branch q0.le q1
  set L := Real.logb 2 (1/max p (1-p)) with hL
  set D := Real.logb 2 (1/min p (1-p)) with hD
  have L0 : 0 ≤ L := Real.logb_nonneg (by norm_num) ((one_le_div q0).2 q1.le)
  have LD : L ≤ D := Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (one_div_le_one_div_of_le m0 (min_le_max))
  refine ⟨|Real.logb 2 c| + D + L*2, by have := L0.trans LD; positivity, fun hol n t a h Z hZ hn ht htn S => ?_⟩
  obtain ⟨r, S1, S2, S3, S4⟩ := S.seed
  have hh := H (n-a) a t p hol hp.le hp1.le le_rfl r S1 S2 S3
  have en : n-a+a = n := Nat.sub_add_cancel S.le
  have hh' : c * boxProb p n (fun i j => i ≤ j ∧ j < n-a) r ≤ rankProb p hol n t := by
    unfold rankProb
    rw [en] at hh
    exact hh
  have cf := count_hub (n-a) a
  rw [en] at cf
  obtain ⟨b0, b1⟩ := box_log hp hp1 n (fun i j => i ≤ j ∧ j < n-a) r (fun i j h => h.1) Z
    (fun j hj => by convert S4 j hj) (((n-a:ℕ):ℝ)*(((n-a:ℕ):ℝ)-1)/2) (by convert cf)
  refine ⟨(mul_pos h0 b0).trans_le hh', ?_⟩
  have g1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos h0 b0) hh'
  rw [Real.logb_mul h0.ne' b0.ne'] at g1
  have g2 := neg_abs_le (Real.logb 2 c)
  rw [Nat.cast_sub S.le] at b1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have tn : (t:ℝ) ≤ n := by exact_mod_cast htn
  have te : (t:ℝ) = 2*a+h := by exact_mod_cast ht.symm
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hc0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have D0 := L0.trans LD
  have e1 : L*(((n:ℝ)-a)*((n:ℝ)-a-1)/2) ≤
      L*((n:ℝ)*(n-1)/2 - ((n:ℝ)*t/2 - (t:ℝ)^2/8)) + L*(n*(1+h)) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ L0
    rw [te] at tn ⊢
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 tn), mul_nonneg hc0 a0, sq_nonneg (h:ℝ)]
  have w : (1:ℝ) ≤ n*(Z+1+h) := by nlinarith [mul_nonneg (zero_le_one.trans n1) hZ, mul_nonneg (zero_le_one.trans n1) hc0]
  have a1 : |Real.logb 2 c| ≤ |Real.logb 2 c| * (n*(Z+1+h)) := le_mul_of_one_le_right (abs_nonneg _) w
  have a2 : D*(n*(Z+1)) ≤ D*(n*(Z+1+h)) := mul_le_mul_of_nonneg_left (by nlinarith) D0
  have a3 : L*(n*(1+h)) ≤ L*2*(n*(Z+1+h)) := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ L0
    nlinarith [mul_nonneg (zero_le_one.trans n1) hZ, mul_nonneg (zero_le_one.trans n1) hc0]
  linarith

end FiniteMath.SymmRate
