module

public import Review.SymmRateProof.Condition

@[expose] public section

/-! # The two lower constructions with conditional probability bounded below -/

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmBias
open scoped Classical

/-- Independent bits, one with probability `p`. -/
def bern (p : ℝ) : ℕ → ℕ → Bool → ℝ := fun _ _ b => if b then p else 1 - p

/-- The entry read from a bit; the diagonal is zero in the hollow model. -/
def ent (hol : Bool) (i j : ℕ) (b : Bool) : ℝ := if b = true ∧ ¬ (hol = true ∧ i = j) then 1 else 0

theorem bern_nonneg {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (i j : ℕ) (x : Bool) : 0 ≤ bern p i j x := by
  cases x <;> simp [bern] <;> linarith

theorem bern_sum (p : ℝ) (i j : ℕ) : ∑ x, bern p i j x = 1 := by simp [bern]

/-- A free block of order `a`, shifted by `l`, is nonsingular with probability bounded below. -/
theorem shifted_free {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (a : ℕ) (p l : ℝ) (hol : Bool), 0 ≤ p → p ≤ 1 → max p (1-p) ≤ q →
      (hol = true → (2 ≤ a ∧ l = 0) ∨ 1 < l) →
      c ≤ ex (bern p) a fun ω => ind ((mat (ent hol) a ω - Matrix.of fun _ _ => l).det ≠ 0) := by
  obtain ⟨c1, h1, H1⟩ := free_nonsingular q q0 q1
  obtain ⟨c2, h2, H2⟩ := hollow_nonsingular q q0 q1
  refine ⟨min 1 (min c1 c2), lt_min one_pos (lt_min h1 h2), min_le_left _ _, ?_⟩
  intro a p l hol p0 p1 pq hl
  cases hol with
  | false =>
    have := H1 Bool ℝ a (fun i j => bern p i j) (fun i j x => bern_nonneg p0 p1 i j x)
      (fun i j => bern_sum p i j) (fun i j x => ent false i j x - l) (fun i j _ z => by
        rw [atom_eq, Fintype.sum_bool]
        simp only [ent, bern, Bool.false_eq_true, false_and, not_false_eq_true, and_true, if_true,
          if_false]
        by_cases z1 : 1 - l = z
        · rw [ind_true z1, ind_false (by intro h; linarith)]
          linarith [(le_max_left p (1-p)).trans pq]
        · rw [ind_false z1]
          have := mul_le_of_le_one_right (by linarith : 0 ≤ 1-p) (ind_le_one (0 - l = z))
          linarith [(le_max_right p (1-p)).trans pq])
    refine ((min_le_right _ _).trans (min_le_left _ _)).trans (this.trans (le_of_eq ?_))
    rw [prob_ex]
    congr 1; funext ω; congr 2
    have e : symmetric (fun (i j : Fin a) x => ent false i j x - l) ω =
        mat (ent false) a ω - Matrix.of fun _ _ => l := by
      ext i j
      simp only [symmetric, mat, Matrix.sub_apply, of_apply]
      split <;> rfl
    rw [e]
  | true =>
    have e : ∀ ω : Fin a → Fin a → Bool, mat (ent true) a ω = hollow ω := by
      intro ω; ext i j
      simp only [mat, hollow, of_apply, ent]
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.le, h.not_gt, Fin.val_ne_of_ne h.ne]
      · subst h; simp
      · simp [h, h.not_ge, h.not_gt, Fin.val_ne_of_ne h.ne]
    have small : a < 2 → 1 < l → ∀ ω : Fin a → Fin a → Bool,
        (mat (ent true) a ω - Matrix.of fun _ _ => l).det ≠ 0 := by
      intro ha hl ω
      interval_cases a
      · simp
      · rw [det_fin_one, Matrix.sub_apply]
        simp only [mat, ent, of_apply, le_refl, if_true, and_self, not_true, and_false, if_false]
        linarith
    by_cases ha : 2 ≤ a
    · obtain ⟨g1, g2⟩ := H2 a p ha p0 p1 pq
      refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
      rcases hl rfl with ⟨_, rfl⟩ | hl
      · refine g1.trans (le_of_eq ?_)
        have : prob (bits a p) (fun ω => (hollow ω).det ≠ 0) = _ := prob_ex (bern p) _
        rw [this]
        congr 1; funext ω
        rw [e]
        have : hollow ω - (Matrix.of fun _ _ => (0:ℝ)) = hollow ω := by ext i j; simp
        rw [this]
      · refine (g2 l hl).trans (le_of_eq ?_)
        have : prob (bits a p) (fun ω => (hollow ω - Matrix.of fun _ _ => l).det ≠ 0) = _ :=
          prob_ex (bern p) _
        rw [this]
        congr 1; funext ω
        rw [e]
    · have hl' : 1 < l := by rcases hl rfl with h | h; exact absurd h.1 ha; exact h
      refine (min_le_left _ _).trans (le_of_eq ?_)
      have : (fun ω => ind ((mat (ent true) a ω - Matrix.of fun _ _ => l).det ≠ 0)) = fun _ => 1 :=
        funext fun ω => ind_true (small (by omega) hl' ω)
      rw [this, ex_const fun i j _ _ => bern_sum p i j]

/-- The cost of the prescribed entries. -/
def boxProb (p : ℝ) (n : ℕ) (Q : ℕ → ℕ → Prop) (r : ℕ → ℕ → Bool) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if Q i j then bern p i j (r i j) else 1

theorem boxProb_nonneg {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (n : ℕ) (Q : ℕ → ℕ → Prop)
    (r : ℕ → ℕ → Bool) : 0 ≤ boxProb p n Q r :=
  Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
    split
    · exact bern_nonneg p0 p1 _ _ _
    · norm_num

/-- First branch: the leading block of order `a` is free, the rest is prescribed. If every
completion whose shifted free block is nonsingular has rank `t`, then rank `t` is likely. -/
theorem free_branch {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (a m t : ℕ) (p l : ℝ) (hol : Bool), 0 ≤ p → p ≤ 1 → max p (1-p) ≤ q →
      (hol = true → (2 ≤ a ∧ l = 0) ∨ 1 < l) → ∀ r : ℕ → ℕ → Bool,
      (∀ ω : Fin (a+m) → Fin (a+m) → Bool, (∀ i j : Fin (a+m), i ≤ j → a ≤ (j:ℕ) → ω i j = r i j) →
        ((mat (ent hol) (a+m) ω).submatrix (Fin.castAdd m) (Fin.castAdd m) -
          Matrix.of fun _ _ => l).det ≠ 0 → (mat (ent hol) (a+m) ω).rank = t) →
      c * boxProb p (a+m) (fun i j => i ≤ j ∧ a ≤ j) r ≤
        ex (bern p) (a+m) fun ω => ind ((mat (ent hol) (a+m) ω).rank = t) := by
  obtain ⟨c, h0, _, H⟩ := shifted_free q0 q1
  refine ⟨c, h0, fun a m t p l hol p0 p1 pq hl r hr => ?_⟩
  have key := fixed_le (n := a+m) (bern_nonneg p0 p1) (fun i j => i ≤ j ∧ a ≤ j) r
    (fun ω => (mat (ent hol) (a+m) ω).rank = t)
    (fun ω => ((mat (ent hol) (a+m) ω).submatrix (Fin.castAdd m) (Fin.castAdd m) -
          Matrix.of fun _ _ => l).det ≠ 0) (fun ω h1 h2 => hr ω (fun i j hij hj => h1 i j ⟨hij, hj⟩) h2)
  refine le_trans ?_ key
  have e := corner (w := fixed (bern p) (fun i j => i ≤ j ∧ a ≤ j) r)
    (fixed_sum (bern_sum p) _ r) (ent hol) a m
    (fun M => ind ((M - Matrix.of fun _ _ => l).det ≠ 0))
  rw [e]
  have e2 : ∀ f, ex (fixed (bern p) (fun i j => i ≤ j ∧ a ≤ j) r) a f = ex (bern p) a f := by
    intro f
    unfold ex
    refine sum_congr rfl fun ω _ => ?_
    congr 1
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [fixed]
    rw [ite_eq_right (by have := j.2; omega)]
  rw [e2, mul_comm]
  exact mul_le_mul_of_nonneg_left (H a p l hol p0 p1 pq hl) (boxProb_nonneg p0 p1 _ _ _)

/-- The products in Lemma E are bounded below. -/
theorem euler_product {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ d a : ℕ, a ≤ d → c ≤ ∏ j ∈ range a, (1 - q^(d-j)) := by
  have p0 : 0 < 1-q := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < (1-q)/2 by linarith) q1
  have f0 : ∀ e : ℕ, 1 ≤ e → 1-q ≤ 1 - q^e := fun e he => by
    have := pow_le_of_le_one q0 q1.le (by omega : e ≠ 0); linarith
  have f1 : ∀ e : ℕ, 1 - q^e ≤ 1 := fun e => by have := pow_nonneg q0 e; linarith
  let y := q^(N+1)/(1-q)
  have hy : y ≤ 1/2 := by
    have h1 : q^(N+1) ≤ q^N := pow_le_pow_of_le_one q0 q1.le (by omega)
    rw [div_le_iff₀ p0]; linarith
  have y0 : 0 ≤ y := div_nonneg (pow_nonneg q0 _) p0.le
  have tail : ∀ k : ℕ, 1 - y + y*q^k ≤ ∏ i ∈ range k, (1 - q^(N+i+1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ]
      have h1 : 0 ≤ 1 - q^(N+k+1) := p0.le.trans (f0 _ (by omega))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih h1)
      have e : q^(N+k+1) = y*(1-q)*q^k := by simp only [y]; field_simp; ring
      have a1 : 0 ≤ q^k := pow_nonneg q0 k
      have a2 : q^k ≤ 1 := pow_le_one₀ q0 q1.le
      have a3 : 1 - y + y*q^k ≤ 1 := by nlinarith
      have a4 : 0 ≤ q^(N+k+1) := pow_nonneg q0 _
      have : (1 - y + y*q^k)*q^(N+k+1) ≤ q^(N+k+1) := mul_le_of_le_one_left a4 a3
      rw [mul_sub, mul_one, pow_succ q k]
      nlinarith
  have full : ∀ d : ℕ, (1-q)^N * (1/2) ≤ ∏ i ∈ range d, (1 - q^(i+1)) := by
    intro d
    have low : ∀ k, (1-q)^k ≤ ∏ i ∈ range k, (1 - q^(i+1)) := fun k => by
      rw [← card_range k, ← prod_const, card_range]
      exact prod_le_prod₀ (fun _ _ => p0.le) fun i _ => f0 _ (by omega)
    rcases le_total d N with h | h
    · refine le_trans ?_ (low d)
      have := pow_le_pow_of_le_one p0.le (by linarith : 1-q ≤ 1) h
      have := pow_nonneg p0.le N
      linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [prod_range_add]
      refine mul_le_mul (low N) ?_ (by norm_num) ((pow_nonneg p0.le N).trans (low N))
      refine le_trans ?_ (tail k)
      have := mul_nonneg y0 (pow_nonneg q0 k)
      linarith
  refine ⟨(1-q)^N * (1/2), by positivity, fun d a ha => (full d).trans ?_⟩
  rw [← prod_range_reflect]
  have e : ∏ j ∈ range d, (1 - q^(d-1-j+1)) = ∏ j ∈ range d, (1 - q^(d-j)) :=
    prod_congr rfl fun j hj => by
      have := mem_range.1 hj
      congr 2; omega
  rw [e]
  exact prod_le_prod_of_subset_of_le_one₀ (range_subset_range.2 ha)
    (fun j hj => p0.le.trans (f0 _ (by have := mem_range.1 hj; omega))) (fun j _ _ => f1 _)

/-- Second branch: the leading block of order `m` is prescribed with rank `r₀` and nullity at
least `a`, and `a` hubs are free. -/
theorem hub_branch {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (m a t : ℕ) (p : ℝ) (hol : Bool), 0 ≤ p → p ≤ 1 → max p (1-p) ≤ q →
      ∀ r : ℕ → ℕ → Bool, (∀ i j, r i j = r j i) →
      (Matrix.of fun i j : Fin m => ent hol i j (r i j)).rank + 2*a = t →
      (Matrix.of fun i j : Fin m => ent hol i j (r i j)).rank + a ≤ m →
      c * boxProb p (m+a) (fun i j => i ≤ j ∧ j < m) r ≤
        ex (bern p) (m+a) fun ω => ind ((mat (ent hol) (m+a) ω).rank = t) := by
  have p0 : 0 < 1-q := by linarith
  obtain ⟨c, h0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ d a : ℕ, a ≤ d → c ≤ ∏ j ∈ range a, (1 - q^(d-j)) :=
    euler_product q0 q1
  refine ⟨c, h0, fun m a t p hol p0 p1 pq r hs ht hm => ?_⟩
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ent hol i j (r i j)
  have hm' : M.rank + a ≤ m := hm
  let Q : ℕ → ℕ → Prop := fun i j => i ≤ j ∧ j < m
  have key := fixed_le (n := m+a) (bern_nonneg p0 p1) Q r
    (fun ω => (mat (ent hol) (m+a) ω).rank = t)
    (fun ω => (extend M (fun (i j : Fin (m+a)) => ent hol i j) ω).rank = M.rank + 2*a)
    (fun ω h1 h2 => by
      have e : mat (ent hol) (m+a) ω = extend M (fun (i j : Fin (m+a)) => ent hol i j) ω := by
        ext i j
        simp only [extend, of_apply]
        by_cases h : (i:ℕ) < m ∧ (j:ℕ) < m
        · rw [dif_pos h]
          simp only [mat, of_apply, M]
          by_cases hij : i ≤ j
          · rw [ite_eq_left hij, h1 i j ⟨hij, h.2⟩]
          · rw [ite_eq_right hij, h1 j i ⟨(not_le.1 hij).le, h.1⟩, hs]
            simp only [ent, eq_comm]
        · rw [dif_neg h]; rfl
      rw [e, h2]; exact ht)
  refine le_trans ?_ key
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (boxProb_nonneg p0 p1 _ _ _)
  have hle : M.rank ≤ m := by omega
  have g := available_rank m a (m - M.rank) M (fun i j => by
      simp only [M, of_apply, hs i j, ent, eq_comm]) (by omega) (by omega) q q0 q1
    (fun i j : Fin (m+a) => fixed (bern p) Q r i j)
    (fun i j x => fixed_nonneg (bern_nonneg p0 p1) Q r i j x)
    (fun i j => fixed_sum (bern_sum p) Q r i j) (fun i j => ent hol i j) (fun i j hij hj z => by
      have e : fixed (bern p) Q r i j = bern p i j := by
        funext x; simp only [fixed, Q]; exact ite_eq_right (by omega)
      rw [atom_eq, e, Fintype.sum_bool]
      have hne : (i:ℕ) ≠ j := Fin.val_ne_of_ne hij.ne
      simp only [ent, bern, Bool.false_eq_true, false_and, hne, and_false, not_false_eq_true,
        and_true, if_true, if_false]
      by_cases z1 : (1:ℝ) = z
      · rw [ind_true z1, ind_false (by intro h; linarith)]
        linarith [(le_max_left p (1-p)).trans pq]
      · rw [ind_false z1]
        have := mul_le_of_le_one_right (by linarith : 0 ≤ 1-p) (ind_le_one ((0:ℝ) = z))
        linarith [(le_max_right p (1-p)).trans pq])
  refine (hc (m - M.rank) a (by omega)).trans (g.trans (le_of_eq ?_))
  exact prob_ex (fixed (bern p) Q r) _

end FiniteMath.SymmRate
