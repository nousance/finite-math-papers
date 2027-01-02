module

public import Review.CorankLowProof.Errors

@[expose] public section

/-! # Arrays from the tables of graphs -/

noncomputable section
namespace CorankLow

open Finset
open FiniteMath.Verification.ProductSplit (Stable Clique)
open scoped Classical

variable {r m n k S K : ℕ}

theorem small_tail {t : ℕ} (hr : 16 ≤ r) (h : 2*t + 5 ≤ r) : 8 * r * 2^t ≤ 2^(r-2) := by
  refine (Nat.pow_le_pow_iff_left (n := 2) two_ne_zero).1 ?_
  have a := big_sq r hr
  have b : 2^(2*t) * 32 ≤ 2^r := by
    rw [show 32 = 2^5 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) h
  have c : (2^(r-2))^2 * 16 = 2^r * 2^r := by
    rw [show 16 = 2^4 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have d : (8*r*2^t)^2 * 16 = (32*r^2) * (2^(2*t) * 32) := by rw [pow_mul']; ring
  have := Nat.mul_le_mul a b
  omega

theorem pow_five : ∀ q, 5 ≤ q → 16 * q ≤ 5 * 2^(q-1) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [show q + 1 - 1 = q - 1 + 1 by omega, pow_succ]
    omega

theorem later_nat (hr : 16 ≤ r) (h : Sizes r k S K) (hk : 2 ≤ k) :
    2 * (S * K) + k * 2^(r-2) ≤ 4 * (r-1) * 2^(r-2) := by
  have p := (h.later hk).1
  obtain ⟨q, rfl⟩ : ∃ q, r = q + k := ⟨r - k, by have := h.room; omega⟩
  have hq : 5 ≤ q := by have := h.room; omega
  rw [Nat.add_sub_cancel] at p
  have e : 2^(q-1) * 2^k = 2 * 2^(q+k-2) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  -- `q * k * 2^k` is a small part of `2^(q+k-2)`
  have small : k * q * 2^k * 16 ≤ 5 * k * (2 * 2^(q+k-2)) := by
    have := pow_five q hq
    rw [← e]
    calc k * q * 2^k * 16 = k * 2^k * (16 * q) := by ring
      _ ≤ k * 2^k * (5 * 2^(q-1)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have small2 (h2 : k = 2) : k * q * 2^k * 8 ≤ k * (2 * 2^(q+k-2)) := by
    have : 8 * q ≤ 2^(q-1) := by
      have : ∀ q, 14 ≤ q → 8 * q ≤ 2^(q-1) := by
        intro q hq
        induction q, hq using Nat.le_induction with
        | base => norm_num
        | succ q hq ih => rw [show q + 1 - 1 = q - 1 + 1 by omega, pow_succ]; omega
      exact this q (by omega)
    rw [← e]
    calc k * q * 2^k * 8 = k * 2^k * (8 * q) := by ring
      _ ≤ k * 2^k * 2^(q-1) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  set X := 2^(q+k-2) with hX
  have p' : S * K ≤ q * (2 * X) + k * q * 2^k := by
    refine p.trans (le_of_eq ?_)
    rw [← e]; ring
  have cast : 4 * (q + k - 1) * X + 4 * X = 4 * (q + k) * X := by
    obtain ⟨w, hw⟩ : ∃ w, q + k = w + 1 := ⟨q + k - 1, by omega⟩
    rw [hw, Nat.add_sub_cancel]; ring
  have x0 : 0 < X := by positivity
  rcases Nat.lt_or_ge 2 k with k3 | k2
  · nlinarith [Nat.mul_le_mul_right X (show 3 ≤ k from k3)]
  · obtain rfl : k = 2 := by omega
    have := small2 rfl
    nlinarith

theorem later_max (h : Sizes r k S K) (hk : 2 ≤ k) : S ≤ 2^(r-2) ∧ K ≤ 2^(r-2) := by
  obtain ⟨-, gS, gK⟩ := h.later hk
  have p := h.first
  constructor
  · by_contra! no
    have := Nat.mul_le_mul (show 2^(r-2) + 1 ≤ S from no) (show 2*(r-1) + 1 ≤ K from gK)
    nlinarith
  · by_contra! no
    have := Nat.mul_le_mul (show 2*(r-1) + 1 ≤ S from gS) (show 2^(r-2) + 1 ≤ K from no)
    nlinarith

/-- The weight of the table of a graph, in either orientation. -/
theorem graph_weight (H : Hyp r m n) (h : Sizes r k S K) :
    ((S:ℝ)*K)^m * (K:ℝ)^(n-m) ≤ Real.exp (-(k*m/(4*r))) * Wr' r m n ∧
    ((S:ℝ)*K)^m * (S:ℝ)^(n-m) ≤ Real.exp (-(k*m/(4*r))) * Wr' r m n := by
  have r1 := H.R16
  have b1 := H.B1000
  have hr := H.hr
  have r0 : (0:ℝ) < r := by linarith
  have first : (S:ℝ)*K ≤ 2*(r-1)*(2^(r-2)+1) := by
    have := Nat.cast_le (α := ℝ).2 h.first
    push_cast [show 1 ≤ r by omega] at this
    exact this
  have room := h.room
  rcases Nat.lt_or_ge k 2 with k1 | k2
  · obtain rfl : k = 1 := by have := h.pos; omega
    obtain ⟨hK, t, hS, ht⟩ := h.one rfl
    have tl := Nat.cast_le (α := ℝ).2 (small_tail (t := t) hr (by omega))
    push_cast at tl
    have hS' : (S:ℝ) ≤ (2^(r-2)+1) * (1 + 1/(8*r)) := by
      have a : (S:ℝ) ≤ 2^(r-2) + 2^t := by exact_mod_cast hS
      have b : (2:ℝ)^t ≤ 2^(r-2) * (1/(8*r)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      have : (0:ℝ) < 1/(8*r) := by positivity
      nlinarith
    have hK' : (K:ℝ) ≤ 2*(r-1) - 1 := by
      have := Nat.cast_le (α := ℝ).2 hK
      push_cast [show 1 ≤ 2*(r-1) by omega, show 1 ≤ r by omega] at this
      exact this
    have both : (S:ℝ)*K ≤ (2*(r-1) - 1) * ((2^(r-2)+1) * (1 + 1/(8*r))) := by
      rw [mul_comm]
      exact mul_le_mul hK' hS' (Nat.cast_nonneg _) (by linarith)
    have e : (((1:ℕ):ℝ)*m/(4*r)) = m/(4*r) := by push_cast; ring
    rw [e]
    have p8 : (0:ℝ) < 1/(8*r) := by positivity
    exact ⟨single r1 b1 (by positivity) (by positivity) first both (by nlinarith),
      single r1 b1 (by positivity) (by positivity) first both hS'⟩
  · have a := Nat.cast_le (α := ℝ).2 (later_nat hr h k2)
    push_cast [show 1 ≤ r by omega] at a
    obtain ⟨mS, mK⟩ := later_max h k2
    have mS : (S:ℝ) ≤ 2^(r-2) := by exact_mod_cast mS
    have mK : (K:ℝ) ≤ 2^(r-2) := by exact_mod_cast mK
    have kr : (k:ℝ) ≤ r - 1 := by
      have : k + 1 ≤ r := by omega
      have : (k:ℝ) + 1 ≤ r := by exact_mod_cast this
      linarith
    exact ⟨later r1 b1 (Nat.cast_nonneg _) kr (by positivity) (by positivity) (by linarith) mK,
      later r1 b1 (Nat.cast_nonneg _) kr (by positivity) (by positivity) (by linarith) mS⟩

/-- All graphs, for arrays with `x` rows and `y` columns. -/
theorem graph_sum {x y : ℕ} (w : ℕ → ℝ) (w0 : ∀ k, 0 ≤ w k)
    (hw : ∀ k S K, Sizes r k S K → (S:ℝ)^x * (K:ℝ)^y ≤ w k) :
    cnt (univ.filter fun z : Rows x y => Graphic r z) ≤ ∑ k ∈ Icc 1 r, 2^(r*k) * w k := by
  let G (k : ℕ) (E : Fin k → Fin (r-1) → Bool) : Finset (Rows x y) :=
    if Sizes r k (Fintype.card (Stable (std k E))) (Fintype.card (Clique (std k E))) then
      univ.filter fun z => Built z (bd (std k E)) else ∅
  have hG (k E) : (#(G k E) : ℝ) ≤ 2^(x+y) * w k := by
    by_cases h : Sizes r k (Fintype.card (Stable (std k E))) (Fintype.card (Clique (std k E)))
    · have e : G k E = univ.filter fun z => Built z (bd (std k E)) := ite_eq_left h
      rw [e]
      refine (Nat.cast_le.2 (built_card _)).trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left (hw _ _ _ h) (by positivity)
    · have e : G k E = ∅ := ite_eq_right h
      rw [e, card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (w0 k)
  have sub : (univ.filter fun z : Rows x y => Graphic r z) ⊆
      (Icc 1 r).biUnion fun k => univ.biUnion (G k) := by
    intro z hz
    obtain ⟨k, E, b, s⟩ := (mem_filter.1 hz).2
    refine mem_biUnion.2 ⟨k, mem_Icc.2 ⟨s.pos, by have := s.room; omega⟩,
      mem_biUnion.2 ⟨E, mem_univ _, ?_⟩⟩
    have e : G k E = univ.filter fun z => Built z (bd (std k E)) := ite_eq_left s
    rw [e]
    exact mem_filter.2 ⟨mem_univ _, b⟩
  have num : (#(univ.filter fun z : Rows x y => Graphic r z) : ℝ) ≤
      ∑ k ∈ Icc 1 r, 2^(r*k) * (2^(x+y) * w k) := by
    refine (Nat.cast_le.2 ((card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum fun k _ => card_biUnion_le)))).trans ?_
    push_cast
    refine sum_le_sum fun k _ => ?_
    refine (sum_le_card_nsmul _ _ _ fun E _ => hG k E).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (w0 k))
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  unfold cnt
  rw [div_le_iff₀ (by positivity), sum_mul]
  refine num.trans (le_of_eq (sum_congr rfl fun k _ => by ring))

theorem err_graph (H : Hyp r m n) :
    cnt (univ.filter fun x : Rows m n => Graphic r x) ≤ unit r m * Wr' r m n ∧
    cnt (univ.filter fun x : Rows m n => Graphic r (tr x)) ≤ unit r m * Wr' r m n := by
  have r1 := H.R16
  have r0 : (0:ℝ) < r := by linarith
  have w := Wt_pos (m := m) (g := n-m) r1 H.B1000
  have sl := H.slope
  have tot : ∑ k ∈ Icc 1 r, (2:ℝ)^(r*k) * (Real.exp (-(k*m/(4*r))) * Wr' r m n) ≤
      unit r m * Wr' r m n := by
    have each : ∀ k ∈ Icc 1 r, (2:ℝ)^(r*k) * (Real.exp (-(k*m/(4*r))) * Wr' r m n) ≤
        Real.exp (-(m/r/8 : ℝ)) * Wr' r m n := by
      intro k hk
      have k1 : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.1 hk).1
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ w.le
      refine (mul_le_mul_of_nonneg_right (two_pow_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have e : (k*m/(4*r) : ℝ) = k * (m/r/4) := by field_simp
      rw [e]
      nlinarith
    refine (sum_le_card_nsmul _ _ _ each).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ w.le
    have : (r:ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp (r:ℝ)]
    refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have sp (a b : ℝ) : a^m * b^n = (a*b)^m * b^(n-m) := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' H.hmn]
  constructor
  · refine (graph_sum (fun k => Real.exp (-(k*m/(4*r))) * Wr' r m n)
      (fun k => mul_nonneg (Real.exp_pos _).le w.le) fun k S K h => ?_).trans tot
    rw [sp]
    exact (graph_weight H h).1
  · rw [cnt_tr fun y : Rows n m => Graphic r y]
    refine (graph_sum (fun k => Real.exp (-(k*m/(4*r))) * Wr' r m n)
      (fun k => mul_nonneg (Real.exp_pos _).le w.le) fun k S K h => ?_).trans tot
    rw [mul_comm, sp, mul_comm (K:ℝ)]
    exact (graph_weight H h).2

end CorankLow
