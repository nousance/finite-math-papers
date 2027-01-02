module

public import Review.BallsMiddleProof.Table
public import Review.BallsPriceProof.Price
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # The coarse bounds (14) and Lemma A.1 for signed lists -/

noncomputable section
namespace BallsMid
open Finset BallsMove BallsSw Real
open BallsCor (G)
open scoped Classical

variable {n d : ℕ}

/-- R. -/
def rad (n d : ℕ) : ℝ := √(((n : ℝ) - d) * (n - 2 * d))

/-- The facts on the middle range used all the time. -/
structure Mid (n d : ℕ) : Prop where
  lo : (n : ℝ) / 3 < d
  hi : (d : ℝ) < n / 2

namespace Mid
variable (h : Mid n d)
include h

lemma n0 : (0 : ℝ) < n := by
  have := h.lo; have := h.hi
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma hd : 2 * d < n := by
  have : (2 * d : ℝ) < n := by linarith [h.hi]
  exact_mod_cast this

lemma z1 : (1 : ℝ) ≤ n - 2 * d := by
  have : (2 * d + 1 : ℝ) ≤ n := by exact_mod_cast h.hd
  linarith

lemma n5 : 5 ≤ n := by
  have h1 := h.hd
  have h2 : (n : ℝ) < 3 * d := by linarith [h.lo]
  have h2 : n < 3 * d := by exact_mod_cast h2
  omega

lemma sq : rad n d ^ 2 = ((n : ℝ) - d) * (n - 2 * d) :=
  sq_sqrt (mul_nonneg (by linarith [h.hi, h.n0]) (by linarith [h.z1]))

lemma pos : 0 < rad n d := sqrt_pos.mpr (mul_pos (by linarith [h.hi, h.n0]) (by linarith [h.z1]))

lemma n_le : (n : ℝ) ≤ 2 * rad n d ^ 2 := by
  rw [h.sq]; nlinarith [h.z1, h.hi, h.n0]

lemma half_rad : ∃ y, 0 ≤ y ∧ y ^ 2 = rad n d ^ 2 / 2 ∧
    4 * ((n : ℝ) - d - y) * log 2 ≤ G n d := by
  refine ⟨rad n d / √2, div_nonneg h.pos.le (sqrt_nonneg _), ?_, le_max_left _ _⟩
  rw [div_pow, sq_sqrt zero_le_two]

lemma G1 : (4 * ((n : ℝ) - d) - 2.8288 * rad n d) * log 2 ≤ G n d := by
  obtain ⟨y, y0, y1, hy⟩ := h.half_rad
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (log_nonneg one_le_two)) hy
  have : y ≤ 0.7072 * rad n d := by
    refine le_of_sq_le_sq ?_ (by linarith [h.pos])
    nlinarith [sq_nonneg (rad n d)]
  linarith

lemma G2 : (2 * d + (n - d) : ℝ) * log 2 ≤ G n d := by
  obtain ⟨y, y0, y1, hy⟩ := h.half_rad
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (log_nonneg one_le_two)) hy
  have a := h.z1
  have : 4 * y ≤ (n - d) + 2 * (n - 2 * d) := by
    refine le_of_sq_le_sq ?_ (by linarith [h.hi, h.n0])
    rw [mul_pow, y1, h.sq]
    nlinarith [sq_nonneg (((n : ℝ) - d) - 2 * (n - 2 * d))]
  linarith

end Mid

/-- T. -/
def TT (n d : ℕ) : ℝ := exp (G n d) / n

lemma TT_pos (h : Mid n d) : 0 < TT n d := div_pos (exp_pos _) h.n0

lemma exp_eq (h : Mid n d) : exp (G n d) = TT n d * n := by
  unfold TT; have := h.n0.ne'; field_simp

lemma sb_two {γ : Type} (s : γ → Bool) (P : Finset γ) : #(sb s P) ≤ 2 ^ #P := by
  rw [← card_powerset]; exact card_le_card (filter_subset _ _)

lemma Wf_two (σ : V n → Bool) (U : Finset (V n)) : (Wf σ U : ℝ) ≤ exp (log 2 * #U) := by
  have : Wf σ U ≤ 2 ^ #U := by
    rw [← side_card U, pow_add]; exact Nat.mul_le_mul (sb_two _ _) (sb_two _ _)
  rw [mul_comm, exp_nat_mul, exp_log two_pos]; exact_mod_cast this

/-- The first line of (14). -/
lemma coarse_one (h : Mid n d) (σ : V n → Bool) (U : Finset (V n))
    (ht : 4 * rad n d ≤ 4 * d - #U) :
    (Wf σ U : ℝ) ≤ 30 * TT n d * exp (-(1 / 10 * (4 * d - #U))) := by
  set t : ℝ := 4 * d - #U with hT
  have hR := h.pos
  have l1 := log_two_gt_d9
  have l0 := log_two_lt_d9
  have g := h.G1
  have z := h.z1
  have e1 : log 2 * #U ≤ G n d - 1 / 5 * t := by
    have : log 2 * #U = (4 * d - t) * log 2 := by rw [hT]; ring
    rw [this]
    have a : (4 * d - t) * log 2 ≤ (4 * (n - d) - 2.8288 * rad n d - 0.2928 * t) * log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have e2 : (n : ℝ) ≤ 30 * exp (1 / 10 * t) := by
    have q := quadratic_le_exp_of_nonneg (show 0 ≤ 1 / 10 * t by linarith)
    have := h.n_le
    nlinarith
  calc (Wf σ U : ℝ) ≤ exp (log 2 * #U) := Wf_two σ U
    _ ≤ exp (G n d - 1 / 5 * t) := exp_le_exp.mpr e1
    _ = TT n d * exp (-(1 / 5 * t)) * n := by rw [sub_eq_add_neg, exp_add, exp_eq h]; ring
    _ ≤ TT n d * exp (-(1 / 5 * t)) * (30 * exp (1 / 10 * t)) :=
        mul_le_mul_of_nonneg_left e2 (mul_pos (TT_pos h) (exp_pos _)).le
    _ = 30 * TT n d * (exp (-(1 / 5 * t)) * exp (1 / 10 * t)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

lemma choose_small (m a : ℕ) : (m.choose a : ℝ) ≤ 8 ^ a * (9 / 8 : ℝ) ^ m := by
  rcases le_or_gt a m with ha | ha
  · have h := add_pow (1 / 8 : ℝ) 1 m
    have s := single_le_sum (s := range (m + 1))
      (f := fun k => (1 / 8 : ℝ) ^ k * 1 ^ (m - k) * m.choose k) (fun _ _ => by positivity)
      (mem_range.mpr (by omega : a < m + 1))
    rw [← h] at s
    norm_num at s
    calc (m.choose a : ℝ) = 8 ^ a * ((1 / 8) ^ a * m.choose a) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (le_of_eq ?_) s
        norm_num
  · rw [Nat.choose_eq_zero_of_lt ha, Nat.cast_zero]; positivity

/-- The second line of (14). -/
lemma coarse_two (h : Mid n d) (σ : V n → Bool) (U : Finset (V n))
    (hU : ∀ p e, #(cl σ U p e) ≤ d) {p e : Bool} (hs : (#(cl σ U p e) : ℝ) ≤ n / 16) :
    (Wf σ U : ℝ) ≤ 30 * TT n d * exp (-(1 / 10 * n)) := by
  have n0 := h.n0
  have l1 := log_two_gt_d9
  have spl (q : Bool) : #(side U q) = #(cl σ U q e) + #(cl σ U q (!e)) :=
    (card_split σ (side U q) e).symm
  have two (q : Bool) : (#(sb σ (side U q)) : ℝ) ≤ exp (log 2 * (2 * d)) := by
    have a : #(sb σ (side U q)) ≤ 2 ^ (2 * d) :=
      (sb_two _ _).trans (Nat.pow_le_pow_right two_pos (by
        have := spl q; have := hU q e; have := hU q (!e); omega))
    calc (#(sb σ (side U q)) : ℝ) ≤ 2 ^ (2 * d) := by exact_mod_cast a
      _ = _ := by
        rw [mul_comm (log 2), show (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, exp_nat_mul,
          exp_log two_pos]
  have small : (#(sb σ (side U p)) : ℝ) ≤ exp ((3 * log 2 / 16 + 9 / 128) * n) := by
    rw [sb_card σ _ e]
    refine (choose_small _ _).trans ?_
    have m9 : (#(side U p) : ℝ) ≤ 9 / 16 * n := by
      rw [spl p]; push_cast
      have : (#(cl σ U p (!e)) : ℝ) ≤ d := by exact_mod_cast hU p (!e)
      linarith [h.hi]
    have e8 : (8 : ℝ) ^ #{i ∈ side U p | σ i = e} = exp (#(cl σ U p e) * (3 * log 2)) := by
      rw [exp_nat_mul, show 3 * log 2 = (3 : ℕ) * log 2 by norm_num, exp_nat_mul,
        exp_log two_pos]
      norm_num [cl]
    have e9 : (9 / 8 : ℝ) ^ #(side U p) ≤ exp (#(side U p) * (1 / 8)) := by
      rw [exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      have := add_one_le_exp (1 / 8 : ℝ); linarith
    rw [e8]
    refine (mul_le_mul_of_nonneg_left e9 (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hs (show 0 ≤ 3 * log 2 by linarith)
    linarith
  have w : (Wf σ U : ℝ) ≤ exp ((3 * log 2 / 16 + 9 / 128) * n) * exp (log 2 * (2 * d)) := by
    unfold Wf; push_cast
    cases p
    · exact mul_le_mul small (two _) (Nat.cast_nonneg _) (exp_pos _).le
    · rw [mul_comm]; exact mul_le_mul small (two _) (Nat.cast_nonneg _) (exp_pos _).le
  have e2 : (n : ℝ) ≤ 30 * exp (38 / 1000 * n) := by
    have := add_one_le_exp (38 / 1000 * (n : ℝ)); linarith
  have e1 : (3 * log 2 / 16 + 9 / 128) * n + log 2 * (2 * d) ≤ G n d - 138 / 1000 * n := by
    have := h.G2
    have q : (n : ℝ) / 2 ≤ n - d := by linarith [h.hi]
    have := mul_le_mul_of_nonneg_right q (show 0 ≤ log 2 by linarith)
    nlinarith
  calc (Wf σ U : ℝ) ≤ exp ((3 * log 2 / 16 + 9 / 128) * n) * exp (log 2 * (2 * d)) := w
    _ ≤ exp (G n d - 138 / 1000 * n) := by rw [← exp_add]; exact exp_le_exp.mpr e1
    _ = TT n d * exp (-(138 / 1000 * n)) * n := by rw [sub_eq_add_neg, exp_add, exp_eq h]; ring
    _ ≤ TT n d * exp (-(138 / 1000 * n)) * (30 * exp (38 / 1000 * n)) :=
        mul_le_mul_of_nonneg_left e2 (mul_pos (TT_pos h) (exp_pos _)).le
    _ = 30 * TT n d * (exp (-(138 / 1000 * n)) * exp (38 / 1000 * n)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

/-- The conflicts within a list, as pairs of a row and a column. -/
def edges (X : Board (Fin n)) (σ : V n → Bool) (L : Finset (V n)) : Finset (V n × V n) :=
  {m ∈ side L false ×ˢ side L true | Kf X σ m.1 m.2}

/-- Lemma A.1. -/
lemma price_list {X : Board (Fin n)} (hX : Regular X d) (h : Mid n d) (σ : V n → Bool)
    (L : Finset (V n)) (hL : ∀ p e, n ≤ 32 * #(cl σ L p e)) (hL' : ∀ p e, #(cl σ L p e) ≤ d)
    (ht : 4 * (d : ℝ) - #L < 8 * rad n d) :
    (Wf σ L : ℝ) ≤ 64 * exp 1 ^ 2 * TT n d *
      exp (10 * #(edges X σ L) / rad n d - out X L / (100 * rad n d)) := by
  let A (p e : Bool) : Finset (Fin n) := {i | (p, i) ∈ L ∧ σ (p, i) = e}
  have cA (p e : Bool) : #(A p e) = #(cl σ L p e) := by
    rw [← card_image_of_injective (A p e) (f := fun i => ((p, i) : V n))
      (fun a b h => by simpa using h)]
    congr 1; ext ⟨q, i⟩
    simp only [A, cl, side, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
  have dj (p : Bool) : Disjoint (A p true) (A p false) := by
    rw [disjoint_left]; intro i hi hj
    simp only [A, mem_filter] at hi hj; rw [hi.2.2] at hj; simp at hj
  have sd (p : Bool) : #(side L p) = #(A p true) + #(A p false) := by
    rw [cA, cA]; exact (card_split σ (side L p) true).symm
  have key := BallsCor.price hX h.lo h.hi (dj false) (dj true) (by
    intro S hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    have g (p e : Bool) : (n : ℝ) / 32 ≤ #(A p e) ∧ #(A p e) ≤ d := by
      rw [cA]
      have : (n : ℝ) ≤ 32 * #(cl σ L p e) := by exact_mod_cast hL p e
      exact ⟨by linarith, hL' p e⟩
    rcases hS with rfl | rfl | rfl | rfl <;> exact g _ _) (by
    have : (#L : ℝ) = #(A false true) + #(A false false) + #(A true true) + #(A true false) := by
      rw [← side_card L, sd, sd]; push_cast; ring
    rw [this] at ht; unfold rad at ht; exact ht)
  have eW : Wf σ L = (#(A false true) + #(A false false)).choose #(A false true) *
      (#(A true true) + #(A true false)).choose #(A true false) := by
    unfold Wf
    rw [sb_card σ _ true, sb_card σ (side L true) false, sd, sd, cA, cA, cA, cA]; rfl
  rw [eW]
  refine key.trans ?_
  have eO : BallsCor.outside X (A false true) (A false false) (A true true) (A true false) =
      out X L := by
    unfold BallsCor.outside out
    congr 1; ext c
    simp only [A, mem_filter, mem_univ, true_and, mem_union]
    cases σ (false, c.1) <;> cases σ (true, c.2) <;> simp
  have eC : BallsCor.conflicts X (A false true) (A false false) (A true true) (A true false) ≤
      #(edges X σ L) := by
    unfold BallsCor.conflicts
    rw [← card_union_of_disjoint (by
      rw [disjoint_left]; intro c h1 h2
      have a1 := (mem_filter.mp h1).2
      have a2 := (mem_filter.mp h2).2
      rw [a1] at a2; simp at a2)]
    refine card_le_card_of_injOn (fun c => ((false, c.1), (true, c.2))) ?_ ?_
    · intro c hc
      simp only [A, coe_union, Set.mem_union, mem_coe, mem_filter, mem_union, mem_product, mem_univ,
        true_and] at hc
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨?_, rfl⟩,
        mem_filter.mpr ⟨?_, rfl⟩⟩, ?_, ?_⟩) <;> simp only [entry]
      all_goals rcases hc with ⟨⟨⟨a, b⟩, a', b'⟩ | ⟨⟨a, b⟩, a', b'⟩, c⟩ | ⟨⟨⟨a, b⟩, a', b'⟩ |
        ⟨⟨a, b⟩, a', b'⟩, c⟩ <;> first | exact a | exact a' | simp [b, b', c]
    · intro c _ c' _ h
      simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
  rw [eO]
  have := h.pos
  have eC' : (BallsCor.conflicts X (A false true) (A false false) (A true true) (A true false) : ℝ)
    ≤ #(edges X σ L) := by exact_mod_cast eC
  unfold TT
  change _ ≤ 64 * exp 1 ^ 2 * (exp (G n d) / n) * exp (10 * #(edges X σ L) / rad n d -
    out X L / (100 * rad n d))
  change 64 * exp 1 ^ 2 * (exp (G n d) / n) * exp (10 * _ / rad n d - _ / (100 * rad n d)) ≤ _
  have P : 0 ≤ 64 * exp 1 ^ 2 * (exp (G n d) / n) := by positivity
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_right ?_ _)) P
  gcongr

end BallsMid
