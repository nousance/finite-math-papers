module

public import Review.BallsMiddleProof.Strips
public import Review.BallsMiddleProof.Coarse
public import Review.BallsFiniteSearchProof.Split
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! # The lower side of (9) in the middle range -/

noncomputable section
namespace BallsMid
open Finset BallsMove BallsSw Real
open BallsCor (G F)
open scoped Classical

/-- Independent nonempty balanced choices on both sides. -/
lemma moves_lower {α κ : Type} [Fintype α] [Fintype κ] {s : α → Bool} {A B d : ℕ}
    (hA : #{i | s i = true} = A) (hB : #{i | s i = false} = B) {Y : α → κ → Bool}
    {Z : κ → κ → Bool} (h : Regular (frameTable s Y Z) d) :
    ((A + B).choose A - 1) ^ 2 ≤ #(changes (frameTable s Y Z) d) := by
  have mc : #(changes (frameTable s Y Z) d) = #(univ.filter (Fit (frameTable s Y Z))) := by
    convert moves_card (X := frameTable s Y Z) (d := d) (by convert h)
  rw [mc]
  set N := (sb s (univ : Finset α)).erase ∅ with hN
  have cN : #N = (A + B).choose A - 1 := by
    rw [hN, card_erase_of_mem (mem_sb.mpr ⟨empty_subset _, by simp [Bal]⟩), sb_card s _ true, hA,
      ← card_split s univ true, hA]
    simp only [Bool.not_true]; rw [hB]
  rw [← cN, sq, ← card_product]
  have bal {S : Finset α} (hS : S ∈ N) (t : α ⊕ κ → Bool) (b : Bool)
      (ht : ∀ i, t (.inl i) = xor b (s i)) :
      (S.map .inl : Finset (α ⊕ κ)).Nonempty ∧ Bal t (S.map .inl) := by
    obtain ⟨h1, h2⟩ := mem_erase.mp hS
    refine ⟨by rw [map_nonempty]; exact nonempty_iff_ne_empty.mpr h1, ?_⟩
    have h3 := (bal_xor (s := s) (R := S) b).mpr (mem_sb.mp h2).2
    unfold Bal at h3 ⊢
    rw [filter_map, filter_map, card_map, card_map]
    convert h3 using 3 <;> simp [ht]
  refine card_le_card_of_injOn (fun p => (p.1.map .inl, p.2.map .inl)) ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
    have b1 := bal hp1 (Sum.elim s fun _ => false) false (by simp)
    have b2 := bal hp2 (Sum.elim (fun i => !s i) fun _ => false) true (by simp)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, b1.1, b2.1, _, _, b1.2, b2.2, ?_⟩)
    intro i hi j hj
    obtain ⟨i, -, rfl⟩ := mem_map.mp hi
    obtain ⟨j, -, rfl⟩ := mem_map.mp hj
    change xor (s i) (s j) = (s i == !s j)
    cases s i <;> cases s j <;> rfl
  · intro p _ q _ he
    simp only [Prod.mk.injEq, map_inj] at he
    exact Prod.ext he.1 he.2

lemma lower_count {n d A B : ℕ} (hAB : A + B < n) (hA : A ≤ d) (hB : B ≤ d) (hA' : A + d ≤ n)
    (hB' : B + d ≤ n) (hd : 2 * d ≤ n) (h : ((n : ℝ) - d) * (n - 2 * d) ≤
      ((n : ℝ) - d - A) ^ 2 + ((n : ℝ) - d - B) ^ 2) :
    ∃ X : Board (Fin n), Regular X d ∧ ((A + B).choose A - 1) ^ 2 ≤ #(changes X d) := by
  obtain ⟨c, hc⟩ : ∃ c, n = A + B + (c + 1) := ⟨n - A - B - 1, by omega⟩
  let s : Fin A ⊕ Fin B → Bool := Sum.isLeft
  have s1 : #{i | s i = true} = A := by
    rw [card_split_sum s]; simp [s]
  have s2 : #{i | s i = false} = B := by
    have := card_split s univ true
    rw [s1, card_univ] at this; simp at this; omega
  have nR : (n : ℝ) = A + B + (c + 1) := by rw [hc]; push_cast; ring
  have hAr : (A : ℝ) ≤ d := by exact_mod_cast hA
  have hBr : (B : ℝ) ≤ d := by exact_mod_cast hB
  have hdr : (2 * d : ℝ) ≤ n := by exact_mod_cast hd
  obtain ⟨Y, Z, hr⟩ := construct (κ := Fin (c + 1)) s (d := d) s1 s2 hA hB
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by
      rw [Fintype.card_fin]
      have : (A * (d - B) + B * (d - A) : ℝ) ≤ (c + 1) * d := by
        have e : ((c : ℝ) + 1) * d - (A * (d - B) + B * (d - A)) =
            d * (n - 2 * d) + 2 * ((d - A) * (d - B)) := by rw [nR]; ring
        have p1 : 0 ≤ (d : ℝ) * (n - 2 * d) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have p2 : 0 ≤ ((d : ℝ) - A) * (d - B) := mul_nonneg (by linarith) (by linarith)
        linarith
      rw [← Nat.cast_sub hA, ← Nat.cast_sub hB] at this
      exact_mod_cast this)
    (by
      rw [Fintype.card_fin]
      have : ((c + 1) * d : ℝ) ≤ A * (d - B) + B * (d - A) + (c + 1) ^ 2 := by
        have e : (A * (d - B) + B * (d - A) + (c + 1) ^ 2 : ℝ) - (c + 1) * d =
            ((n : ℝ) - d - A) ^ 2 + ((n : ℝ) - d - B) ^ 2 - ((n : ℝ) - d) * (n - 2 * d) := by
          rw [nR]; ring
        linarith
      rw [← Nat.cast_sub hA, ← Nat.cast_sub hB] at this
      exact_mod_cast this)
  let e : Fin n ≃ (Fin A ⊕ Fin B) ⊕ Fin (c + 1) :=
    (Fintype.equivFinOfCardEq (by simp [hc])).symm
  have hs : BallsFin.Same (fun i j => frameTable s Y Z (e i) (e j)) (frameTable s Y Z) e e :=
    fun i j => rfl
  have hr' := (BallsFin.same_regular hs).mpr (by convert hr)
  refine ⟨_, hr', ?_⟩
  rw [BallsFin.same_changes hs hr']
  convert moves_lower s1 s2 hr

lemma choose_two {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) : 2 ≤ (A + B).choose A := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring, Nat.choose_succ_succ]
  have h1 : 0 < (a + b + 1).choose a := Nat.choose_pos (by omega)
  have h2 : 0 < (a + b + 1).choose (a + 1) := Nat.choose_pos (by omega)
  simp only [Nat.succ_eq_add_one]; omega

/-- Stirling from below. -/
lemma choose_lo {A B n : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hAn : A ≤ n) :
    exp (F A B) ≤ exp 1 ^ 2 * √(n : ℝ) * (A + B).choose A := by
  have e : ((A + B).choose A : ℝ) * (A.factorial * B.factorial) = (A + B).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial A B
    rw [mul_assoc, ← Nat.choose_symm_add] at this; exact_mod_cast this
  have lo := BallsCor.fact_lo (A + B)
  rw [BallsCor.st_ratio hA hB, ← e] at lo
  have ua := BallsCor.fact_hi hA
  have ub := BallsCor.fact_hi hB
  have pa := BallsCor.st_pos A
  have pb := BallsCor.st_pos B
  have A0 : (0 : ℝ) < A := by exact_mod_cast hA
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  have s0 : 0 < √((A + B : ℕ) : ℝ) := sqrt_pos.mpr (by push_cast; positivity)
  have s : √(A : ℝ) * √B ≤ √n * √((A + B : ℕ) : ℝ) := by
    refine mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hAn)) (sqrt_le_sqrt (by push_cast; linarith))
      (sqrt_nonneg _) (sqrt_nonneg _)
  have q : 0 < √((A + B : ℕ) : ℝ) * (BallsCor.st A * BallsCor.st B) := by positivity
  refine le_of_mul_le_mul_right ?_ q
  calc exp (F A B) * (√((A + B : ℕ) : ℝ) * (BallsCor.st A * BallsCor.st B))
      = √((A + B : ℕ) : ℝ) * (exp (F A B) * (BallsCor.st A * BallsCor.st B)) := by ring
    _ ≤ (A + B).choose A * (A.factorial * B.factorial) := lo
    _ ≤ (A + B).choose A * ((exp 1 * √A * BallsCor.st A) * (exp 1 * √B * BallsCor.st B)) := by
        gcongr
    _ = (A + B).choose A * exp 1 ^ 2 * (BallsCor.st A * BallsCor.st B) * (√A * √B) := by ring
    _ ≤ (A + B).choose A * exp 1 ^ 2 * (BallsCor.st A * BallsCor.st B) *
        (√n * √((A + B : ℕ) : ℝ)) := by gcongr
    _ = _ := by ring

/-- The lower side of (9) in the middle range. -/
theorem lower {n d : ℕ} (h : Mid n d) : ∃ X : Board (Fin n), Regular X d ∧
    exp (-20) / 4 * TT n d ≤ #(changes X d) := by
  have n0 := h.n0
  have z1 := h.z1
  have hi := h.hi
  have lo := h.lo
  have n5 : (5 : ℝ) ≤ n := by exact_mod_cast h.n5
  obtain ⟨x, y, hxy, hx, hy, hG⟩ := (BallsArc.two_ends (n : ℝ) h.lo h.hi).1
  rw [sq_sqrt (mul_nonneg (by linarith) (by linarith))] at hxy
  have hG : G n d = 2 * F (n - d - x) (n - d - y) := hG
  have cap {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = ((n : ℝ) - d) * (n - 2 * d)) (hy : (n : ℝ) - 2 * d ≤ y) :
      x ≤ (n - d) / 2 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (((n : ℝ) - d) / 2 - (n - 2 * d))]
  have cx := cap hxy hy
  have cy := cap (by rw [add_comm]; exact hxy) hx
  have fl {u : ℝ} (hu : (n : ℝ) / 4 ≤ u) (hu' : u ≤ d) : ∃ A : ℕ, (A : ℝ) ≤ u ∧ u ≤ A + 1 ∧ 1 ≤ A ∧
      (n : ℝ) / 8 ≤ A ∧ A ≤ d := by
    have u1 : 1 ≤ u := by linarith
    have a1 := Nat.floor_le (show 0 ≤ u by linarith)
    have a2 := (Nat.lt_floor_add_one u).le
    have a3 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast u1)
    have a3' : (1 : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast a3
    refine ⟨⌊u⌋₊, a1, a2, a3, ?_, by exact_mod_cast a1.trans hu'⟩
    linarith
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := fl (u := n - d - x) (by linarith) (by linarith)
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := fl (u := n - d - y) (by linarith) (by linarith)
  have A0 : (0 : ℝ) < A := by exact_mod_cast a3
  have B0 : (0 : ℝ) < B := by exact_mod_cast b3
  have aR : (A : ℝ) ≤ d := by exact_mod_cast a5
  have bR : (B : ℝ) ≤ d := by exact_mod_cast b5
  have hd := h.hd
  obtain ⟨X, hX, hm⟩ := lower_count (n := n) (d := d) (A := A) (B := B) (by omega) a5 b5
    (by omega) (by omega) hd.le (by
      rw [← hxy]
      have := pow_le_pow_left₀ (by linarith : 0 ≤ x) (by linarith : x ≤ n - d - A) 2
      have := pow_le_pow_left₀ (by linarith : 0 ≤ y) (by linarith : y ≤ n - d - B) 2
      linarith)
  refine ⟨X, hX, ?_⟩
  have two := choose_two a3 b3
  have lw := choose_lo (n := n) a3 b3 (by omega)
  set K := (A + B).choose A with hK
  have two' : (2 : ℝ) ≤ K := by exact_mod_cast two
  have hm' : ((K : ℝ) - 1) ^ 2 ≤ #(changes X d) := by
    rw [show (K : ℝ) - 1 = ((K - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    exact_mod_cast hm
  -- rounding
  have T := BallsCor.tangent (u := n - d - x) (v := n - d - y) (by linarith) (by linarith) A0 B0
  have lg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ 4 * a) : log ((a + b) / a) ≤ 4 := by
    have := log_le_sub_one_of_pos (show 0 < (a + b) / a by positivity)
    refine this.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ ha]; linarith
  have g1 := lg A0 B0 (by linarith)
  have g2 := lg B0 A0 (by linarith)
  rw [add_comm (B : ℝ)] at g2
  have p1 : 0 ≤ log (((A : ℝ) + B) / A) :=
    log_nonneg (by rw [one_le_div A0]; linarith)
  have p2 : 0 ≤ log (((A : ℝ) + B) / B) :=
    log_nonneg (by rw [one_le_div B0]; linarith)
  have q1 : (n - d - x - A) * log (((A : ℝ) + B) / A) ≤ 4 := by nlinarith
  have q2 : (n - d - y - B) * log (((A : ℝ) + B) / B) ≤ 4 := by nlinarith
  have GF : G n d - 16 ≤ 2 * F A B := by rw [hG]; linarith
  have sqn : √(n : ℝ) ^ 2 = n := sq_sqrt n0.le
  have main : exp (G n d - 16) ≤ exp 4 * n * (K : ℝ) ^ 2 := by
    calc exp (G n d - 16) ≤ exp (2 * F A B) := exp_le_exp.mpr GF
      _ = exp (F A B) ^ 2 := by rw [two_mul, exp_add, sq]
      _ ≤ (exp 1 ^ 2 * √(n : ℝ) * K) ^ 2 := pow_le_pow_left₀ (exp_pos _).le lw 2
      _ = (exp 1 ^ 2) ^ 2 * √(n : ℝ) ^ 2 * (K : ℝ) ^ 2 := by ring
      _ = _ := by
        rw [sqn, ← pow_mul, ← exp_nat_mul]; norm_num
  have K4 : (K : ℝ) ^ 2 ≤ 4 * ((K : ℝ) - 1) ^ 2 := by nlinarith
  refine le_trans ?_ hm'
  refine le_trans ?_ (show (K : ℝ) ^ 2 / 4 ≤ _ by linarith)
  unfold TT
  have e1 : exp (-20) / 4 * (exp (G n d) / n) = exp (G n d - 16) * exp (-4) / n / 4 := by
    rw [← exp_add, show G n d - 16 + -4 = -20 + G n d by ring, exp_add]; ring
  rw [e1]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [div_le_iff₀ n0]
  calc exp (G n d - 16) * exp (-4) ≤ exp 4 * n * (K : ℝ) ^ 2 * exp (-4) := by gcongr
    _ = (exp 4 * exp (-4)) * n * (K : ℝ) ^ 2 := by ring
    _ = _ := by rw [← exp_add]; norm_num; ring

end BallsMid
