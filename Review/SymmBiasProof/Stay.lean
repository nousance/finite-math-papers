module

public import Review.SymmBiasProof.Grow
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-! # Lemma E: an invertible matrix stays invertible -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset Module Matrix
open scoped Classical

theorem stay_free {κ K : Type} [Fintype κ] [Field K] {w : ℕ → ℕ → κ → ℝ} {val : ℕ → ℕ → κ → K}
    {q : ℝ} {n : ℕ} (q0 : 0 ≤ q) (q1 : q < 1) (h : Col w val q n)
    (hd : ∀ z, ∑ x, w n n x * ind (val n n x = z) ≤ q) {N : Matrix (Fin n) (Fin n) K}
    (hN : IsUnit N) : (1-q)^2 ≤ stepEx w val n (fun A => ind (nul A ≤ 0)) N := by
  have e : (1-q)^2 ≤ 1-q := by nlinarith
  refine e.trans ?_
  unfold stepEx
  calc 1-q = ∑ c : Fin n → κ, wt (fun i : Fin n => w i n) c * (1-q) := by
        rw [← sum_mul, col_one h, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
        (wt_nonneg (w := fun i : Fin n => w i n) (fun i x => h.pos i i.2.le x) c)
      set v : Fin n → K := fun i => val i n (c i)
      calc 1-q ≤ ∑ x, w n n x * ind (¬ val n n x = v ⬝ᵥ (N⁻¹ *ᵥ v)) := by
            simp only [ind_not, mul_sub, mul_one, sum_sub_distrib]
            rw [h.sum n le_rfl]; linarith [hd (v ⬝ᵥ (N⁻¹ *ᵥ v))]
        _ ≤ _ := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ind_mono fun hx => ?_)
            (h.pos n le_rfl x)
          have := rank_adj_unit hN v (val n n x) (sub_ne_zero.2 hx)
          unfold nul; omega

variable {n : ℕ}

theorem inverse_mixed {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit U) (hn : 2 ≤ n)
    (h : (∀ i, U i i = 0) ∨ ∀ i j, i ≠ j → U i j ≠ 0) : ∃ i j, i ≠ j ∧ U⁻¹ i j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hd := (isUnit_iff_isUnit_det U).1 hU
  have e : ∀ i j, U i j * U⁻¹ j j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun (mul_nonsing_inv U hd) i) j
    rw [Matrix.mul_apply, sum_eq_single j, Matrix.one_apply] at this
    · exact this
    · intro k _ hk; rw [hcon k j hk, mul_zero]
    · intro hj; exact absurd (mem_univ _) hj
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have e1 := e b b
  rw [if_pos rfl] at e1
  rcases h with h | h
  · rw [h, zero_mul] at e1; exact zero_ne_one e1
  · have e2 := e a b
    rw [if_neg hab] at e2
    rcases mul_eq_zero.1 e2 with h' | h'
    · exact h a b hab h'
    · rw [h', mul_zero] at e1; exact zero_ne_one e1

theorem mixed_difference (V : Matrix (Fin n) (Fin n) ℝ) (hV : ∀ i j, V i j = V j i)
    (u : Fin n → ℝ) (i j : Fin n) :
    (u + Pi.single i 1 + Pi.single j 1) ⬝ᵥ (V *ᵥ (u + Pi.single i 1 + Pi.single j 1))
      - (u + Pi.single i 1) ⬝ᵥ (V *ᵥ (u + Pi.single i 1))
      - (u + Pi.single j 1) ⬝ᵥ (V *ᵥ (u + Pi.single j 1)) + u ⬝ᵥ (V *ᵥ u) = 2 * V i j := by
  have e : ∀ a b, (Pi.single a (1:ℝ) : Fin n → ℝ) ⬝ᵥ (V *ᵥ Pi.single b 1) = V a b := by
    intro a b; simp [single_dotProduct]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, e]
  rw [hV j i]; ring

/-- The entries of a hollow binary matrix, shifted by `l`. -/
def shiftVal (l : ℝ) (i j : ℕ) (b : Bool) : ℝ := (if i ≠ j ∧ b = true then 1 else 0) - l

theorem stay_shift {q l : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (hl : l = 0 ∨ 1 < l)
    {w : ℕ → ℕ → Bool → ℝ} (h : Col w (shiftVal l) q n) (hn : 2 ≤ n)
    (hw : ∀ i, i < n → ∀ x, 1-q ≤ w i n x) (ω : Fin n → Fin n → Bool)
    (hN : IsUnit (mat (shiftVal l) n ω)) :
    (1-q)^2 ≤ stepEx w (shiftVal l) n (fun A => ind (nul A ≤ 0)) (mat (shiftVal l) n ω) := by
  set N := mat (shiftVal l) n ω with hNdef
  have hN' : ∀ i j, N⁻¹ i j = N⁻¹ j i := by
    have hs : N.IsSymm := by ext i j; exact mat_symm _ _ _ _ _
    have : N⁻¹.IsSymm := hs.inv
    intro i j; exact this.apply j i
  obtain ⟨i, j, hij, hV⟩ := inverse_mixed hN hn (by
    rcases hl with rfl | hl
    · left; intro i; simp [hNdef, mat, shiftVal]
    · right; intro i j hij
      have hij' : (i:ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [hNdef, mat, shiftVal, of_apply]
      split <;> split <;> intro h0 <;> linarith)
  have hwt := few_ge (w := fun i : Fin n => w i n) (fun i x => h.pos i i.2.le x)
    (fun i => h.sum i i.2.le) (q := 1-q) (by linarith) ({i, j}ᶜ : Finset (Fin n))
    (fun i _ x => hw i i.2 x)
    (fun c => ¬ -l = (fun i : Fin n => shiftVal l i n (c i)) ⬝ᵥ
      (N⁻¹ *ᵥ (fun i : Fin n => shiftVal l i n (c i)))) (by
    intro a
    by_contra hcon
    push Not at hcon
    let u : Fin n → ℝ := fun k => shiftVal l k n (merge ({i, j}ᶜ : Finset (Fin n)) a (fun _ => false) k)
    have key : ∀ x y : Bool, (fun k : Fin n => shiftVal l k n
        (merge ({i, j}ᶜ : Finset (Fin n)) a (fun k => if k = i then x else y) k)) =
        u + (if x then Pi.single i 1 else 0) + (if y then Pi.single j 1 else 0) := by
      intro x y
      funext k
      have hk : (k:ℕ) ≠ n := k.2.ne
      by_cases h1 : k = i
      · subst h1
        cases x <;> cases y <;> simp [u, merge, shiftVal, hk, hij] <;> ring
      · by_cases h2 : k = j
        · subst h2
          cases x <;> cases y <;> simp [u, merge, shiftVal, hk, h1] <;> ring
        · cases x <;> cases y <;> simp [u, merge, h1, h2]
    have e1 := hcon fun k => if k = i then true else true
    have e2 := hcon fun k => if k = i then true else false
    have e3 := hcon fun k => if k = i then false else true
    have e4 := hcon fun k => if k = i then false else false
    simp only [key] at e1 e2 e3 e4
    have m := mixed_difference N⁻¹ hN' u i j
    simp only [if_true, Bool.false_eq_true, if_false, add_zero] at e1 e2 e3 e4
    rw [← e1, ← e2, ← e3, ← e4] at m
    apply hV; linarith)
  have hc : Fintype.card (Fin n) - ({i, j}ᶜ : Finset (Fin n)).card = 2 := by
    rw [card_compl, card_pair hij, Fintype.card_fin]; omega
  rw [hc] at hwt
  refine hwt.trans ?_
  unfold stepEx
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg (w := fun i : Fin n => w i n) (fun i x => h.pos i i.2.le x) c)
  have hz : ∀ x, shiftVal l n n x = -l := fun x => by simp [shiftVal]
  simp only [hz]
  rw [← sum_mul, h.sum n le_rfl, one_mul]
  refine ind_mono fun hx => ?_
  have := rank_adj_unit hN (fun i : Fin n => shiftVal l i n (c i)) (-l) (sub_ne_zero.2 hx)
  unfold nul; omega

theorem start_shift {q l : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (hl : l = 0 ∨ 1 < l)
    {w : ℕ → ℕ → Bool → ℝ} (h0 : ∀ i j, i < 2 → j < 2 → ∀ x, 0 ≤ w i j x)
    (h1 : ∀ i j, i < 2 → j < 2 → ∑ x, w i j x = 1) (hw : ∀ x, 1-q ≤ w 0 1 x) :
    1-q ≤ ex w 2 (fun ω => ind (nul (mat (shiftVal l) 2 ω) ≤ 0)) := by
  rw [ex_succ (n := 1) (shiftVal l) h1 (fun A => ind (nul A ≤ 0))]
  have c := ex_const (n := 1) (w := w) (fun i j hi hj => h1 i j (by omega) (by omega)) (1-q)
  rw [← c]
  refine ex_nonneg_mono (fun i j hi hj => h0 i j (by omega) (by omega)) fun ω => ?_
  have hcol : ∀ i : Fin 1, ∀ x, 0 ≤ w i 1 x := fun i x => h0 i 1 (by omega) (by omega) x
  have hwt := few_ge (w := fun i : Fin 1 => w i 1) hcol
    (fun i => h1 i 1 (by omega) (by omega)) (q := 1-q) (by linarith) (∅ : Finset (Fin 1))
    (fun i _ x => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact hw x)
    (fun c => c 0 = true) (fun a => ⟨fun _ => true, by simp [merge]⟩)
  rw [Fintype.card_fin, card_empty, Nat.sub_zero, pow_one] at hwt
  refine hwt.trans ?_
  unfold stepEx
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg hcol c)
  have hz : ∀ x, shiftVal l 1 1 x = -l := fun x => by simp [shiftVal]
  simp only [hz]
  rw [← sum_mul, h1 1 1 (by omega) (by omega), one_mul]
  refine ind_mono fun hx => ?_
  have hu : IsUnit (adj (mat (shiftVal l) 1 ω) (fun i : Fin 1 => shiftVal l i 1 (c i)) (-l)) := by
    rw [isUnit_iff_isUnit_det, det_fin_two, isUnit_iff_ne_zero]
    have a1 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have a2 : (1 : Fin 2) = Fin.last 1 := rfl
    rw [a1, a2, adj_cc, adj_cl, adj_lc, adj_ll]
    simp only [mat, of_apply, shiftVal, hx]
    norm_num
    rcases hl with rfl | hl
    · norm_num
    · intro h; nlinarith
  have := isUnit_iff_rank.1 hu
  unfold nul; omega

end FiniteMath.SymmBias
