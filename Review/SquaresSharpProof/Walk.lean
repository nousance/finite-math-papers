module

public import Review.SquaresAtomsProof.Count
public import Review.SquaresAtomsProof.Column

@[expose] public section

/-! # The random coefficients of the description -/

noncomputable section
namespace SquaresSh
open Finset SquaresAt
open scoped Classical

variable {n q : ℕ}

/-- The values 0, 1, -1. -/
def sg (a : Fin 3) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1
/-- The law of the difference of two bits of mean 1/4. -/
def xi (a : Fin 3) : ℝ := if a = 0 then 5 / 8 else 3 / 16

lemma sg_abs (a : Fin 3) : |sg a| ≤ 1 := by unfold sg; split_ifs <;> simp
lemma xi_nonneg (a : Fin 3) : 0 ≤ xi a := by unfold xi; split_ifs <;> norm_num
lemma xi_sum : ∑ a, xi a = 1 := by simp [xi, Fin.sum_univ_three]; norm_num

lemma words_sum : ∑ ε : Fin n → Fin 3, ∏ j, xi (ε j) = 1 := by
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin 3))) (fun _ a => xi a)).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]; simp only [xi_sum, prod_const_one]

lemma xi_char [NeZero q] (x : ZMod q) : ∑ a, (xi a : ℂ) * ch ((sg a : ZMod q) * x) = (ph x : ℂ) := by
  have e2 : ch (-x) = (starRingEnd ℂ) (ch x) := by
    show (ZMod.stdAddChar (-x) : ℂ) = (starRingEnd ℂ) (ZMod.stdAddChar x)
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have e0 : ch (0 : ZMod q) = 1 := AddChar.map_zero_eq_one _
  have a := Complex.add_conj (ch x)
  rw [Fin.sum_univ_three]
  have s0 : sg 0 = 0 := by simp [sg]
  have s1 : sg 1 = 1 := by simp [sg]
  have s2 : sg 2 = -1 := by simp [sg]
  have x0 : xi 0 = 5 / 8 := by simp [xi]
  have x1 : xi 1 = 3 / 16 := by simp [xi]
  have x2 : xi 2 = 3 / 16 := by simp [xi]
  rw [s0, s1, s2, x0, x1, x2]
  push_cast
  rw [zero_mul, one_mul, neg_one_mul, e0, e2]
  unfold ph
  push_cast at a ⊢
  linear_combination (3 / 16 : ℂ) * a

/-- The probability that the random sum over I hits t. -/
theorem hit_prob [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) (t : ZMod q) :
    hit I v t = ∑ ε : Fin n → Fin 3, if ∑ j ∈ I, (sg (ε j) : ZMod q) * v j = t then ∏ j, xi (ε j) else 0 := by
  let m : Fin n → ZMod q := fun j => if j ∈ I then v j else 0
  have sm : ∀ ε : Fin n → Fin 3, ∑ j ∈ I, (sg (ε j) : ZMod q) * v j = ∑ j, (sg (ε j) : ZMod q) * m j := by
    intro ε
    simp only [m, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter]
  have cx : ((∑ ε : Fin n → Fin 3, if ∑ j ∈ I, (sg (ε j) : ZMod q) * v j = t then ∏ j, xi (ε j) else 0 : ℝ) : ℂ) =
      1 / q * ∑ z : ZMod q, ch (-(z * t)) * ((∏ i ∈ I, ph (z * v i) : ℝ) : ℂ) := by
    have each : ∀ ε : Fin n → Fin 3, ((if ∑ j ∈ I, (sg (ε j) : ZMod q) * v j = t then ∏ j, xi (ε j) else 0 : ℝ) : ℂ) =
        1 / q * ∑ z : ZMod q, ch (-(z * t)) * ∏ j, ((xi (ε j) : ℂ) * ch ((sg (ε j) : ZMod q) * (z * m j))) := by
      intro ε
      have e : ((if ∑ j ∈ I, (sg (ε j) : ZMod q) * v j = t then ∏ j, xi (ε j) else 0 : ℝ) : ℂ) = (if ∑ j ∈ I, (sg (ε j) : ZMod q) * v j = t then (1 : ℂ) else 0) * ∏ j, (xi (ε j) : ℂ) := by
        split_ifs <;> simp
      rw [e, indicator, mul_assoc, sum_mul, sm]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      have a : z * (∑ j, (sg (ε j) : ZMod q) * m j - t) = -(z * t) + ∑ j, (sg (ε j) : ZMod q) * (z * m j) := by
        rw [mul_sub, mul_sum, sub_eq_add_neg, add_comm]; congr 1; exact sum_congr rfl fun j _ => by ring
      rw [a, AddChar.map_add_eq_mul, char_sum, prod_mul_distrib]; ring
    rw [Complex.ofReal_sum]
    simp only [each]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum]
    congr 1
    have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin 3))) (fun j a => (xi a : ℂ) * ch ((sg a : ZMod q) * (z * m j)))).symm
    rw [Fintype.piFinset_univ] at h
    rw [h]
    simp only [xi_char]
    rw [← Complex.ofReal_prod]
    congr 1
    rw [← prod_subset (subset_univ I)]
    · exact prod_congr rfl fun j hj => by simp only [m, ite_eq_left hj]
    · intro j _ hj
      simp only [m, ite_eq_right hj, mul_zero]
      rw [ph_eq]; simp [SquaresAt.dist]
  have h := congrArg Complex.re cx
  rw [Complex.ofReal_re] at h
  rw [h]
  unfold hit
  have r : ∀ x : ℂ, (1 / (q : ℂ) * x).re = 1 / (q : ℝ) * x.re := by
    intro x
    have : (1 / (q : ℂ)) = ((1 / q : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [r, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.re_mul_ofReal]
  congr 1
  rw [re_char, re_char, SquaresAt.dist_neg]

/-- The coefficients of the description. -/
def Fm (I K : Finset (Fin n)) (b : Fin n) (G : Fin n → Fin n → Fin 3) (i j : Fin n) : ℤ :=
  if i ∈ K then (if i = j then 1 else 0) else if i = b then 0 else if j ∈ I then sg (G i j) else 0

lemma Fm_abs (I K : Finset (Fin n)) (b : Fin n) (G : Fin n → Fin n → Fin 3) (i j : Fin n) : |Fm I K b G i j| ≤ 1 := by
  unfold Fm; split_ifs <;> first | exact sg_abs _ | simp

/-- The law of the coefficients. -/
def lawG (G : Fin n → Fin n → Fin 3) : ℝ := ∏ i, ∏ j, xi (G i j)

lemma lawG_nonneg (G : Fin n → Fin n → Fin 3) : 0 ≤ lawG G := prod_nonneg fun _ _ => prod_nonneg fun _ _ => xi_nonneg _

lemma lawG_sum : ∑ G : Fin n → Fin n → Fin 3, lawG G = 1 := by
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin n → Fin 3))) (fun _ ε => ∏ j, xi (ε j))).symm
  rw [Fintype.piFinset_univ] at h
  unfold lawG
  rw [h]; simp only [words_sum, prod_const_one]

/-- The chance that the random coefficients reproduce w. -/
theorem success [NeZero q] {I K : Finset (Fin n)} {b : Fin n} (hb : b ∉ K) (hI : ∀ j ∈ I, j ≠ b → j ∈ K) {w : Fin n → ZMod q} (wb : w b = 0) {r : ℝ} (r0 : 0 ≤ r)
    (h : ∀ i, i ∉ K → i ≠ b → r ≤ hit I w (w i)) :
    r ^ (n - 1 - #K) ≤ ∑ G : Fin n → Fin n → Fin 3, if (∀ i, ∑ j ∈ K, (Fm I K b G i j : ZMod q) * w j = w i) then lawG G else 0 := by
  let hh : Fin n → (Fin n → Fin 3) → ℝ := fun i ε => if i ∈ K ∨ i = b ∨ ∑ j ∈ I, (sg (ε j) : ZMod q) * w j = w i then ∏ j, xi (ε j) else 0
  have x0 : ∀ ε : Fin n → Fin 3, 0 ≤ ∏ j, xi (ε j) := fun ε => prod_nonneg fun _ _ => xi_nonneg _
  have pt : ∀ G : Fin n → Fin n → Fin 3, ∏ i, hh i (G i) ≤ if (∀ i, ∑ j ∈ K, (Fm I K b G i j : ZMod q) * w j = w i) then lawG G else 0 := by
    intro G
    by_cases all : ∀ i, i ∈ K ∨ i = b ∨ ∑ j ∈ I, (sg (G i j) : ZMod q) * w j = w i
    · have ok : ∀ i, ∑ j ∈ K, (Fm I K b G i j : ZMod q) * w j = w i := by
        intro i
        by_cases hi : i ∈ K
        · simp only [Fm, ite_eq_left hi]
          rw [sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj)]; simp) (fun h => absurd hi h)]; simp
        by_cases ib : i = b
        · simp only [Fm, ite_eq_right hi, ite_eq_left ib]; rw [ib, wb]; simp
        simp only [Fm, ite_eq_right hi, ite_eq_right ib]
        have e := ((all i).resolve_left hi).resolve_left ib
        rw [← e]
        calc _ = ∑ j ∈ K, if j ∈ I then (sg (G i j) : ZMod q) * w j else 0 := sum_congr rfl fun j _ => by split_ifs <;> simp
          _ = ∑ j, if j ∈ I then (sg (G i j) : ZMod q) * w j else 0 := by
              refine sum_subset (subset_univ K) fun j _ hj => ?_
              split_ifs with h
              · by_cases jb : j = b
                · rw [jb, wb, mul_zero]
                · exact absurd (hI j h jb) hj
              · rfl
          _ = _ := by rw [sum_ite_mem, univ_inter]
      rw [ite_eq_left ok]
      exact le_of_eq (prod_congr rfl fun i _ => ite_eq_left (all i))
    · push Not at all
      obtain ⟨i, h1, h2, h3⟩ := all
      rw [prod_eq_zero (mem_univ i) (ite_eq_right (by rintro (h | h | h); exacts [h1 h, h2 h, h3 h]))]
      split_ifs; exacts [lawG_nonneg G, le_rfl]
  refine le_trans ?_ (sum_le_sum fun G _ => pt G)
  have e := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin n → Fin 3))) (fun i ε => hh i ε)).symm
  rw [Fintype.piFinset_univ] at e
  rw [e]
  have c : #((univ : Finset (Fin n)) \ insert b K) = n - 1 - #K := by
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hb, card_univ, Fintype.card_fin]; omega
  rw [← c, ← prod_const]
  calc _ = ∏ i, if i ∈ insert b K then 1 else r := by
        rw [prod_ite, prod_const_one, one_mul]
        refine prod_congr ?_ fun _ _ => rfl
        ext i; simp
    _ ≤ _ := by
        refine prod_le_prod₀ (fun i _ => by split_ifs; exacts [zero_le_one, r0]) fun i _ => ?_
        by_cases hi : i ∈ insert b K
        · rw [ite_eq_left hi]
          have : ∀ ε, hh i ε = ∏ j, xi (ε j) := fun ε => ite_eq_left (by rcases mem_insert.1 hi with h | h; exacts [Or.inr (Or.inl h), Or.inl h])
          simp only [this, words_sum]; exact le_rfl
        · rw [ite_eq_right hi]
          rw [mem_insert, not_or] at hi
          refine (h i hi.2 hi.1).trans (le_of_eq ?_)
          rw [hit_prob]
          refine sum_congr rfl fun ε _ => ?_
          simp only [hh, hi.1, hi.2, false_or]

end SquaresSh
