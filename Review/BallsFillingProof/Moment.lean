module

public import Review.BallsFillingProof.Words
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Chebyshev's inequality for the row sums of a random filling, and the lower bound. -/

noncomputable section
namespace BallsFill
open Finset
open scoped Classical

variable {H : Type} [Fintype H]

/-- The sum of one letter over all words of weight t. -/
lemma sum_letter (t : ℕ) (i : H) :
    (Fintype.card H : ℝ) * ∑ x ∈ words H t, (val (x i) : ℝ) = t * #(words H t) := by
  have h1 : ∀ k : H, ∑ x ∈ words H t, (val (x k) : ℝ) = ∑ x ∈ words H t, (val (x i) : ℝ) := by
    intro k
    rw [words_swap i k t]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have h2 : ∑ k : H, ∑ x ∈ words H t, (val (x k) : ℝ) = Fintype.card H * ∑ x ∈ words H t, (val (x i) : ℝ) := by
    rw [Finset.sum_congr rfl fun k _ => h1 k]; simp
  rw [← h2, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x hx => show ∑ k, (val (x k) : ℝ) = (t : ℝ) from ?_]
  · simp [mul_comm]
  · have := sum_val x
    rw [mem_words.1 hx] at this
    exact_mod_cast this

lemma val_sq (b : Bool) : (val b : ℝ) ^ 2 = val b := by cases b <;> simp [val]

lemma first_letter [Nonempty H] (t : ℕ) (i : H) :
    ∑ x ∈ words H t, ((val (x i) : ℝ) - t / Fintype.card H) = 0 := by
  have hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have h := sum_letter t i
  rw [Finset.sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  field_simp
  linarith

lemma second_letter [Nonempty H] (t : ℕ) (i : H) :
    ∑ x ∈ words H t, ((val (x i) : ℝ) - t / Fintype.card H) ^ 2 ≤ #(words H t) / 4 := by
  have hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have h := first_letter t i
  set u : ℝ := t / Fintype.card H with hu
  have e : ∀ x : H → Bool, ((val (x i) : ℝ) - u) ^ 2 = (1 - 2 * u) * ((val (x i) : ℝ) - u) + (u - u ^ 2) := by
    intro x; have := val_sq (x i); linear_combination this
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  simp only [sum_const, nsmul_eq_mul, mul_zero, zero_add]
  have : u - u ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h0 : (0 : ℝ) ≤ #(words H t) := Nat.cast_nonneg _
  nlinarith

/-- Mean zero and variance of one row sum, before imposing the row sums. -/
lemma moments [Nonempty H] (i : H) : ∀ {n : ℕ} (t : Fin n → ℕ),
    ∑ y ∈ Fintype.piFinset (fun j => words H (t j)), ∑ j, ((val (y j i) : ℝ) - t j / Fintype.card H) = 0 ∧
    ∑ y ∈ Fintype.piFinset (fun j => words H (t j)), (∑ j, ((val (y j i) : ℝ) - t j / Fintype.card H)) ^ 2 ≤
      n / 4 * #(Fintype.piFinset (fun j => words H (t j))) := by
  intro n
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    obtain ⟨h1, h2⟩ := ih (fun j => t j.succ)
    have hc : (#(Fintype.piFinset (fun j => words H (t j))) : ℝ) =
        #(words H (t 0)) * #(Fintype.piFinset (fun j : Fin n => words H (t j.succ))) := by
      rw [Fintype.card_piFinset, Fintype.card_piFinset, Fin.prod_univ_succ]; push_cast; rfl
    constructor
    · rw [sum_cons]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, h1, sum_const, add_zero]
      rw [← Finset.smul_sum, first_letter]; simp
    · rw [sum_cons]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have e : ∀ x : H → Bool, ∑ z ∈ Fintype.piFinset (fun j : Fin n => words H (t j.succ)),
          ((val (x i) : ℝ) - t 0 / Fintype.card H + ∑ j : Fin n, ((val (z j i) : ℝ) - t j.succ / Fintype.card H)) ^ 2
          = #(Fintype.piFinset (fun j : Fin n => words H (t j.succ))) * ((val (x i) : ℝ) - t 0 / Fintype.card H) ^ 2 +
            ∑ z ∈ Fintype.piFinset (fun j : Fin n => words H (t j.succ)),
              (∑ j : Fin n, ((val (z j i) : ℝ) - t j.succ / Fintype.card H)) ^ 2 := by
        intro x
        simp only [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, h1, sum_const, nsmul_eq_mul, mul_zero, add_zero]
      rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul, hc]
      have h3 := second_letter (t 0) i
      have h4 : (0 : ℝ) ≤ #(words H (t 0)) := Nat.cast_nonneg _
      have h5 : (0 : ℝ) ≤ #(Fintype.piFinset (fun j : Fin n => words H (t j.succ))) := Nat.cast_nonneg _
      have h6 := mul_le_mul_of_nonneg_left h2 h4
      have h7 := mul_le_mul_of_nonneg_left h3 h5
      push_cast
      nlinarith

/-- Vectors with a given sum within distance R of (d, ..., d). -/
lemma box_count [Nonempty H] (d : ℤ) (R : ℕ) (B : Finset (H → ℤ))
    (h1 : ∀ s ∈ B, ∀ i, |s i - d| ≤ R) (h2 : ∀ s ∈ B, ∑ i, s i = Fintype.card H * d) :
    #B ≤ (2 * R + 1) ^ (Fintype.card H - 1) := by
  obtain ⟨i0⟩ := ‹Nonempty H›
  have hc : Fintype.card {i : H // i ≠ i0} = Fintype.card H - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have : #B ≤ #(Fintype.piFinset fun _ : {i : H // i ≠ i0} => Icc (d - R) (d + R)) := by
    refine Finset.card_le_card_of_injOn (fun s i => s i.1) ?_ ?_
    · intro s hs
      simp only [mem_coe, Fintype.mem_piFinset, mem_Icc]
      intro i
      have := abs_le.1 (h1 s hs i.1)
      constructor <;> linarith [this.1, this.2]
    · intro s hs s' hs' h
      have h' : ∀ i, i ≠ i0 → s i = s' i := fun i hi => congrFun h ⟨i, hi⟩
      have e := (h2 s hs).trans (h2 s' hs').symm
      rw [← Finset.add_sum_erase _ _ (mem_univ i0), ← Finset.add_sum_erase _ s' (mem_univ i0),
        Finset.sum_congr rfl fun i hi => h' i (mem_erase.1 hi).1] at e
      funext i
      by_cases hi : i = i0
      · subst hi; linarith
      · exact h' i hi
  refine this.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, prod_const, card_univ, hc]
  congr 1
  omega

/-- The lower bound for the number of fillings with equal row sums. -/
lemma cnt_lower [Nonempty H] {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℕ) (d : ℕ)
    (htot : ∑ j, t j = Fintype.card H * d) :
    (∏ j, ((Fintype.card H).choose (t j) : ℝ)) ≤
      2 * (2 * √(Fintype.card H) + 1) ^ (Fintype.card H - 1) * √n ^ (Fintype.card H - 1) *
        cnt t (fun _ : H => (d : ℤ)) := by
  set h := Fintype.card H with hh
  have hpos : (0 : ℝ) < h := by exact_mod_cast Fintype.card_pos
  set P := Fintype.piFinset (fun j => words H (t j)) with hP
  set σ : (Fin n → H → Bool) → H → ℤ := fun y i => ∑ j, val (y j i) with hσ
  have hcard : (#P : ℝ) = ∏ j, ((h.choose (t j) : ℕ) : ℝ) := by
    rw [hP, Fintype.card_piFinset]; push_cast; simp only [card_words, hh]
  have hdev : ∀ y i, ∑ j, ((val (y j i) : ℝ) - t j / h) = (σ y i : ℝ) - d := by
    intro y i
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    have : (∑ j, (t j : ℝ)) = h * d := by exact_mod_cast htot
    rw [this, hσ]; push_cast; field_simp
  have hvar : ∑ y ∈ P, ∑ i, ((σ y i : ℝ) - d) ^ 2 ≤ h * n / 4 * #P := by
    rw [Finset.sum_comm]
    have e : (h * n / 4 * #P : ℝ) = ∑ _i : H, (n : ℝ) / 4 * #P := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← hh]; ring
    rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    · have := (moments i t).2
      simp only [← hh, hdev] at this
      exact this
  set G := P.filter fun y => ∑ i, ((σ y i : ℝ) - d) ^ 2 ≤ h * n / 2 with hG
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hhalf : (#P : ℝ) ≤ 2 * #G := by
    have h1 : (h * n / 2 : ℝ) * #(P.filter fun y => ¬ ∑ i, ((σ y i : ℝ) - d) ^ 2 ≤ h * n / 2) ≤
        ∑ y ∈ P, ∑ i, ((σ y i : ℝ) - d) ^ 2 := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset (fun y => ¬ ∑ i, ((σ y i : ℝ) - d) ^ 2 ≤ h * n / 2) P)
        fun y _ _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
      rw [mul_comm, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun y hy => ?_
      exact (not_le.1 (mem_filter.1 hy).2).le
    have h2 := Finset.card_filter_add_card_filter_not (s := P) (fun y => ∑ i, ((σ y i : ℝ) - d) ^ 2 ≤ h * n / 2)
    have h3 : (#G : ℝ) + #(P.filter fun y => ¬ ∑ i, ((σ y i : ℝ) - d) ^ 2 ≤ h * n / 2) = #P := by
      have h3 := congrArg (Nat.cast : ℕ → ℝ) h2
      rw [Nat.cast_add] at h3; exact h3
    have h4 := h1.trans hvar
    have h5 : (0 : ℝ) < h * n := by positivity
    have h6 : (h * n : ℝ) * (2 * #(P.filter fun y => ¬ ∑ i, ((σ y i : ℝ) - d) ^ 2 ≤ h * n / 2)) ≤ (h * n) * #P := by linarith
    have h7 := le_of_mul_le_mul_left h6 h5
    linarith
  have hfib : #G ≤ ∑ s ∈ G.image σ, #{y ∈ G | σ y = s} :=
    (Finset.card_eq_sum_card_image σ G).le
  have hsum : ∀ y ∈ P, ∑ i, σ y i = h * d := by
    intro y hy
    rw [hσ, Finset.sum_comm, Finset.sum_congr rfl fun j _ => (sum_val (y j)).trans
      (by rw [mem_words.1 (Fintype.mem_piFinset.1 hy j)] : _ = ((t j : ℕ) : ℤ))]
    exact_mod_cast htot
  have hone : ∀ s ∈ G.image σ, #{y ∈ G | σ y = s} ≤ cnt t (fun _ : H => (d : ℤ)) := by
    intro s hs
    obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hs
    refine le_trans (Finset.card_le_card ?_) (cnt_le_const t d (∑ i, |σ y0 i - d|).toNat (σ y0)
      (Int.self_le_toNat _) (hsum y0 (mem_filter.1 hy0).1))
    intro y hy
    rw [mem_filter] at hy
    rw [mem_filter]
    exact ⟨(mem_filter.1 hy.1).1, fun i => congrFun hy.2 i⟩
  set R := ⌊√(h * n)⌋₊ with hR
  have hbox : #(G.image σ) ≤ (2 * R + 1) ^ (h - 1) := by
    refine box_count (d : ℤ) R _ ?_ ?_
    · intro s hs i
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
      have h1 := (mem_filter.1 hy).2
      have h2 : ((σ y i : ℝ) - d) ^ 2 ≤ h * n := by
        have := Finset.single_le_sum (f := fun i => ((σ y i : ℝ) - d) ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
        have h5 : (0 : ℝ) < h * n := by positivity
        linarith
      have h3 := Real.abs_le_sqrt h2
      have h4 : (((σ y i - d).natAbs : ℕ) : ℝ) ≤ √(h * n) := by
        rw [Nat.cast_natAbs]; push_cast; exact h3
      have h5 := Nat.le_floor h4
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.2 h5
    · intro s hs
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
      exact hsum y (mem_filter.1 hy).1
  have hG2 : #G ≤ (2 * R + 1) ^ (h - 1) * cnt t (fun _ : H => (d : ℤ)) := by
    refine hfib.trans ((Finset.sum_le_card_nsmul _ _ _ hone).trans ?_)
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hbox
  have hG3 : (#G : ℝ) ≤ (2 * R + 1) ^ (h - 1) * cnt t (fun _ : H => (d : ℤ)) := by exact_mod_cast hG2
  have hR2 : (2 * R + 1 : ℝ) ≤ (2 * √h + 1) * √n := by
    have h1 : (R : ℝ) ≤ √(h * n) := Nat.floor_le (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul hpos.le] at h1
    have h2 : (1 : ℝ) ≤ √n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
    nlinarith
  rw [← hcard]
  refine hhalf.trans ?_
  have h8 : (2 * R + 1 : ℝ) ^ (h - 1) ≤ (2 * √h + 1) ^ (h - 1) * √n ^ (h - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hR2 _
  have h9 := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg (α := ℝ) (cnt t (fun _ : H => (d : ℤ))))
  nlinarith

end BallsFill
