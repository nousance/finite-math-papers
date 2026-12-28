module

public import Review.SymmBiasTemplateProof.Weights

@[expose] public section

/-! # Prescribed entries and marginal laws -/

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmBias
open scoped Classical

/-- The law with the entries in `Q` fixed at `r`. -/
def fixed {κ : Type} (w : ℕ → ℕ → κ → ℝ) (Q : ℕ → ℕ → Prop) (r : ℕ → ℕ → κ) : ℕ → ℕ → κ → ℝ :=
  fun i j x => if Q i j then (if x = r i j then 1 else 0) else w i j x

variable {κ : Type} [Fintype κ]

/-- Prescribing entries costs exactly their probabilities. -/
theorem fixed_le {n : ℕ} {w : ℕ → ℕ → κ → ℝ} (h0 : ∀ i j x, 0 ≤ w i j x) (Q : ℕ → ℕ → Prop)
    (r : ℕ → ℕ → κ) (S S' : (Fin n → Fin n → κ) → Prop)
    (h : ∀ ω, (∀ i j : Fin n, Q i j → ω i j = r i j) → S' ω → S ω) :
    (∏ i : Fin n, ∏ j : Fin n, if Q i j then w i j (r i j) else 1) *
      ex (fixed w Q r) n (fun ω => ind (S' ω)) ≤ ex w n fun ω => ind (S ω) := by
  unfold ex
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have w0 : 0 ≤ ∏ i : Fin n, ∏ j : Fin n, w i j (ω i j) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h0 _ _ _
  by_cases hm : ∀ i j : Fin n, Q i j → ω i j = r i j
  · rw [← mul_assoc]
    have e : (∏ i : Fin n, ∏ j : Fin n, if Q i j then w i j (r i j) else 1) *
        (∏ i : Fin n, ∏ j : Fin n, fixed w Q r i j (ω i j)) =
        ∏ i : Fin n, ∏ j : Fin n, w i j (ω i j) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      by_cases hq : Q i j
      · simp [fixed, hq, hm i j hq]
      · simp [fixed, hq]
    rw [e]
    exact mul_le_mul_of_nonneg_left (ind_mono (h ω hm)) w0
  · push Not at hm
    obtain ⟨i, j, hq, hne⟩ := hm
    have z : ∏ i : Fin n, ∏ j : Fin n, fixed w Q r i j (ω i j) = 0 :=
      prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (by simp [fixed, hq, hne]))
    rw [z, zero_mul, mul_zero]
    exact mul_nonneg w0 (ind_nonneg _)

theorem fixed_sum {w : ℕ → ℕ → κ → ℝ} (h1 : ∀ i j, ∑ x, w i j x = 1) (Q : ℕ → ℕ → Prop)
    (r : ℕ → ℕ → κ) (i j : ℕ) : ∑ x, fixed w Q r i j x = 1 := by
  unfold fixed
  by_cases h : Q i j
  · simp [h]
  · simp [h, h1]

theorem fixed_nonneg {w : ℕ → ℕ → κ → ℝ} (h0 : ∀ i j x, 0 ≤ w i j x) (Q : ℕ → ℕ → Prop)
    (r : ℕ → ℕ → κ) (i j : ℕ) (x : κ) : 0 ≤ fixed w Q r i j x := by
  unfold fixed; split
  · split <;> norm_num
  · exact h0 _ _ _

/-- The marginal law of a leading corner. -/
theorem corner {K : Type} [Field K] {w : ℕ → ℕ → κ → ℝ} (h1 : ∀ i j, ∑ x, w i j x = 1)
    (val : ℕ → ℕ → κ → K) (a m : ℕ) (g : Matrix (Fin a) (Fin a) K → ℝ) :
    ex w (a+m) (fun ω => g ((mat val (a+m) ω).submatrix (Fin.castAdd m) (Fin.castAdd m))) =
      ex w a fun ω => g (mat val a ω) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := ex_succ (w := w) val (n := a+m) (fun i j _ _ => h1 i j)
      (fun M => g (M.submatrix (Fin.castAdd (m+1)) (Fin.castAdd (m+1))))
    refine this.trans (Eq.trans ?_ ih)
    unfold stepEx
    congr 1; funext ω
    have e : ∀ (c : Fin (a+m) → K) (x : K),
        (adj (mat val (a+m) ω) c x).submatrix (Fin.castAdd (m+1)) (Fin.castAdd (m+1)) =
          (mat val (a+m) ω).submatrix (Fin.castAdd m) (Fin.castAdd m) := by
      intro c x; ext i j
      exact adj_cc (mat val (a+m) ω) c x (Fin.castAdd m i) (Fin.castAdd m j)
    simp only [e, ← sum_mul, h1, one_mul]
    exact (by rw [show (∑ c : Fin (a+m) → κ, wt (fun i : Fin (a+m) => w i (a+m)) c) = 1 from
      wt_sum fun j => h1 _ _, one_mul])

theorem prob_ex {n : ℕ} (w : ℕ → ℕ → κ → ℝ) (S : (Fin n → Fin n → κ) → Prop) :
    prob (fun i j : Fin n => w i j) S = ex w n fun ω => ind (S ω) := by
  unfold prob ex ind
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_filter]

theorem rank_sub_le {α β K : Type} [Fintype α] [Fintype β] [Field K] (B : Matrix β β K)
    (f : α → β) : (B.submatrix f f).rank ≤ B.rank := rank_submatrix_le B f f

theorem rank_merge {ι κ' K : Type} [Fintype ι] [Fintype κ'] [Field K]
    (B : Matrix κ' κ' K) (f : ι → κ') (hf : Function.Surjective f) :
    (B.submatrix f f).rank = B.rank := by
  refine le_antisymm (rank_sub_le B f) ?_
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  have : B = (B.submatrix f f).submatrix s s := by
    ext i j; simp [hs i, hs j]
  conv_lhs => rw [this]
  exact rank_sub_le _ _

end FiniteMath.SymmRate
