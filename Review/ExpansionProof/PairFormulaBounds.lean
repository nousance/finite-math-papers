module

public import Review.ExpansionProof.PairFormulaLoss

@[expose] public section

/-!
# Finite bounds for singularity, corank one and column pairs

The upper bound counts all prescribed pairs. The lower bound uses just the
disjoint events with a regular deletion. The difference also covers every
matrix of corank at least two.
-/

noncomputable section
namespace FiniteMath.Boundary.Pairs

open Finset
open scoped Classical

variable {m n : ℕ} {ρ δ : ℝ}

private theorem add_prob_le (h : Small ρ δ) {E F G : Sample m n → Prop}
    (hd : ∀ x, E x → ¬ F x) (hg : ∀ x, E x ∨ F x → G x) :
    prob ρ (pos ρ δ) (neg ρ δ) E + prob ρ (pos ρ δ) (neg ρ δ) F ≤
      prob ρ (pos ρ δ) (neg ρ δ) G := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases he : E x
  · simp [he, hd x he, hg x (Or.inl he)]
  by_cases hf : F x
  · simp [he, hf, hg x (Or.inr hf)]
  simp only [ite_eq_right he, ite_eq_right hf, zero_add]
  split
  · exact weight_nonneg h.hr h.hp h.hb _
  · exact le_rfl

theorem square_upper (h : Small ρ δ) (n : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
      ((mat x).map (Int.castRingHom ℝ)).rank < n) ≤
      2 * main ρ δ n n + (exception ρ δ n + 2 * n * (1/4 : ℝ)^n) := by
  let E := fun x : Sample n n => zeroCol x ∨ hasColPair x
  have hs : prob ρ (pos ρ δ) (neg ρ δ) E ≤ (n : ℝ) * (1/4)^n + main ρ δ n n :=
    (prob_or_le h.hr h.hp h.hb zeroCol hasColPair).trans (add_le_add
      ((prob_zeroCol h n n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h.hr h.hz n) (Nat.cast_nonneg _))) (prob_colPair_le_main h n n))
  have hf : prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n => ¬ pairFree x) ≤
      2 * ((n : ℝ) * (1/4)^n + main ρ δ n n) := by
    rw [prob_congr not_pairFree, two_mul]
    refine (prob_or_le h.hr h.hp h.hb E (fun x => E (transpose x))).trans ?_
    rw [prob_transpose E]
    exact add_le_add hs hs
  refine (prob_mono h.hr h.hp h.hb ?_).trans ((prob_or_le h.hr h.hp h.hb
    (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x)
    (fun x => ¬ pairFree x)).trans ((add_le_add le_rfl hf).trans_eq ?_))
  · intro x hx
    by_cases he : pairFree x
    · exact Or.inl ⟨fun hfull => hx.ne ((full_iff_real_rank_eq _).mp hfull), he⟩
    · exact Or.inr he
  · unfold exception
    ring

theorem square_lower (h : Small ρ δ) (he : exception ρ δ n ≤ (3/5)^n) :
    2 * main ρ δ (n+1) (n+1) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n+1) (n+1) =>
        ((mat x).map (Int.castRingHom ℝ)).rank = n) + 2 * loss n := by
  let E := fun x : Sample (n+1) (n+1) => hasGood x
  have hp := main_le_prob_add_loss h he (Nat.le_succ n) le_rfl
  have hd : prob ρ (pos ρ δ) (neg ρ δ) E +
      prob ρ (pos ρ δ) (neg ρ δ) (fun x => E (transpose x)) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n+1) (n+1) =>
        ((mat x).map (Int.castRingHom ℝ)).rank = n) := by
    apply add_prob_le h
    · exact fun _ hx hy => hasGood_no_row_pair hx (hasGood_pair hy)
    · rintro x (hx | hx)
      · exact hasGood_rank hx
      · have hr := hasGood_rank hx
        rwa [mat_transpose, Matrix.transpose_map, Matrix.rank_transpose] at hr
  rw [prob_transpose E] at hd
  unfold E at hd
  linarith only [hp, hd]

/-- The upper error pays for a zero line or the pair-free singular event.
The lower error is twice the one-sided loss at size n. -/
def error (n : ℕ) (e : ℝ) : ℝ :=
  2 * loss n + (e + 2 * ((n : ℝ) + 1) * (1/4 : ℝ)^(n+1))

theorem square_bounds (h : Small ρ δ) (hn : 1 ≤ n)
    (he : exception ρ δ n ≤ (3/5)^n) {e a : ℝ}
    (he' : exception ρ δ (n+1) ≤ e) (ha : error n e ≤ a) :
    |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n+1) (n+1) =>
      ((mat x).map (Int.castRingHom ℝ)).rank < n+1) -
      2 * main ρ δ (n+1) (n+1)| ≤ a ∧
    |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n+1) (n+1) =>
      ((mat x).map (Int.castRingHom ℝ)).rank = n) -
      2 * main ρ δ (n+1) (n+1)| ≤ a ∧
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n+1) (n+1) =>
      ((mat x).map (Int.castRingHom ℝ)).rank ≤ n+1-2) ≤ a := by
  have hu := square_upper h (n+1)
  rw [Nat.cast_add, Nat.cast_one] at hu
  have hl := square_lower h he
  have hd : prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n+1) (n+1) =>
      ((mat x).map (Int.castRingHom ℝ)).rank = n) +
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n+1) (n+1) =>
      ((mat x).map (Int.castRingHom ℝ)).rank ≤ n+1-2) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (n+1) (n+1) =>
      ((mat x).map (Int.castRingHom ℝ)).rank < n+1) :=
    add_prob_le h (by intros; omega) (by intros; omega)
  have ht := prob_nonneg h.hr h.hp h.hb (fun x : Sample (n+1) (n+1) =>
      ((mat x).map (Int.castRingHom ℝ)).rank ≤ n+1-2)
  have he₀ : 0 ≤ e := (prob_nonneg h.hr h.hp h.hb _).trans he'
  have hl₀ : 0 ≤ loss n := by unfold loss; positivity
  have hz : 0 ≤ 2 * ((n : ℝ)+1) * (1/4 : ℝ)^(n+1) := by positivity
  unfold error at ha
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

theorem rect_bounds (h : Small ρ δ) (he : exception ρ δ n ≤ (3/5)^n) :
    |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n (n+1) =>
      full (mat x) ∧ hasColPair x) - main ρ δ n (n+1)| ≤ loss n := by
  let E := fun x : Sample n (n+1) => full (mat x) ∧ hasColPair x
  have hl : main ρ δ n (n+1) ≤ prob ρ (pos ρ δ) (neg ρ δ) E + loss n := by
    refine (main_le_prob_add_loss h he le_rfl (Nat.le_succ n)).trans
      (add_le_add (prob_mono h.hr h.hp h.hb ?_) le_rfl)
    exact fun _ hx => ⟨(full_iff_real_rank_eq _).mpr (hasGood_rank hx), hasGood_pair hx⟩
  have hu : prob ρ (pos ρ δ) (neg ρ δ) E ≤ main ρ δ n (n+1) :=
    (prob_mono h.hr h.hp h.hb (fun _ hx => hx.2)).trans (prob_colPair_le_main h n (n+1))
  have hp : 0 ≤ loss n := by unfold loss; positivity
  unfold E at hl hu
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end FiniteMath.Boundary.Pairs
end
