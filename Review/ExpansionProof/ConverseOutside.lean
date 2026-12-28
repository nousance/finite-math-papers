module

public import Review.ExpansionProof.ConverseLocal
public import Review.ExpansionProof.ExpansionTail

@[expose] public section

/-!
# The unlisted mass and the preceding tail

At deficits a+1 and b+1 the natural cutoff is one quarter of the original
one. Even twice that smaller cutoff leaves a strict gap. The proof at these
deficits uses only the coarse estimate for the square.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Expansion Finset
open scoped Classical

variable {a b h : ℕ} {D : Bool} {R T : ℝ} {ρ δ : ℕ → ℝ}

theorem outside_eq_sub (D : Bool) (h a b t : ℕ) (r d : ℝ) :
    outside D h a b t r d =
      prob r (pos r d) (neg r d) (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) -
      prob r (pos r d) (neg r d) (eitherSide D ((1/2)^h) a b (m := t+a) (l := t+b)) := by
  simp only [outside, unlisted, prob, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hw : eitherSide D ((1/2)^h) a b x
  · simp only [hw, rank_le_of_eitherSide hw]
    simp
  · simp only [hw]
    simp

theorem outside_nonneg (H : Admissible D T ρ δ) (h a b : ℕ) :
    ∀ᶠ t in atTop, 0 ≤ outside D h a b t (ρ t) (δ t) := by
  filter_upwards [H.law] with t ht
  exact prob_nonneg ht.1 ht.2.1 ht.2.2.1 _

theorem outside_le_one (H : Admissible D T ρ δ) (h a b : ℕ) :
    ∀ᶠ t in atTop, outside D h a b t (ρ t) (δ t) ≤ 1 := by
  filter_upwards [H.law] with t ht
  exact prob_le_one ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 _

theorem outside_of_localized (H : Admissible D T ρ δ) (hu : Localized R ρ δ a b)
    (hB : R * (1/2 : ℝ)^(a+b-1) ≤ (1/2)^h) :
    Below ((1/2 : ℝ)^h) (fun t => outside D h a b t (ρ t) (δ t)) := by
  obtain ⟨s, c, hc, hc', ht⟩ := hu
  have hU : Below ((1/2 : ℝ)^h) (fun t =>
      prob (ρ t) (pos (ρ t) (δ t)) (neg (ρ t) (δ t))
        (unlocalized t a b s (m := t+a) (l := t+b))) :=
    ⟨c, hc, hc'.trans_le hB, ht⟩
  have hl := Below.of_uniform H (missed_rate h (a*s) a b T D)
  have hr := Below.of_uniform H (missed_rate h (b*s) b a T D)
  refine (hU.add (hl.add hr)).mono ?_
  filter_upwards [H.law, H.grid, eventually_gt_atTop 0] with t hL hg ht
  rw [outside_eq_sub]
  exact (le_abs_self _).trans (unlisted_le hL.1 hL.2.1 hL.2.2.1 ht hg)

theorem outside_of_square (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b)
    (hsq : Below (1/2) (fun t => sigma (t+1) (ρ t) (δ t))) :
    Below ((1/2 : ℝ)^(a+b-1)) (fun t => outside D (a+b-1) a b t (ρ t) (δ t)) :=
  outside_of_localized H (localized H zero_lt_one (borders_of_square H hsq) a b ha hb)
    (by rw [one_mul])

/-- This bound does not assume a strict square gap. -/
theorem preceding_outside (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b) :
    Below ((1/2 : ℝ)^(a+b-1))
      (fun t => outside D (a+b-1) (a+1) (b+1) t (ρ t) (δ t)) := by
  have hB := borders_relaxed H (by norm_num : (1:ℝ) < 2)
  have hU := localized H (by norm_num) hB (a+1) (b+1) (Nat.succ_pos _) (Nat.succ_pos _)
  refine outside_of_localized H hU ?_
  rw [show a+1+(b+1)-1 = a+b-1+2 by omega, pow_add]
  linarith [show (0:ℝ) ≤ (1/2)^(a+b-1) by positivity]

end FiniteMath.Boundary.Converse
end
