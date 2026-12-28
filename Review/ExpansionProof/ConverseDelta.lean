module

public import Review.ExpansionProof.ConverseOutside
public import Review.ExpansionProof.ExpansionAt

@[expose] public section

/-!
# The two discrepancies differ from the unlisted mass by a strict error

The incidence bound uses only occurrences. The point discrepancy also
involves the preceding tail with its original cutoff and entry law.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Expansion

variable {a b h : ℕ} {D : Bool} {T : ℝ} {ρ δ : ℕ → ℝ}

private theorem abs_le_via (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa only [sub_zero] using abs_sub_le x y 0

theorem tail_distance (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b) (hh : h ≤ a+b-1) :
    Below ((1/2 : ℝ)^h) (fun t =>
      |tailDelta D h a b t (ρ t) (δ t) - outside D h a b t (ρ t) (δ t)|) := by
  refine (Below.of_uniform H (incidence_rate h a b ha hb hh T D)).mono ?_
  refine Eventually.of_forall fun t => ?_
  rw [tailDelta, outside_eq_sub, sub_sub_sub_cancel_left]

theorem preceding_tail (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b) :
    Below ((1/2 : ℝ)^(a+b-1))
      (fun t => |tailDelta D (a+b-1) (a+1) (b+1) t (ρ t) (δ t)|) := by
  have hi := tail_distance (h := a+b-1) H (Nat.succ_pos a) (Nat.succ_pos b) (by omega)
  refine (hi.add (preceding_outside H ha hb)).mono ?_
  filter_upwards [outside_nonneg H (a+b-1) (a+1) (b+1)] with t ht
  exact (abs_le_via _ _).trans (add_le_add le_rfl (abs_of_nonneg ht).le)

/-- The subtraction uses the same original rectangular dimensions. -/
theorem pointDelta_succ (D : Bool) (h a b t : ℕ) (r d : ℝ) :
    pointDelta D h a b (t+1) r d =
      tailDelta D h a b (t+1) r d - tailDelta D h (a+1) (b+1) t r d := by
  unfold pointDelta tailDelta
  rw [prob_rank_eq_succ, show t+(a+1) = t+1+a by omega, show t+(b+1) = t+1+b by omega]
  ring

theorem point_distance (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b) :
    Below ((1/2 : ℝ)^(a+b-1)) (fun t =>
      |pointDelta D (a+b-1) a b t (ρ t) (δ t) - outside D (a+b-1) a b t (ρ t) (δ t)|) := by
  have hdist : Below ((1/2 : ℝ)^(a+b-1)) (fun t =>
      |pointDelta D (a+b-1) a b t (ρ t) (δ t) - tailDelta D (a+b-1) a b t (ρ t) (δ t)|) := by
    apply Below.shift (j := 1)
    refine (preceding_tail (H.shift 1) ha hb).mono (Eventually.of_forall fun t => ?_)
    rw [pointDelta_succ, sub_right_comm, sub_self, zero_sub, abs_neg]
  exact (hdist.add (tail_distance H ha hb le_rfl)).mono
    (Eventually.of_forall fun _ => abs_sub_le _ _ _)

/-- A strict perturbation of a probability admits a bounded sequence of
roots. Its strict base test is equivalent to that of the probability. -/
theorem discrepancy_iff_outside (H : Admissible D T ρ δ) {f : ℕ → ℝ}
    (hd : Below ((1/2 : ℝ)^h) (fun t => |f t - outside D h a b t (ρ t) (δ t)|)) :
    expBase b (fun t => |f t|) < (1/2 : ℝ)^h ↔
      Below ((1/2 : ℝ)^h) (fun t => outside D h a b t (ρ t) (δ t)) := by
  have hB : (1/2 : ℝ)^h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : ∀ᶠ t in atTop, |f t| ≤ 2 := by
    obtain ⟨c, hc, hc', he⟩ := hd
    filter_upwards [outside_nonneg H h a b, outside_le_one H h a b, he] with t hn hu ht
    refine (abs_le_via _ (outside D h a b t (ρ t) (δ t))).trans ?_
    rw [abs_of_nonneg hn, show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add (ht.trans (pow_le_one₀ hc.le (hc'.le.trans hB))) hu
  rw [expBase_lt_iff b (by positivity) hB (Eventually.of_forall fun _ => abs_nonneg _) hb]
  constructor
  · intro hf
    refine (hd.add hf).mono (Eventually.of_forall fun t => ?_)
    have he := abs_le_via (outside D h a b t (ρ t) (δ t)) (f t)
    rw [abs_sub_comm] at he
    exact (le_abs_self _).trans he
  · intro hp
    refine (hd.add hp).mono ?_
    filter_upwards [outside_nonneg H h a b] with t ht
    exact (abs_le_via _ _).trans (add_le_add le_rfl (abs_of_nonneg ht).le)

end FiniteMath.Boundary.Converse
end
