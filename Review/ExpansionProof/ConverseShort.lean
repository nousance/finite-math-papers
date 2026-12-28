module

public import Review.ExpansionProof.ConverseDefs
public import Review.ExpansionProof.CoarseLocalization
public import Review.ExpansionProof.Deletion
public import Review.ExpansionProof.Head

@[expose] public section

/-! # Removing short dependencies from the pair-free singular event -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Finset Filter
open scoped Classical

variable {n t S : ℕ} {r d c T : ℝ} {ρ δ : ℕ → ℝ} {D : Bool}

def shortRows (S : ℕ) (x : Sample n n) : Prop := pairFree x ∧ rowLocal 1 S x

theorem shortRows_le (hn : 1 ≤ n) (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : |d| ≤ 1/2)
    (hc : 0 ≤ c) (hh : ∀ I : Finset (Fin n), I.card ≤ S →
      prob r (pos r d) (neg r d) (fun x : Sample n n => pairFree x ∧ ¬independentRows I x)
        ≤ c^n) :
    prob r (pos r d) (neg r d) (shortRows S (n := n)) ≤
      ((S:ℝ)+2) * (n:ℝ)^S * c^n := by
  let E (I : Finset (Fin n)) (x : Sample n n) := pairFree x ∧ ¬independentRows I x
  refine Coarse.sum_heads hn hr hr' hd hc S (shortRows S) E hh ?_
  have hfalse : (fun x => shortRows S x ∧ ¬∃ I, I.card ≤ S ∧ E I x) = fun _ => False := by
    ext x
    apply iff_false_intro
    rintro ⟨⟨hpair, I, hI, hdef⟩, h⟩
    rw [one_mul] at hI
    refine h ⟨I, hI, hpair, ?_⟩
    intro hi
    let A := (realMat x).submatrix (fun i : ↥I => i.val) id
    have hli : LinearIndependent ℝ A.row := hi
    have he : A.rank = I.card := hli.rank_matrix.trans (Fintype.card_coe I)
    change A.rank + 1 ≤ I.card at hdef
    omega
  rw [hfalse, prob_false]
  exact pow_nonneg hc _

/-- The singular square can be restricted to the unbordered event at a
cost of two copies of the one-sided short-row probability. -/
theorem sigma_cover (hr : 0 ≤ r) (hp : 0 ≤ pos r d) (hq : 0 ≤ neg r d) (S t : ℕ) :
    sigma (t+1) r d ≤
      prob r (pos r d) (neg r d) (unbordered t S (m := t+1) (l := t+1)) +
        2 * prob r (pos r d) (neg r d) (shortRows S (n := t+1)) := by
  let U := unbordered t S (m := t+1) (l := t+1)
  let R := shortRows S (n := t+1)
  have hcov (x : Sample (t+1) (t+1)) (h : ¬full (mat x) ∧ pairFree x) :
      U x ∨ R x ∨ R (transpose x) := by
    by_cases hl : rowLocal 1 S x
    · exact Or.inr (Or.inl ⟨h.2, hl⟩)
    by_cases hc : rowLocal 1 S (transpose x)
    · exact Or.inr (Or.inr ⟨⟨h.2.2, h.2.1⟩, hc⟩)
    have hne : (realMat x).rank ≠ t+1 := mt (full_iff_real_rank_eq _).mpr h.1
    exact Or.inl ⟨Nat.le_of_lt_succ (lt_of_le_of_ne (Matrix.rank_le_height _) hne), hl, hc⟩
  refine (prob_mono hr hp hq hcov).trans ((prob_or_le hr hp hq U _).trans ?_)
  refine add_le_add le_rfl ((prob_or_le hr hp hq R (fun x => R (transpose x))).trans ?_)
  rw [prob_transpose R, two_mul]

/-- Every fixed base above 3/8 works, after summing over both orientations
and all supports of a prescribed bounded size. -/
theorem sigma_trim (H : Admissible D T ρ δ) (S : ℕ) (hc : 3/8 < c) :
    ∀ᶠ t : ℕ in atTop, sigma (t+1) (ρ t) (δ t) - c^(t+1) ≤
      prob (ρ t) (pos (ρ t) (δ t)) (neg (ρ t) (δ t))
        (unbordered t S (m := t+1) (l := t+1)) := by
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  have hb₀ : 0 < b := by linarith
  obtain ⟨w, hw, hhead⟩ := bounded_head_base b hb
  have ht := tendsto_add_atTop_nat 1
  filter_upwards [H.window (lt_min hw zero_lt_one), H.square_bias,
    Square.eventually_bias_small T,
    ht.eventually (hhead (2*T) (mul_nonneg (by norm_num) H.budget) S),
    ht.eventually (Square.eventually_poly_mul_pow hb₀.le hbc (2 * ((S:ℝ)+2)) S)]
    with t hwin hs hd hh hcount
  obtain ⟨hr, hr', hbias, _⟩ := hwin
  obtain ⟨hrw, hr₁⟩ := le_min_iff.mp hr'
  have hsmall := hd _ hbias
  have hleft := shortRows_le (Nat.succ_pos t) hr hr₁ hsmall hb₀.le
    (hh (ρ t) (δ t) hr hrw hs)
  rw [sub_le_iff_le_add]
  refine (sigma_cover hr (pos_nonneg hr₁ hsmall) (neg_nonneg hr₁ hsmall) S t).trans
    (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left hleft (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simpa only [mul_assoc] using hcount.le

end FiniteMath.Boundary.Converse
end
