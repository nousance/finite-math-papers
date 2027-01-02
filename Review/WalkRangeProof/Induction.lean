module

public import FiniteMath.ExactWalk.EqualityStrict
public import FiniteMath.ExactWalk.EqualityRestore
public import FiniteMath.ExactWalk.EqualityConverse

@[expose] public section

/-!
# Induction on the number of columns

Suppose that the reverse inequality with factor s always supplies a pair of signs with
large conditional correlation. Merging that pair gives the comparison with factor s.
Equality at positive rank forces s to be twice the return probability of a pair, and
then the target is zero and the nonzero columns form independent signed pairs.
-/

noncomputable section
namespace LazyWalk.Range

open Finset Matrix
open scoped Classical

variable {I N : Type} [Fintype I] [Fintype N] {p s : ℝ} {b : N → ℚ}

/-- A correlation larger than the merge cost whenever the comparison is not strict. -/
def HasPair (p s : ℝ) (b : N → ℚ) : Prop :=
  ∀ {J : Type} [Fintype J] (B : Matrix N J ℚ), 0 < B.rank → 0 < signMass B b →
    lazyMass p B ≤ s ^ B.rank * signMass B b →
    ∃ i j : J, i ≠ j ∧ 1 / mergeAlpha p - 1 < |condPair B b i j|

omit [Fintype N] in
private lemma signMass_nonneg (A : Matrix N I ℚ) : 0 ≤ signMass A b :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

private lemma rank_zero_case (A : Matrix N I ℚ) (hr : A.rank = 0) :
    signMass A b ≤ lazyMass p A ∧ (signMass A b = lazyMass p A → b = 0) := by
  have hP := Exact.paired_rank_zero A hr
  have hZ : lazyMass p A = 1 := by rw [hP.lazyMass_eq, hr, pow_zero]
  rcases (signMass_nonneg (b := b) A).eq_or_lt with h | h
  · rw [hZ, ← h]
    exact ⟨zero_le_one, fun h' => absurd h' zero_ne_one⟩
  · have hb := Merge.hits_range h
    have hz : A.mulVecLin.range = ⊥ :=
      Submodule.finrank_eq_zero.mp (A.finrank_range_mulVecLin.trans hr)
    rw [hz, Submodule.mem_bot] at hb
    subst hb
    rw [hZ, hP.signMass_eq, hr, pow_zero]
    exact ⟨le_rfl, fun _ => rfl⟩

theorem compare_of_pairs (hp : 0 < p) (hle : p ≤ 1 / 4) (hs : 0 < s)
    (hsa : s ≤ 2 * mergeAlpha p) (hpair : HasPair p s b) (A : Matrix N I ℚ) :
    s ^ A.rank * signMass A b ≤ lazyMass p A ∧
      (s ^ A.rank * signMass A b = lazyMass p A →
        b = 0 ∧ Exact.Paired A ∧ (0 < A.rank → s = 2 * mergeAlpha p)) := by
  induction hN : Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
  subst hN
  rcases Nat.eq_zero_or_pos A.rank with hr | hr
  · obtain ⟨h₁, h₂⟩ := rank_zero_case (p := p) (b := b) A hr
    rw [hr, pow_zero, one_mul]
    exact ⟨h₁, fun h => ⟨h₂ h, Exact.paired_rank_zero A hr, fun h => absurd h (lt_irrefl 0)⟩⟩
  rcases lt_or_ge (s ^ A.rank * signMass A b) (lazyMass p A) with h | h
  · exact ⟨h.le, fun h' => absurd h' h.ne⟩
  have ha := mergeAlpha_pos p
  have hm : 0 < signMass A b :=
    pos_of_mul_pos_right ((Exact.positive_lazy_return hp.le hle A).trans_le h) (by positivity)
  obtain ⟨i, j, hij, hc⟩ := hpair A hr hm h
  obtain ⟨R, instR, e, hi, hj⟩ := Merge.order_exists hij
  rw [← hi, ← hj] at hc
  set c := condPair A b (e none) (e (some none))
  obtain ⟨same, hsame⟩ : ∃ same : Bool, (if same then (1 : ℝ) else -1) * c = |c| := by
    rcases le_total 0 c with h | h
    · exact ⟨true, by simp [abs_of_nonneg h]⟩
    · exact ⟨false, by simp [abs_of_nonpos h]⟩
  have hgain : 1 < mergeAlpha p * (1 + |c|) := by
    rw [mul_comm, ← div_lt_iff₀ ha]
    linarith
  set B := Merge.combine A e (Merge.direction same) with hBdef
  have hMB : signMass B b = (1 + |c|) * signMass A b := by
    rw [Merge.signMass_condPair A e same b hm, hsame]
  have hg : signMass A b < mergeAlpha p * signMass B b := by
    rw [hMB, ← mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hgain hm
  have hcard : Fintype.card (Option R) < Fintype.card I := by
    rw [Merge.card_formula e]
    exact Nat.lt_succ_self _
  obtain ⟨hB₁, hB₂⟩ := ih _ hcard B rfl
  have hlazy : mergeAlpha p * lazyMass p B ≤ lazyMass p A :=
    Merge.lazy_combine hp.le hle A e same
  have hscaled := mul_le_mul_of_nonneg_left hB₁ ha.le
  rcases Merge.rank_cases A e (Merge.direction same) with hrk | hrk
  · exfalso
    change B.rank = A.rank at hrk
    rw [hrk] at hscaled
    have h₁ : s ^ A.rank * signMass A b < s ^ A.rank * (mergeAlpha p * signMass B b) :=
      mul_lt_mul_of_pos_left hg (by positivity)
    linarith
  · change A.rank = B.rank + 1 at hrk
    have hmB : 0 < signMass B b := pos_of_mul_pos_right (hm.trans hg) ha.le
    have hdouble : signMass B b = 2 * signMass A b :=
      Merge.double_of_drop A e same b (by change B.rank < A.rank; omega) hmB
    rw [hdouble] at hscaled hB₂
    have hpow : 0 < s ^ B.rank * signMass A b := by positivity
    have hstep : s ^ A.rank * signMass A b ≤
        mergeAlpha p * (s ^ B.rank * (2 * signMass A b)) := by
      rw [hrk, pow_succ]
      nlinarith
    refine ⟨hstep.trans (hscaled.trans hlazy), fun he => ?_⟩
    have e₁ : mergeAlpha p * lazyMass p B = lazyMass p A :=
      le_antisymm hlazy (he.ge.trans (hstep.trans hscaled))
    have e₂ : s ^ B.rank * (2 * signMass A b) = lazyMass p B := by
      refine le_antisymm (hdouble ▸ hB₁) ?_
      refine le_of_mul_le_mul_left ?_ ha
      rw [e₁, ← he]
      exact hstep
    have e₃ : s = 2 * mergeAlpha p := by
      refine le_antisymm hsa ?_
      by_contra! hlt
      have h₁ : s ^ B.rank * signMass A b * s <
          s ^ B.rank * signMass A b * (2 * mergeAlpha p) := mul_lt_mul_of_pos_left hlt hpow
      rw [hrk, pow_succ, ← e₁, ← e₂] at he
      linarith
    obtain ⟨hb, hP, -⟩ := hB₂ e₂
    refine ⟨hb, ?_, fun _ => e₃⟩
    refine Exact.paired_restore A e same hrk ?_ hP
    by_contra hn
    exact (Exact.lazy_merge_strict hp hle A e same hn).ne e₁

end LazyWalk.Range
