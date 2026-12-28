module

public import Review.ExpansionProof.LargeStep
public import Review.ExpansionProof.LargeUnion

@[expose] public section

/-! # Excluding large prime divisors for a rectangular iid ternary array

Each new column is sampled against its old leading square. The new row
uses the same calculation on the transposed array. Both calculations
are unconditional, so their overlap poses no independence requirement.
-/

noncomputable section
namespace FiniteMath.Boundary

open Filter
open scoped Classical Matrix

namespace Large

variable {j m l : ℕ} {r p b c d e z : ℝ}

private lemma step_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h : r + p + b = 1) (hz : 0 < z)
    (hs : prob r p b (fun x : Sample j j => ¬ full (mat x)) ≤ Real.exp (-(d * j)))
    (hm : prob r p b (fun x : Sample j j => modularBad r p b c x) ≤ Real.exp (-(e * j)))
    (hj : j ≤ m) (hjl : j < l) :
    prob r p b (fun x : Sample m l =>
      missed z (mat (subSample (Fin.castLE hj) (Fin.castLE hjl.le) x))
        (vector (x ⟨j, hjl⟩ ∘ Fin.castLE hj))) ≤ cost z c d e j := by
  have hnew (i : Fin j) : Fin.castLE hjl.le i ≠ ⟨j, hjl⟩ :=
    fun h' => i.isLt.ne (congrArg Fin.val h')
  refine le_trans (prob_subSample_col h (Fin.castLE_injective hj)
    (Fin.castLE_injective hjl.le) ⟨j, hjl⟩ hnew
    (fun x y => missed z (mat x) (vector y))).le ?_
  exact step_sum_le hr hp hb h hz hs hm

end Large

/-- If ordinary rank failure and the modular atom exception both have
exponentially small probability at every nested size, the full rectangular
matrix is exponentially unlikely to have a deficient prime above exp(t m).
No full-rank assumption is imposed on the target event. -/
theorem large_primes (t c d e : ℝ) (ht : 0 < t) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
      0 ≤ r → 0 ≤ p → 0 ≤ b → r + p + b = 1 →
      (∀ j : ℕ, m / 2 ≤ j → j ≤ m →
        prob r p b (fun x : Sample j j => ¬ full (mat x)) ≤ Real.exp (-(d * j))) →
      (∀ j : ℕ, m / 2 ≤ j → j ≤ m →
        prob r p b (fun x : Sample j j => modularBad r p b c x) ≤ Real.exp (-(e * j))) →
      prob r p b (fun x : Sample m (m+1) =>
        ∃ q : ℕ, q.Prime ∧ Real.exp (t * m) < (q : ℝ) ∧ deficient q (mat x)) ≤
        Real.exp (-(a * m)) := by
  obtain ⟨a, ha, hcost⟩ := Large.costs_eventually t c d e ht hc hd he
  refine ⟨a, ha, ?_⟩
  filter_upwards [hcost] with m hm
  obtain ⟨B, hB, htest, hsum⟩ := hm
  intro r p b hr hp hb h hs hmod
  refine le_trans (Large.union_le hr hp hb hB ?_ ?_) hsum
  · intro j hj hjm
    exact (Large.step_le hr hp hb h (Real.exp_pos (t * m))
      (hs j hj hjm) (hmod j hj hjm) hjm (Nat.lt_succ_of_le hjm)).trans (htest j hj hjm)
  · intro j hj hjm
    let P := fun x : Sample (m+1) m =>
      Large.missed (Real.exp (t * m))
        (mat (subSample (Fin.castLE (Nat.le_succ_of_le hjm.le)) (Fin.castLE hjm.le) x))
        (vector (x ⟨j, hjm⟩ ∘ Fin.castLE (Nat.le_succ_of_le hjm.le)))
    refine le_trans (prob_transpose (r := r) (p := p) (b := b) P).le ?_
    exact (Large.step_le hr hp hb h (Real.exp_pos (t * m))
      (hs j hj hjm.le) (hmod j hj hjm.le) (Nat.le_succ_of_le hjm.le) hjm).trans
        (htest j hj hjm.le)

end FiniteMath.Boundary
end
