module

public import Review.NearFair.CopyRank

@[expose] public section

/-!
# The actual two-sided first moment and the rank event

The quantity `copy2SquareFirstMoment` is a sum of probabilities of the actual
row and column label events. It equals the paper's `F_n(p)` exactly. The
Bonferroni lower bound below concerns the real matrix rank. The intersection
sum is left explicit; the exponential intersection bound and the probability
of the unstructured remainder are separate assertions.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev Copy2SquareLabel (n : ℕ) := Bool × Copy2Label n

def copy2SquareEvent {n : ℕ} (l : Copy2SquareLabel n) (M : Fin n → Fin n → Bool) : Prop :=
  if l.1 then columnEvent (copy2Pattern l.2) (fun i j => M j i)
  else columnEvent (copy2Pattern l.2) M

def copy2SquareFirstMoment (p : ℝ) (n : ℕ) : ℝ :=
  ∑ l : Copy2SquareLabel n, prob (bernMat p (Fin n) (Fin n)) (copy2SquareEvent l)

theorem prob_copy2SquareEvent (p : ℝ) {n : ℕ} (side : Bool) (l : Copy2Label n) :
    prob (bernMat p (Fin n) (Fin n)) (copy2SquareEvent (side, l)) =
      prob (bernMat p (Fin n) (Fin n)) (columnEvent (copy2Pattern l)) := by
  cases side
  · rfl
  · exact Tikhomirov.Reduction.prob_bernMat_swap p (columnEvent (copy2Pattern l))

theorem copy2SquareFirstMoment_eq_twice (p : ℝ) (n : ℕ) :
    copy2SquareFirstMoment p n = 2 * copy2FirstMoment p n n := by
  unfold copy2SquareFirstMoment
  rw [Fintype.sum_prod_type]
  simp_rw [prob_copy2SquareEvent]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  rfl

/-- The full displayed `F_n(p)` is the exact first moment over all canonical
copy labels, on rows and on columns. -/
theorem copy2SquareFirstMoment_eq (p : ℝ) (n : ℕ) :
    copy2SquareFirstMoment p n =
      2 * (n.choose 3 : ℝ) * ((p ^ 3 + (1 - p) ^ 3) ^ n + 3 * (p * (1 - p)) ^ n) +
      6 * (n.choose 4 : ℝ) *
        ((p ^ 2 + (1 - p) ^ 2) ^ n + (2 * p * (1 - p)) ^ n) ^ 2 := by
  rw [copy2SquareFirstMoment_eq_twice, copy2FirstMoment_eq]
  ring

theorem copy2SquareEvent_forces_rank_defect {n : ℕ}
    (l : Copy2SquareLabel n) (M : Fin n → Fin n → Bool)
    (hM : copy2SquareEvent l M) : (signMatrixRect M).rank + 2 ≤ n := by
  rcases l with ⟨side, l⟩
  cases side
  · exact copy2_event_forces_rank_defect l M hM
  · have h := copy2_event_forces_rank_defect l (fun i j => M j i) hM
    change (signMatrixRect M).transpose.rank + 2 ≤ n at h
    simpa only [rank_transpose] using h

def copy2SquareOverlap (p : ℝ) (n : ℕ) : ℝ :=
  ∑ l : Copy2SquareLabel n, ∑ l' ∈ (univ : Finset (Copy2SquareLabel n)).erase l,
    prob (bernMat p (Fin n) (Fin n)) (fun M => copy2SquareEvent l M ∧ copy2SquareEvent l' M)

/-- A lower bound for the actual corank-two probability from the actual
canonical labels, with their exact intersection correction. -/
theorem copy2FirstMoment_le_corank_add_overlap {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    copy2SquareFirstMoment p n ≤
      prob (bernMat p (Fin n) (Fin n)) (fun M => (signMatrixRect M).rank + 2 ≤ n) +
        copy2SquareOverlap p n := by
  have herror := prob_firstMoment_error (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (univ : Finset (Copy2SquareLabel n)) copy2SquareEvent
  have hmono : prob (bernMat p (Fin n) (Fin n))
      (fun M => ∃ l ∈ (univ : Finset (Copy2SquareLabel n)), copy2SquareEvent l M) ≤
      prob (bernMat p (Fin n) (Fin n)) (fun M => (signMatrixRect M).rank + 2 ≤ n) := by
    apply prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    rintro M ⟨l, _, hM⟩
    exact copy2SquareEvent_forces_rank_defect l M hM
  have hlower := (abs_le.mp herror).1
  change -copy2SquareOverlap p n ≤ _ - copy2SquareFirstMoment p n at hlower
  linarith

end

end NearFair
