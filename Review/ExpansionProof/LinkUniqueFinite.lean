module

public import Review.ExpansionProof.LinkRow
public import Review.ExpansionProof.LinkEvent

@[expose] public section

/-! # Uniqueness without a sum over pairs of witnesses

The expected number of witnesses is exact. Subtract the probability of
at least one witness at the required rank. Each sample with two or more
witnesses loses at least half its count, even if all of them lie in the
selected subfamily. The same bound covers samples of lower rank.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Expansion Finset
open scoped Classical

variable {k m n : ℕ} {F U : Finset (Core.Space m)} {G V : Finset (Core.Space n)}

def rowCount (F : Finset (Core.Space m)) (x : Sample m n) : ℕ :=
  (F.filter fun W => occurs W x).card

def countBoth (F : Finset (Core.Space m)) (G : Finset (Core.Space n)) (x : Sample m n) : ℕ :=
  rowCount F x + rowCount G (transpose x)

/-- The column list is empty off the diagonal. -/
def colList (m n k : ℕ) : Finset (Core.Space n) :=
  if m = n then Partition.family n k else ∅

def onlyOne (k : ℕ) (F : Finset (Core.Space m)) (G : Finset (Core.Space n))
    (x : Sample m n) : Prop :=
  rankEvent true k x ∧ countBoth (Partition.family m k) (colList m n k) x = 1 ∧
    countBoth F G x = 1

theorem rowCount_pos (F : Finset (Core.Space m)) (x : Sample m n) :
    0 < rowCount F x ↔ ∃ W ∈ F, occurs W x := by
  simp [rowCount, card_pos, Finset.Nonempty]

theorem rowCount_mono (h : F ⊆ U) (x : Sample m n) : rowCount F x ≤ rowCount U x :=
  card_le_card (filter_subset_filter _ h)

theorem countBoth_mono (hf : F ⊆ U) (hg : G ⊆ V) (x : Sample m n) :
    countBoth F G x ≤ countBoth U V x :=
  Nat.add_le_add (rowCount_mono hf x) (rowCount_mono hg _)

theorem colList_subset (m n k : ℕ) : colList m n k ⊆ Partition.family n k := by
  unfold colList
  split <;> simp

def cost (F : Finset (Core.Space m)) (G : Finset (Core.Space n)) : ℝ :=
  ∑ x : Sample m n, countBoth F G x * weight 0 (1/2) (1/2) x

theorem cost_eq (hf : F ⊆ Partition.family m k) (hg : G ⊆ colList m n k) :
    cost F G = ((F.card:ℝ) + G.card) * ((1/2:ℝ)^k)^n := by
  have hr (X : Finset (Core.Space m)) (x : Sample m n) :
      (rowCount X x : ℝ) * weight 0 (1/2) (1/2) x =
        ∑ W ∈ X, if occurs W x then weight 0 (1/2) (1/2) x else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have hc (x : Sample m n) :
      (rowCount G (transpose x) : ℝ) * weight 0 (1/2) (1/2) x =
        ∑ W ∈ G, if occurs W (transpose x) then weight 0 (1/2) (1/2) x else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  unfold cost
  simp only [countBoth,Nat.cast_add,add_mul,hr,hc,sum_add_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := G)]
  have hcol (W : Core.Space n) :
      (∑ x : Sample m n, if occurs W (transpose x) then weight 0 (1/2) (1/2) x else 0) =
        actual 0 (1/2) (1/2) W ^ m := by
    change prob 0 (1/2) (1/2) (fun x : Sample m n => occurs W (transpose x)) = _
    rw [prob_transpose (occurs W), prob_occurs]
  have hrow (W : Core.Space m) :
      (∑ x : Sample m n, if occurs W x then weight 0 (1/2) (1/2) x else 0) =
        actual 0 (1/2) (1/2) W ^ n := prob_occurs ..
  simp only [hrow,hcol]
  rw [fair_row_sum n hf, fair_row_sum m (hg.trans (colList_subset ..)), pow_mul, pow_mul]
  by_cases he : m = n
  · subst n
    rfl
  · have hG : G = ∅ := by simpa [colList,he] using hg
    simp [hG]

private theorem charge (a b : ℕ) (h : a ≤ b) (P : Prop) (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ (a : ℝ)*w - (if P ∧ b = 1 ∧ a = 1 then w else 0) ∧
    (a : ℝ)*w - (if P ∧ b = 1 ∧ a = 1 then w else 0) ≤
      2 * ((b : ℝ)*w - (if P ∧ 0 < b then w else 0)) := by
  have ha : 0 ≤ (a:ℝ)*w := by positivity
  have hab := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hw
  have hb : 0 ≤ (b:ℝ)*w := by positivity
  by_cases hc : P ∧ b = 1 ∧ a = 1
  · simp [hc.1,hc.2.1,hc.2.2]
  rw [ite_eq_right hc, sub_zero]
  refine ⟨ha,?_⟩
  split
  next hP =>
    by_cases h2 : 2 ≤ b
    · have h2' : (2:ℝ) ≤ b := by exact_mod_cast h2
      linarith only [hab,mul_le_mul_of_nonneg_right h2' hw]
    · have ha0 : a = 0 := by
        by_contra hn
        exact hc ⟨hP.1,by omega,by omega⟩
      rw [ha0, Nat.cast_zero, zero_mul, show b = 1 by omega, Nat.cast_one, one_mul]
      simp
  next => linarith only [hab,hb]

theorem unique_loss (point : Bool)
    (hf : F ⊆ Partition.family m k) (hg : G ⊆ colList m n k) :
    |prob 0 (1/2) (1/2) (fun x => rankEvent point k x ∧ onlyOne k F G x) - cost F G| ≤
    2 * (cost (Partition.family m k) (colList m n k) -
      prob 0 (1/2) (1/2) (fun x : Sample m n => rankEvent true k x ∧
        0 < countBoth (Partition.family m k) (colList m n k) x)) := by
  have hr (x : Sample m n) : rankEvent point k x ∧ onlyOne k F G x ↔ onlyOne k F G x := by
    refine and_iff_right_of_imp fun h => ?_
    cases point
    · exact Eq.le h.1
    · exact h.1
  rw [prob_congr hr, abs_sub_comm]
  simp only [cost, prob, ← sum_sub_distrib, Finset.mul_sum]
  have hi (x : Sample m n) := charge _ _ (countBoth_mono hf hg x) (rankEvent true k x)
    _ (weight_nonneg le_rfl (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) x)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have he := (abs_of_nonneg (hi x).1).trans_le (hi x).2
  unfold onlyOne
  split_ifs at he ⊢ <;> exact he

end FiniteMath.Boundary.Links
end
