module

public import Review.ExpansionProof.ConverseRapid
public import Review.ExpansionProof.Deletion
public import Review.ExpansionProof.SignLaw

@[expose] public section

/-!
# The random-span input in counting form

The independent Boolean rows are uniform sign vectors in real n-space.
The exceptional event has at least one sign vector in their span beyond
the two orientations of the sampled vectors. Only n−1 rows are used.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Finset
open scoped Classical

variable {m n : ℕ}

def hasExtra (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ v : Fin n → ℝ, (∀ j, v j = 1 ∨ v j = -1) ∧
    v ∈ Submodule.span ℝ (Set.range A.row) ∧ ∀ i, v ≠ A.row i ∧ v ≠ -A.row i

/-- The penultimate-dimension case of Xie's Theorem 3 and Remark 4
used in Section 15, stated with its inverse-power bounds. -/
def XieSpan : Prop :=
  ∀ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^H *
      ((((univ : Finset (SignArray (n-1) n)).filter (fun x => hasExtra (signMatrix x))).card : ℝ) /
        2^((n-1)*n)) ≤ C

def extraProb (n : ℕ) : ℝ :=
  prob 0 (1/2) (1/2) (fun x : Sample (n-1) n => hasExtra (realMat x))

theorem extraProb_nonneg (n : ℕ) : 0 ≤ extraProb n :=
  prob_nonneg le_rfl (by norm_num) (by norm_num) _

theorem rapid_extra (h : XieSpan) : Rapid 1 extraProb := by
  intro k
  obtain ⟨C, hC, he⟩ := h (k+1)
  filter_upwards [he, tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with n hn hCn
  rw [extraProb, prob_fair_eq_card, one_pow]
  simp only [realMat_signSample]
  apply le_of_mul_le_mul_left _ (hC.trans_le hCn)
  rw [mul_one, ← mul_assoc, ← pow_succ']
  exact hn.trans hCn

/-- Dropping a row with nonzero coefficient in a relation preserves the
entire row span, even if the remaining rows are dependent. -/
theorem drop_span (x : Sample (m+1) n) (u : Fin (m+1) → ℝ) (i : Fin (m+1))
    (hu : normal x u) (hi : u i ≠ 0) :
    Submodule.span ℝ (Set.range (realMat (dropRow i x)).row) =
      Submodule.span ℝ (Set.range (realMat x).row) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨i.succAbove j, rfl⟩
  · rw [Matrix.finrank_span_range_row, Matrix.finrank_span_range_row]
    exact dropRow_rank_eq_of_normal x u i hu hi

private theorem row_sep {x : Sample m n} (h : pairFree x) (i j : Fin m) (hij : i ≠ j) :
    (realMat x).row i ≠ (realMat x).row j ∧ (realMat x).row i ≠ -(realMat x).row j := by
  have he (k : Fin m) (l : Fin n) : (realMat x).row k l = (vector (transpose x k) l : ℝ) := rfl
  obtain ⟨hp, hn⟩ := h.2.2 i j hij
  constructor
  · intro hrow
    apply hp
    funext l
    have hel := congrFun hrow l
    rw [he, he] at hel
    exact_mod_cast hel
  · intro hrow
    apply hn
    funext l
    have hel := congrFun hrow l
    rw [Pi.neg_apply, he, he] at hel
    exact_mod_cast hel

/-- On a nonzero-weight pair-free sample the removed row itself is an
extra sign vector in the retained span. -/
theorem extra_of_drop {x : Sample (m+1) n} (hw : weight 0 (1/2) (1/2) x ≠ 0)
    (hf : pairFree x) (u : Fin (m+1) → ℝ) (i : Fin (m+1))
    (hu : normal x u) (hi : u i ≠ 0) : hasExtra (realMat (dropRow i x)) := by
  refine ⟨(realMat x).row i, ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := exists_signSample_of_nonzero hw
    rw [realMat_signSample]
    intro j
    change (if y i j then (1:ℝ) else -1) = 1 ∨ (if y i j then (1:ℝ) else -1) = -1
    cases y i j <;> simp
  · rw [drop_span x u i hu hi]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro j
    exact row_sep hf i (i.succAbove j) (Fin.succAbove_ne i j).symm

end FiniteMath.Boundary.Converse
end
