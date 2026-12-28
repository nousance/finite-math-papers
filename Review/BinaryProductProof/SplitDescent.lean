module

public import Review.BinaryProductProof.SplitDistance
public import Review.BinaryProductProof.SplitNumbers

@[expose] public section

/-!
# Repeated closest-pair restrictions above the four-term product

At each step the product loss on the original columns is at most C h.
Each retained column has at most two lifts. The two estimates preserve
the strict product bound at the next rank, until the projected columns
have exactly as many projective types as their rank.
-/

noncomputable section
namespace SignProjection.Split

open Finset Length
open scoped Classical

variable {S T : System} {h k : ℕ} {D : Cut}

/-- Restrict the rows to the agreement set and project every column.
The target consists of the actual restrictions, so the map is onto. -/
def Trace.cut (D : Cut) : Trace D.S D.agree where
  row := Subtype.val
  col f := ⟨restrict D.sᶜ f.val, mem_image_of_mem _ f.property⟩
  onto := by
    intro g
    obtain ⟨f, hf, eq⟩ := mem_image.mp (show g.val ∈ project D.sᶜ D.S.B from g.property)
    exact ⟨⟨f, hf⟩, Subtype.ext eq⟩
  table _ _ := rfl

/-- Rows embed back into the original system, while columns project forward. -/
def Trace.trans {U : System} (p : Trace S T) (q : Trace T U) : Trace S U where
  row := p.row ∘ q.row
  col := q.col ∘ p.col
  onto := q.onto.comp p.onto
  table i f := (q.table i (p.col f)).trans (p.table (q.row i) f)

/-- Pay for deleted rows before projecting the columns. -/
private lemma after_loss (a : Above D.S h) : (h+1)*C h < D.a₀*D.S.b := by
  have factor : 0 < 2*K h := by unfold K scale u; omega
  have rows := a.near.trans (Nat.le_mul_of_pos_left (L h) factor)
  have loss := (Nat.mul_le_mul rows a.width).trans (budget a.size)
  have high := a.product
  rw [D.a_eq, Nat.add_mul D.a₀ D.a₁, Nat.succ_mul (h+1)] at high
  omega

private lemma tall (a : Above D.S h) : D.S.b < D.a₀ :=
  Nat.lt_of_mul_lt_mul_right
    (((Nat.mul_le_mul a.width a.width).trans (square a.size)).trans_lt (after_loss a))

private lemma at_most_two (D : Cut) : D.S.b ≤ D.c*2 := by
  rw [D.b_eq, D.c_eq]
  omega

private lemma projected (a : Above D.S h) : (h-1+2)*C (h-1) < D.a₀*D.c := by
  have hs := a.size
  have step : C h = C (h-1)*2 := by
    unfold C
    rw [show h-2 = h-1-2+1 by omega, pow_succ, Nat.mul_assoc]
  have high := (after_loss a).trans_le (Nat.mul_le_mul_left D.a₀ (at_most_two D))
  rw [step, ← Nat.mul_assoc, ← Nat.mul_assoc D.a₀] at high
  rw [show h-1+2 = h+1 by omega]
  exact Nat.lt_of_mul_lt_mul_right high

/-- If more than h types survive, the projected system satisfies the same
hypotheses one rank lower. At h = 5, level one would cap the product at
72, exactly the threshold that the projection strictly exceeds. -/
private lemma next_rank (a : Above D.S h) (more : h < D.c) : Above D.agree (h-1) := by
  have size := a.size
  have order := tall a
  have high := projected a
  have six : 6 ≤ h := by
    by_contra! small
    have cap := agree_first size a.rank
      (show h < D.a₀ by have := a.large; omega) more
    rw [show h = 5 by omega] at cap high
    exact high.not_ge cap
  refine ⟨by omega, by rw [a.rank_step]; omega, show h-1+2 ≤ D.c by omega, ?_, high⟩
  change D.c ≤ D.a₀
  have := D.c_eq
  have := D.b_eq
  omega

private lemma stop (a : Above D.S h) (eq : D.c = h) : Terminal D.S D.agree h 1 := by
  refine ⟨le_rfl, a.size.trans a.rank_step.ge, by rw [a.rank_step],
    eq.trans a.rank_step.symm, ?_, ?_⟩
  · rw [D.a_eq, one_mul]
    exact Nat.add_le_add_left a.near _
  · rw [pow_one]
    exact at_most_two D

/-- Each new step adds at most the current loss bound and a factor of two
in the number of column lifts. The loss bound is monotone in h. -/
private lemma prepend (a : Above D.S h) (t : Terminal D.agree T (h-1) k) :
    Terminal D.S T h (k+1) := by
  have size := a.size
  refine ⟨Nat.succ_pos _, t.base, by have := t.size; omega, t.width, ?_, ?_⟩
  · have mono : L (h-1) ≤ L h :=
      Nat.pow_le_pow_right (by decide) (by unfold u; omega)
    have rows : D.a₀ ≤ T.a + k*L h :=
      t.loss.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k mono) T.a)
    rw [D.a_eq, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add rows a.near
  · rw [pow_succ, ← Nat.mul_assoc]
    exact (at_most_two D).trans (Nat.mul_le_mul_right _ t.lift)

/-- Follow closest-pair projections until the surviving column types
form a basis. The trace records their values on the surviving rows. -/
theorem Above.terminal (a : Above S h) :
    ∃ (T : System) (k : ℕ), Nonempty (Trace S T) ∧ Terminal S T h k := by
  induction h using Nat.strong_induction_on generalizing S with
  | ind h ih =>
    obtain ⟨D, rfl⟩ := S.has_cut (by have := a.large; omega)
    have lower : h ≤ D.c := a.rank_step.ge.trans D.agree.rank_le_b
    rcases lower.eq_or_lt with eq | more
    · exact ⟨D.agree, 1, ⟨Trace.cut D⟩, stop a eq.symm⟩
    · obtain ⟨T, k, ⟨p⟩, t⟩ := ih (h-1) (by have := a.size; omega) (next_rank a more)
      exact ⟨T, k+1, ⟨(Trace.cut D).trans p⟩, prepend a t⟩

end SignProjection.Split
