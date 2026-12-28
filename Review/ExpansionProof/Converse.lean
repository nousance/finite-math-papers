module

public import Review.ExpansionProof.ConverseDelta
public import Review.ExpansionProof.ConverseReverse

@[expose] public section

/-!
# Theorem 11, transfer of a strict exponential gap in both directions

The tail and point discrepancies each characterize the strict pair-free
singularity gap. All three probabilities use the law of the original
rectangle. Neither implication assumes an arithmetic tail or a uniform
strict square theorem.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter

variable {a b : ℕ} {D : Bool} {T : ℝ} {ρ δ : ℕ → ℝ}

theorem outside_iff_square (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b) :
    Below ((1/2 : ℝ)^(a+b-1)) (fun t => outside D (a+b-1) a b t (ρ t) (δ t)) ↔
      expBase b (fun t => sigma (t+1) (ρ t) (δ t)) < 1/2 := by
  rw [sigma_base_iff H]
  exact ⟨square_of_outside H ha hb, outside_of_square H ha hb⟩

theorem tail_transfer (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b) :
    expBase b (fun t => |tailDelta D (a+b-1) a b t (ρ t) (δ t)|) < (1/2 : ℝ)^(a+b-1) ↔
      expBase b (fun t => sigma (t+1) (ρ t) (δ t)) < 1/2 :=
  (discrepancy_iff_outside H (tail_distance H ha hb le_rfl)).trans
    (outside_iff_square H ha hb)

theorem point_transfer (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b) :
    expBase b (fun t => |pointDelta D (a+b-1) a b t (ρ t) (δ t)|) < (1/2 : ℝ)^(a+b-1) ↔
      expBase b (fun t => sigma (t+1) (ρ t) (δ t)) < 1/2 :=
  (discrepancy_iff_outside H (point_distance H ha hb)).trans
    (outside_iff_square H ha hb)

/-- Changing the index from the number n of columns to the rank target
t = n-b leaves the roots indexed by n. -/
theorem reindex (b : ℕ) (f : ℕ → ℕ → ℝ) :
    expBase 0 (fun n => f (n-b) n) = expBase b (fun t => f t (t+b)) := by
  unfold expBase
  rw [← limsup_nat_add (fun n : ℕ => f (n-b) n ^ (((n+0:ℕ):ℝ)⁻¹)) b]
  simp only [Nat.add_sub_cancel, Nat.add_zero]

/-- Theorem 11 in the paper's n-indexed convention. The two equivalences
can be used separately. The choice of a grid is the same in both lists. -/
theorem transfer (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b) :
    let h := a+b-1
    let B := (1/2 : ℝ)^h
    let S := expBase 0 (fun n => sigma (n-b+1) (ρ n) (δ n))
    (expBase 0 (fun n => |tailDelta D h a b (n-b) (ρ n) (δ n)|) < B ↔ S < 1/2) ∧
    (expBase 0 (fun n => |pointDelta D h a b (n-b) (ρ n) (δ n)|) < B ↔ S < 1/2) := by
  dsimp only
  rw [reindex b (fun t n => |tailDelta D (a+b-1) a b t (ρ n) (δ n)|),
    reindex b (fun t n => |pointDelta D (a+b-1) a b t (ρ n) (δ n)|),
    reindex b (fun t n => sigma (t+1) (ρ n) (δ n))]
  exact ⟨tail_transfer (H.shift b) ha hb, point_transfer (H.shift b) ha hb⟩

/-- For fair signs the square law is independent of the rectangle, so
the right side is the ordinary square sequence indexed by its own size. -/
theorem fair_transfer (D : Bool) (ha : 0 < a) (hb : 0 < b) :
    let h := a+b-1
    let B := (1/2 : ℝ)^h
    let S := limsup (fun n : ℕ =>
      (prob 0 (1/2) (1/2) (fun x : Sample n n => ¬full (mat x) ∧ pairFree x)) ^ ((n:ℝ)⁻¹))
      atTop
    (expBase 0 (fun n => |tailDelta D h a b (n-b) 0 0|) < B ↔ S < 1/2) ∧
    (expBase 0 (fun n => |pointDelta D h a b (n-b) 0 0|) < B ↔ S < 1/2) := by
  have H := Admissible.fair D
  have hs := (sigma_base_iff H b).trans (sigma_base_iff H 1).symm
  have he : expBase 1 (fun t => sigma (t+1) 0 0) = expBase 0 (fun n => sigma n 0 0) := by
    exact limsup_nat_add (fun n : ℕ => sigma n 0 0 ^ ((n:ℝ)⁻¹)) 1
  rw [he] at hs
  dsimp only
  rw [reindex b (fun t _ => |tailDelta D (a+b-1) a b t 0 0|),
    reindex b (fun t _ => |pointDelta D (a+b-1) a b t 0 0|)]
  have hσ : expBase 0 (fun n => sigma n 0 0) =
      limsup (fun n : ℕ =>
        (prob 0 (1/2) (1/2) (fun x : Sample n n => ¬full (mat x) ∧ pairFree x)) ^ ((n:ℝ)⁻¹))
        atTop := by
    simp only [expBase, sigma, pos, neg, sub_zero, add_zero, one_mul]
  rw [hσ] at hs
  exact ⟨(tail_transfer H ha hb).trans hs, (point_transfer H ha hb).trans hs⟩

end FiniteMath.Boundary.Converse
end
