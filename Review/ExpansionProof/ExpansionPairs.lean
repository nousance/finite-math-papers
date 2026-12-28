module

public import Review.ExpansionProof.ExpansionMissed

@[expose] public section

/-! # Incidence on a single side -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Module Finset
open scoped Classical

open FiniteMath.Review.ExpansionIndex

variable {m l k S : ℕ} {x : Sample m l} {D : Bool} {B r p b : ℝ}

/-- An occurring pair without an occurring upper bound produces a
supported space below the cutoff. The intersection must first be closed
on the chosen grid. -/
theorem missed_of_bad (hl : 0 < l) (hg : ∀ j, grid D (x j))
    (hs : ∀ n (V : Core.Space n), B ≤ fair V → (active V).card ≤ S)
    (hbad : Incidence.bad (fun y : Sample m l => fun i : Witness D B m k =>
      occurs (space i) y) x) : missed D B (S+S) x := by
  obtain ⟨i, j, hi, hj, hn⟩ := hbad
  let W := space i ⊓ space j
  let V := gridSpan D W
  have hW : occurs W x := fun d => ⟨hi d, hj d⟩
  have hV : occurs V x := occurs_gridSpan hg hW
  have hVi : V ≤ space i := (gridSpan_le D W).trans inf_le_left
  have hVj : V ≤ space j := (gridSpan_le D W).trans inf_le_right
  have hdim : finrank ℝ V + k ≤ m :=
    (Nat.add_le_add_right (Submodule.finrank_mono hVi) k).trans (space_listed i).2.1
  have hcard : (active V).card ≤ S+S := by
    unfold V
    rw [active_gridSpan (hg ⟨0, hl⟩) (hW _)]
    refine (card_le_card (active_inf _ _)).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add (hs _ _ (space_listed i).2.2) (hs _ _ (space_listed j).2.2)
  refine ⟨⟨V, closed_gridSpan D W, hcard⟩, ?_, hV⟩
  change fair V < B
  by_contra! hf
  exact hn ⟨OrderDual.toDual ⟨V, closed_gridSpan D W, hdim, hf⟩, hV, hVi, hVj⟩

/-- Worst-case size of the discrepancy at a single sample. -/
def discrepancy (D : Bool) (B : ℝ) (m k : ℕ) : ℝ :=
  1 + ∑ i : Witness D B m k, |w i|

theorem polynomial_discrepancy (D : Bool) (h a k : ℕ) :
    PolynomialBound (fun t => discrepancy D ((1/2)^h) (t+a) k) := by
  obtain ⟨C, hC, hw⟩ := exists_weight_bound h
  refine (PolynomialBound.const zero_le_one).add ?_
  refine ((polynomial_witness D h a k).mul (PolynomialBound.const hC.le)).mono ?_
  intro t
  refine ⟨sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have hsum := sum_le_card_nsmul univ (fun i : Witness D ((1/2)^h) (t+a) k => |w i|)
    C (fun i _ => hw i)
  rwa [card_univ, nsmul_eq_mul] at hsum

theorem incidence_one_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hD : D = true ∨ r = 0) (hl : 0 < l)
    (hs : ∀ n (V : Core.Space n), B ≤ fair V → (active V).card ≤ S) :
    |prob r p b (witnessed D B k (m := m) (l := l)) - Z D B m k l r p b| ≤
      discrepancy D B m k * prob r p b (missed D B (S+S) (m := m) (l := l)) := by
  let E := fun (y : Sample m l) (i : Witness D B m k) => occurs (space i) y
  have hdown : ∀ y i j, i ≤ j → E y j → E y i :=
    fun _ _ _ hij hj d => witness_le_iff.mp hij (hj d)
  have h := Incidence.incidence_bound (weight r p b) E w (weight_nonneg hr hp hb) hdown w_spec
  change |prob r p b (witnessed D B k (m := m) (l := l)) -
      ∑ i : Witness D B m k, w i * prob r p b (occurs (space i) (l := l))| ≤
        discrepancy D B m k * prob r p b (Incidence.bad E) at h
  simp_rw [prob_occurs] at h
  refine h.trans (mul_le_mul_of_nonneg_left (prob_mono_ne hr hp hb ?_) ?_)
  · exact fun _ hw => missed_of_bad hl (grid_of_weight_ne hD hw) hs
  · exact add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)

theorem incidence_one_rate (h a b k : ℕ) (T : ℝ) (D : Bool) :
    StrictRate D ((1/2)^h) T (fun t ρ δ =>
      |prob ρ (pos ρ δ) (neg ρ δ) (witnessed D ((1/2)^h) k (m := t+a) (l := t+b)) -
        Z D ((1/2)^h) (t+a) k (t+b) ρ (pos ρ δ) (neg ρ δ)|) := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  refine ((missed_rate h (S+S) a b T D).mul_poly (polynomial_discrepancy D h a k)).mono ?_
  intro t ht ρ δ hρ hp hn hD
  exact incidence_one_le hρ hp hn hD (by omega) hS

end FiniteMath.Boundary.Expansion
end
