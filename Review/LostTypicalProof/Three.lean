module

public import Review.LostTypicalProof.Curve

@[expose] public section

/-!
# Proposition 6.3: one, two and three random types of three slots
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

variable {P : Measure (Simplex (Fin 3))}

theorem size_eq {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} {n : ℕ}
    {μ : Measure (Types G)} [IsProbabilityMeasure μ] (h1 : ¬ identifies G n μ)
    (h2 : identifies G (n+1) μ) : size G μ = ((n+1 : ℕ) : ℕ∞) := by
  refine le_antisymm (size_le h2) ?_
  have := Order.add_one_le_of_lt (lt_size h1)
  exact_mod_cast this

theorem graph {h : ℕ} (u v : Fin h → ℝ) (inj : Function.Injective u) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ h - 1 ∧ ∀ j, q.eval (u j) = v j := by
  refine ⟨Lagrange.interpolate univ u v, ?_, fun j =>
    Lagrange.eval_interpolate_at_node _ inj.injOn (Finset.mem_univ j)⟩
  have := Lagrange.degree_interpolate_le (s := univ) v inj.injOn
  refine Polynomial.natDegree_le_of_degree_le ?_
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem three_one [prob : IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin 1 => P), ∀ w : Fin 1 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (blend ⊤ p w) = 6 := by
  filter_upwards [generic_interior (r := 2) (h := 1) hP] with p int w hw tw
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  exact size_eq (split_atom (r := 2) (by norm_num) p hw tw 0 (int 0).1 (int 0).2 (n := 5) (by norm_num))
    (interpolate (r := 2) (by norm_num) le_rfl p hw tw fun i j _ => Subsingleton.elim i j)

theorem three_two [prob : IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin 2 => P), ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (blend ⊤ p w) = 8 := by
  filter_upwards [generic_interior (r := 2) (h := 2) hP, generic_first (r := 2) (h := 2) hP 0]
    with p int inj w hw tw
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  refine size_eq (n := 7) ?_ (interpolate (r := 2) (by norm_num) (by norm_num) p hw tw inj)
  obtain ⟨q, dq, hq⟩ := graph _ (fun j => place (r := 2) (p j).1 1) inj
  exact graph_lower (by norm_num) p hw tw int inj q hq
    fun g hg => graph_degree q dq (by intro i j; omega) g hg

theorem three_three [prob : IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin 3 => P), ∀ w : Fin 3 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (blend ⊤ p w) = 9 := by
  let X (i : Fin 3) (j : Fin 2) : MvPolynomial (Fin 3 × Fin 2) ℝ := MvPolynomial.X (i, j)
  have line : ∀ᵐ p ∂Measure.pi (fun _ : Fin 3 => P),
      (place (r := 2) (p 1).1 0 - place (r := 2) (p 0).1 0) *
        (place (r := 2) (p 2).1 1 - place (r := 2) (p 0).1 1) -
      (place (r := 2) (p 2).1 0 - place (r := 2) (p 0).1 0) *
        (place (r := 2) (p 1).1 1 - place (r := 2) (p 0).1 1) ≠ 0 := by
    have := generic_place (r := 2) (h := 3) hP
      (R := (X 1 0 - X 0 0) * (X 2 1 - X 0 1) - (X 2 0 - X 0 0) * (X 1 1 - X 0 1)) (by
        intro k
        have := congrArg (MvPolynomial.eval fun x : Fin 3 × Fin 2 =>
          (if x = (1, 0) ∨ x = (2, 1) then (1:ℝ) else 0)) k
        simp [X] at this)
    simpa [X] using this
  filter_upwards [generic_interior (r := 2) (h := 3) hP, generic_first (r := 2) (h := 3) hP 0, line]
    with p int inj line w hw tw
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  obtain ⟨q, dq, hq⟩ := graph _ (fun j => place (r := 2) (p j).1 1) inj
  have ev (x : ℝ) : q.eval x = q.coeff 2 * x^2 + q.coeff 1 * x + q.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le dq)]
    simp [Finset.sum_range_succ]; ring
  refine size_eq (n := 8) (graph_lower (by norm_num) p hw tw int inj q hq
    fun g hg => graph_degree q dq (by intro i j; omega) g hg) ?_
  refine parabola_upper p hw tw inj (a := q.coeff 2) (β := q.coeff 1) (γ := q.coeff 0) ?_
    fun j => by rw [← ev, hq]
  intro a0
  apply line
  have e (j : Fin 3) := hq j
  simp only [ev, a0] at e
  rw [← e 0, ← e 1, ← e 2]
  ring

end FiniteMath.LostTypical
