module

public import Review.BinaryProductProof.WeightTail
public import Review.BinaryProductProof.LongWeight

@[expose] public section

/-!
# Labelled counts and weight concentration at every feasible length

Fix a rank and a deletion window. The optimum on reduced matrices
determines the main term, and the cost of recording the reduced table
depends only on rank. At a fixed aspect ratio a strict drop in the
integer weight becomes an exponential loss under dilation.
-/

noncomputable section
namespace SignProjection.Labels

open scoped Classical

variable {m n k r l t : ℕ}

/-- A positive short side suffices for the upper estimate, including
dimensions too small to accommodate every eligible reduced table. -/
theorem all_assignment_upper (size : 6 ≤ r) (lev : Window r l t) (order : n ≤ m)
    (pos : 0 < n) :
    (population m n r l).Finite ∧ (population m n r l).ncard ≤
      (cap r+1)^2*2^(r*cap r)*mainTerm m n r t := by
  have pm := pos.trans_le order
  have : Nonempty (Fin m) := ⟨⟨0,pm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  exact assignment_limit pm pos (Set.Subset.rfl (s := population m n r l))
    fun _ hx => (Qualifies.eligible hx).all_bound size lev pm order

/-- Once the shorter side reaches the projective rank cap, an optimal
reduced sign table can be seeded on both sides. -/
theorem all_labelled_count (size : 6 ≤ r) (lev : Window r l t) (order : n ≤ m)
    (large : cap r ≤ n) :
    (population m n r l).Finite ∧
    mainTerm m n r t ≤ (2*cap r)^(2*cap r)*(population m n r l).ncard ∧
    (population m n r l).ncard ≤ (cap r+1)^2*2^(r*cap r)*mainTerm m n r t := by
  have pos : 0 < n := lt_of_lt_of_le (by unfold cap; positivity) large
  obtain ⟨fin,up⟩ := all_assignment_upper size lev order pos
  refine ⟨fin,?_,up⟩
  obtain ⟨I,J,fi,fj,M,p,eq⟩ :=
    (all_optimum m n r l t size lev (pos.trans_le order) order).1
  rw [mainTerm,eq]
  exact family_lower p order large fin (fun _ hx _ _ => hx)

/-- Uniform estimate for any subpopulation strictly below the optimum
at the undilated aspect ratio. -/
theorem all_tail_estimate (size : 6 ≤ r) (lev : Window r l t) (order : n ≤ m)
    (large : cap r ≤ n*k) {S : Set (Matrix (Fin (m*k)) (Fin (n*k)) ℝ)}
    (valid : S ⊆ population (m*k) (n*k) r l)
    (below : ∀ X ∈ S, weight m n (count X) (count X.transpose) < score m n r t) :
    S.ncard * score m n r t ^ k ≤
      overhead r * (score m n r t - 1)^k * (population (m*k) (n*k) r l).ncard := by
  have order' := Nat.mul_le_mul_right k order
  have pn : 0 < n*k := lt_of_lt_of_le (by unfold cap; positivity) large
  have low := (all_labelled_count size lev order' large).2.1
  rw [mainTerm,score_scale] at low
  have up := (assignment_limit (pn.trans_le order') pn valid
    (w := (score m n r t-1)^k) fun X hx => by
      rw [weight_scale]
      exact Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (below X hx)) k).2
  exact compare_counts r (by positivity) low up

/-- For dimensions scaled by k, the labelled population with nonoptimal
observed weight has exponentially small relative size. -/
theorem all_weight_tail (size : 6 ≤ r) (lev : Window r l t) (order : n ≤ m)
    (large : cap r ≤ n*k) :
    (exceptional m n k r l t).ncard * score m n r t ^ k ≤
      overhead r * (score m n r t - 1)^k * (population (m*k) (n*k) r l).ncard := by
  have pn : 0 < n*k := lt_of_lt_of_le (by unfold cap; positivity) large
  have : Nonempty (Fin (m*k)) := ⟨⟨0,pn.trans_le (Nat.mul_le_mul_right k order)⟩⟩
  have : Nonempty (Fin (n*k)) := ⟨⟨0,pn⟩⟩
  refine all_tail_estimate size lev order large (fun _ hx => hx.1) ?_
  rintro X ⟨hx,ne⟩
  have p := (show Qualifies X r l from hx).eligible
  have pm := (Nat.pos_of_mul_pos_right pn).trans_le order
  exact lt_of_le_of_ne (p.all_bound size lev pm order) ne

end SignProjection.Labels
