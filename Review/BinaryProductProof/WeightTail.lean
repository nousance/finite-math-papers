module

public import Review.BinaryProductProof.LabelledCount

@[expose] public section

/-!
# Concentration at a fixed aspect ratio

For dimensions (m k) × (n k), the number of tables of nonoptimal
observed weight is at most a rank-dependent constant times
((P-1)/P)^k times the population size. All inequalities are over ℕ.
-/

noncomputable section
namespace SignProjection.Labels
open scoped Classical

variable {m n k a b r l t : ℕ}

lemma weight_scale (m n k a b : ℕ) : weight (m*k) (n*k) a b = weight m n a b ^ k := by
  simp only [weight,pow_mul,mul_pow]

lemma score_scale (m n k r t : ℕ) : score (m*k) (n*k) r t = score m n r t ^ k := by
  simp only [score,weight_scale]
  rcases le_total (weight m n (3*2^(r-3)) (r+1))
    (weight m n (2^(r-2)+2^t) (2*(r-1)-t)) with h|h
  · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_left h _)]
  · rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_left h _)]

def overhead (r : ℕ) := (cap r+1)^2*2^(r*cap r)*(2*cap r)^(2*cap r)

lemma compare_counts {A B P Q z : ℕ} (r : ℕ) (pos : 0 < z)
    (low : z*P ≤ (2*cap r)^(2*cap r)*A)
    (up : B ≤ (cap r+1)^2*2^(r*cap r)*(z*Q)) :
    B*P ≤ overhead r * Q * A := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = B*(z*P) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ up
    _ = ((cap r+1)^2*2^(r*cap r)*Q)*(z*(z*P)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left z low)
    _ = _ := by unfold overhead; ring

theorem tail_estimate (size : 6 ≤ r) (lev : Level l t) (order : n ≤ m)
    (large : cap r ≤ n*k) {S : Set (Matrix (Fin (m*k)) (Fin (n*k)) ℝ)}
    (valid : S ⊆ population (m*k) (n*k) r l)
    (below : ∀ X ∈ S, weight m n (count X) (count X.transpose) < score m n r t) :
    S.ncard * score m n r t ^ k ≤
      overhead r * (score m n r t - 1)^k * (population (m*k) (n*k) r l).ncard := by
  have order' := Nat.mul_le_mul_right k order
  have pn : 0 < n*k := lt_of_lt_of_le (by unfold cap; positivity) large
  have low := assignment_lower size lev order' large
  rw [mainTerm,score_scale] at low
  have up := (assignment_limit (pn.trans_le order') pn valid
    (w:=(score m n r t-1)^k) fun X hx => by
      rw [weight_scale]
      have b := below X hx
      exact Nat.pow_le_pow_left (by omega) _).2
  exact compare_counts r (by positivity) low up

def exceptional (m n k r l t : ℕ) :=
  {X ∈ population (m*k) (n*k) r l |
    weight m n (count X) (count X.transpose) ≠ score m n r t}

theorem weight_tail (size : 6 ≤ r) (lev : Level l t) (order : n ≤ m)
    (large : cap r ≤ n*k) :
    (exceptional m n k r l t).ncard * score m n r t ^ k ≤
      overhead r * (score m n r t - 1)^k * (population (m*k) (n*k) r l).ncard := by
  have pn : 0 < n*k := lt_of_lt_of_le (by unfold cap; positivity) large
  have : Nonempty (Fin (m*k)) := ⟨⟨0,pn.trans_le (Nat.mul_le_mul_right k order)⟩⟩
  have : Nonempty (Fin (n*k)) := ⟨⟨0,pn⟩⟩
  refine tail_estimate size lev order large (fun X h => h.1) ?_
  rintro X ⟨h,no⟩
  have p := (show Qualifies X r l from h).eligible
  exact lt_of_le_of_ne (p.bound size lev ((Nat.pos_of_mul_pos_right pn).trans_le order) order) no

end SignProjection.Labels
