module

public import Review.BinaryProductProof.RankSix

@[expose] public section

/-!
# Concentration of the minimum deletion size

Rank six. Bounds on finite numbers of labelled square matrices,
with the denominators cleared. The error bases are 168/170
and 162/168, for the original and protected populations.
-/

noncomputable section
namespace SignProjection.Labels
open scoped Classical

variable {n r l t P Q : ℕ}

lemma square_comparison (hn : cap r ≤ n) (size : 6 ≤ r) (lev : Level l t)
    (eq : score 1 1 r t = P) {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    (valid : S ⊆ population n n r l) (bound : ∀ X ∈ S, count X * count X.transpose ≤ Q) :
    S.ncard * P^n ≤ overhead r * Q^n * (population n n r l).ncard := by
  have pn : 0 < n := lt_of_lt_of_le (by unfold cap; positivity) hn
  have low := assignment_lower size lev le_rfl hn
  have sc := score_scale 1 1 n r t
  rw [one_mul,eq] at sc
  rw [mainTerm,sc] at low
  have up := (assignment_limit pn pn valid (w:=Q^n) fun X hx => by
    rw [weight,← mul_pow]
    exact Nat.pow_le_pow_left (bound X hx) _).2
  exact compare_counts r (by positivity) low up

def misses (n l a b d : ℕ) := {X ∈ population n n 6 l | ¬outcome X a b d}

/-- Among square matrices of rank six with more than six types on
each side, almost all have ten and seventeen types and lose rank on
deleting a single type from the side with seventeen. -/
theorem unprotected_six (hn : 32 ≤ n) :
    (misses n 1 17 10 1).ncard * 170^n ≤
      overhead 6 * 168^n * (population n n 6 1).ncard := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have lev : Level 1 0 := ⟨by decide,by decide,by decide,by decide⟩
  refine square_comparison hn (by decide) lev (by decide) (fun _ h => h.1) ?_
  rintro X ⟨h,no⟩
  rcases alternatives (X:=X) (l:=1) h with first|second|low
  · exact (no first).elim
  · rcases second.1 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · omega

/-- Requiring rank to survive any one deletion moves almost all
the mass to seven and twenty-four types. There it takes exactly
eight deletions from the side with twenty-four to reduce rank. -/
theorem protected_six (hn : 32 ≤ n) :
    (misses n 2 24 7 8).ncard * 168^n ≤
      overhead 6 * 162^n * (population n n 6 2).ncard := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have lev : Level 2 1 := ⟨by decide,by decide,by decide,by decide⟩
  refine square_comparison hn (by decide) lev (by decide) (fun _ h => h.1) ?_
  rintro X ⟨h,no⟩
  rcases alternatives (X:=X) (l:=2) h with first|second|low
  · exact (by have e := (first.2 2).mp h; omega)
  · exact (no second).elim
  · exact low

/-- Any eligible reduced matrix gives a lower bound for all events
that include its type counts. -/
lemma lower_comparison {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ}
    (hn : cap r ≤ n) (size : 6 ≤ r) (lev : Level l t)
    (eq : score 1 1 r t = P) (p : Eligible M r l) (w : Fintype.card I * Fintype.card J = Q)
    {S : Set (Matrix (Fin n) (Fin n) ℝ)} (valid : S ⊆ population n n r l)
    (incl : ∀ X ∈ population n n r l, count X = Fintype.card I →
      count X.transpose = Fintype.card J → X ∈ S) :
    (population n n r l).ncard * Q^n ≤ overhead r * P^n * S.ncard := by
  have pn : 0 < n := lt_of_lt_of_le (by unfold cap; positivity) hn
  obtain ⟨fin,up⟩ := assignment_upper size lev le_rfl pn
  have sc := score_scale 1 1 n r t
  rw [one_mul,eq] at sc
  rw [mainTerm,sc] at up
  have low := family_lower p le_rfl hn (fin.subset valid) incl
  rw [weight,← mul_pow,w] at low
  exact compare_counts r (by positivity) low up

lemma competing_counts {d g j a b : ℕ} (hn : 32 ≤ n) (lev : Level l t) (eq : score 1 1 6 t = P)
    (pair : 1 ≤ g) (dim : g+j = 4) (enough : l ≤ 2^j)
    (weight_eq : (16+2^j)*(10-j) = Q) (diff : 16+2^j ≠ a) (other : 16+2^j ≠ b) :
    (population n n 6 l).ncard * Q^n ≤ overhead 6 * P^n * (misses n l a b d).ncard := by
  obtain ⟨rank,keep⟩ := Witness.survives pair lev.pos enough
  have countA : Fintype.card (Witness.Row g j) = 16+2^j := by rw [Witness.row_count,dim]; rfl
  have countB : Fintype.card (Witness.Col g j) = 10-j := by rw [Witness.col_count,dim]
  have p : Eligible (Witness.table g j) 6 l :=
    ⟨Witness.signed,Witness.row_reduced _ _,Witness.col_reduced _ _,by omega,
      by omega,by omega,fun _ => keep,fun no => by omega⟩
  refine lower_comparison hn (by decide) lev eq p (by rw [countA,countB,weight_eq])
    (fun _ h => h.1) ?_
  intro X hx ca _
  refine ⟨hx,fun bad => ?_⟩
  rcases bad.1 with c|c <;> omega

theorem unprotected_six_lower (hn : 32 ≤ n) :
    (population n n 6 1).ncard * 168^n ≤
      overhead 6 * 170^n * (misses n 1 17 10 1).ncard :=
  competing_counts (g:=1) (j:=3) (t:=0) hn ⟨by decide,by decide,by decide,by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem protected_six_lower (hn : 32 ≤ n) :
    (population n n 6 2).ncard * 162^n ≤
      overhead 6 * 168^n * (misses n 2 24 7 8).ncard :=
  competing_counts (g:=3) (j:=1) (t:=1) hn ⟨by decide,by decide,by decide,by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end SignProjection.Labels
