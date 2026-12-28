module

public import Review.ExpansionProof.Localization
public import Review.ExpansionProof.ConverseLocal

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Filter Finset
open scoped Classical Topology

namespace DeficitLocalization

def entries {m l : ℕ} (x : Fin l → Fin m → Fin 3) : Matrix (Fin m) (Fin l) ℝ :=
  (Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)).map (Int.castRingHom ℝ)

/-- The rank is at most t, yet every set of at most a s complete rows
has defect less than a and every set of at most b s complete columns
has defect less than b. -/
def unwitnessed {m l : ℕ} (t a b s : ℕ) (A : Matrix (Fin m) (Fin l) ℝ) : Prop :=
  A.rank ≤ t ∧
    (∀ I : Finset (Fin m), I.card ≤ a*s →
      I.card < (A.submatrix (fun i : ↥I => i.val) id).rank + a) ∧
    (∀ J : Finset (Fin l), J.card ≤ b*s →
      J.card < (A.submatrix id (fun j : ↥J => j.val)).rank + b)

/-- Probability of missing both bounded witnesses in an iid ternary matrix. -/
def exceptionMass (t a b s : ℕ) (ρ δ : ℝ) : ℝ :=
  ∑ x : Fin (t+b) → Fin (t+a) → Fin 3,
    if unwitnessed t a b s (entries x)
    then ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
    else 0

private theorem unwitnessed_iff {m l : ℕ} (t a b s : ℕ) (x : Sample m l) :
    unwitnessed t a b s (entries x) ↔ unlocalized t a b s x := by
  simp only [unwitnessed, unlocalized, rowLocal, realMat_transpose, ← Matrix.transpose_submatrix,
    Matrix.rank_transpose, not_exists, not_and, not_le]
  rfl

private theorem mass_eq (t a b s : ℕ) (ρ δ : ℝ) :
    exceptionMass t a b s ρ δ =
      prob ρ (pos ρ δ) (neg ρ δ) (unlocalized (m := t+a) (l := t+b) t a b s) := by
  refine sum_congr rfl fun x _ => ?_
  exact ite_congr (propext (unwitnessed_iff t a b s x)) (fun _ => rfl) (fun _ => rfl)

end DeficitLocalization

open DeficitLocalization

/-- Lemma 9. Except for a strict exponential error, rank at most t
forces a bounded set of rows or columns realizing the full deficit.
The same size cutoff and rate work throughout a positive density window. -/
theorem localization_gap :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
    ∃ s : ℕ, ∃ c w : ℝ, 2 ≤ s ∧ 0 < c ∧ c < (1/2 : ℝ)^(a+b-1) ∧ 0 < w ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (t : ℝ)*δ^2 ≤ T →
      exceptionMass t a b s ρ δ ≤ c^t := by
  intro a b ha hb T _
  obtain ⟨s, c, w, hs, hc, hc', hw, h⟩ := localized_deficit a b ha hb T
  refine ⟨s, c, w, hs, hc, hc', hw, ?_⟩
  filter_upwards [h] with t ht ρ δ hρ hρ' hδ
  rw [mass_eq]
  exact ht ρ δ hρ hρ' hδ

#print axioms localization_gap

/-- For any slack factor R above one, the coarser square estimate alone
suffices along every sequence of laws with vanishing zero probability
and bounded bias budget. -/
theorem localization_relaxed :
    ∀ R : ℝ, 1 < R → ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
    ∀ ρ δ : ℕ → ℝ, (∀ᶠ t in atTop, 0 ≤ ρ t) → Tendsto ρ atTop (𝓝 0) →
    (∀ᶠ t : ℕ in atTop, (t : ℝ)*(δ t)^2 ≤ T) →
    ∃ s : ℕ, ∃ c : ℝ, 2 ≤ s ∧ 0 < c ∧ c < R*(1/2 : ℝ)^(a+b-1) ∧
      ∀ᶠ t : ℕ in atTop, exceptionMass t a b s (ρ t) (δ t) ≤ c^t := by
  intro R hR a b ha hb T hT ρ δ hr hr' hd
  have H : Converse.Admissible true T ρ δ :=
    ⟨hT, hr, hr', hd, Eventually.of_forall fun _ => Or.inl rfl⟩
  obtain ⟨s, c, hc, hc', ht⟩ :=
    Converse.localized H (zero_lt_one.trans hR) (Converse.borders_relaxed H hR) a b ha hb
  refine ⟨max 2 s, c, le_max_left _ _, hc, hc', ?_⟩
  filter_upwards [ht, H.law] with t h ht'
  rw [mass_eq]
  exact (prob_mono ht'.1 ht'.2.1 ht'.2.2.1
    (fun _ hx => unlocalized_anti (le_max_right 2 s) hx)).trans h

#print axioms localization_relaxed

/-- A short dependent row set supplies a pivot. Delete it and reduce a
by one while preserving the absence of bounded witnesses. A single table
recovers every entry of the deleted row from at most s other entries of
its column. A label equal to the deleted index supplies a constant zero. -/
theorem localization_pivot :
    ∀ m l t a b s : ℕ, 0 < a → ∀ x : Fin l → Fin (m+1) → Fin 3,
      unwitnessed t a b s (entries x) →
      (∃ I : Finset (Fin (m+1)), I.card ≤ s ∧
        ((entries x).submatrix (fun i : ↥I => i.val) id).rank < I.card) →
      2 ≤ a ∧ ∃ (i : Fin (m+1)) (w : Fin s → Fin (m+1)) (f : (Fin s → Fin 3) → Fin 3),
        unwitnessed t (a-1) b s ((entries x).submatrix i.succAbove id) ∧
        ∀ j : Fin l, x j i = f (fun k => if w k = i then 0 else x j (w k)) := by
  intro m l t a b s ha x hx hI
  have hr : rowLocal 1 s x := by
    obtain ⟨I, hi, hd⟩ := hI
    exact ⟨I, by simpa using hi, hd⟩
  obtain ⟨ha', i, w, f, hy, hf⟩ := local_extract ha ((unwitnessed_iff _ _ _ _ x).mp hx) hr
  refine ⟨ha', i, w, f, (unwitnessed_iff _ _ _ _ (dropRow i x)).mpr hy, ?_⟩
  intro j
  refine (congrFun hf j).trans (congrArg f ?_)
  funext k
  by_cases he : w k = i
  · rw [he, Fin.insertNth_apply_same, ite_eq_left rfl]
  · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq he
    rw [ite_eq_right he, ← hz, Fin.insertNth_apply_succAbove]
    rfl

#print axioms localization_pivot

end FiniteMath.Boundary.Verification
end
