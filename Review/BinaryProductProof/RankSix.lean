module

public import Review.BinaryProductProof.EnvelopeDeletion

@[expose] public section

/-!
# Two alternatives at rank six and a gap to all other sizes

These conclusions apply to observed classes, including all their
copies with either sign. The hypotheses are symmetric in the sides.
-/

noncomputable section
namespace SignProjection.Labels
open Hierarchy
open scoped Classical

section Geometry

variable {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ} {l : ℕ}

lemma sizes_six (p : Eligible M 6 l) (order : Fintype.card J ≤ Fintype.card I) :
    (Fintype.card I = 17 ∧ Fintype.card J = 10) ∨
    (Fintype.card I = 24 ∧ Fintype.card J = 7) ∨
    Fintype.card I * Fintype.card J ≤ 162 := by
  have large := p.cols
  by_cases above : 10 < Fintype.card J
  · have b := sign_hierarchy M p.sign p.row p.col 6 2 (by decide) p.rank.le
      (by norm_num; omega) (by norm_num; omega)
    exact Or.inr (Or.inr (b.trans (by decide)))
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,a,b,tr⟩ := realize M p.sign p.row p.col
  have bound := Boundary.below S (h:=5) (by decide) (tr.trans p.rank.le) (by omega)
  rw [a,b] at bound
  have cases : Fintype.card J = 7 ∨ Fintype.card J = 8 ∨
      Fintype.card J = 9 ∨ Fintype.card J = 10 := by omega
  rcases cases with e|e|e|e <;> rw [e] at bound ⊢ <;>
    norm_num [Boundary.value,H] at bound ⊢ <;> omega

lemma Eligible.with_limit (p : Eligible M 6 l) (order : Fintype.card J < Fintype.card I)
    (full : Fintype.card I = H 5+2^(2*5-Fintype.card J)) (u : ℕ) :
    Eligible M 6 u ↔ u ≤ 2^(2*5-Fintype.card J) := by
  have e := exact_deletion (h:=5) (l:=u) p.sign p.row p.col p.rank (by decide) p.cols full
  exact ⟨fun h => e.mp (h.keepRows order.le),fun h =>
    ⟨p.sign,p.row,p.col,p.rank,p.rows,p.cols,fun _ => e.mpr h,fun no => (not_le.mpr order no).elim⟩⟩

lemma Eligible.six (p : Eligible M 6 l) (order : Fintype.card J ≤ Fintype.card I) :
    (Fintype.card I = 17 ∧ Fintype.card J = 10 ∧
      ∀ u, Eligible M 6 u ↔ u ≤ 1) ∨
    (Fintype.card I = 24 ∧ Fintype.card J = 7 ∧
      ∀ u, Eligible M 6 u ↔ u ≤ 8) ∨
    Fintype.card I * Fintype.card J ≤ 162 := by
  rcases sizes_six p order with ⟨a,b⟩|⟨a,b⟩|low
  · refine Or.inl ⟨a,b,fun u => ?_⟩
    rw [p.with_limit (by omega) (by rw [a,b]; decide),b]
    rfl
  · refine Or.inr (Or.inl ⟨a,b,fun u => ?_⟩)
    rw [p.with_limit (by omega) (by rw [a,b]; decide),b]
    rfl
  · exact Or.inr (Or.inr low)

end Geometry

section Observations

variable {A B : Type} [Fintype A] [Fintype B] {X : Matrix A B ℝ} {r l : ℕ}

lemma eligible_iff [Nonempty A] [Nonempty B] :
    Qualifies X r l ↔ Eligible (reps X) r l := by
  refine ⟨Qualifies.eligible,fun h => ?_⟩
  have e := h.qualifies (chosen_covers X) (chosen_covers X.transpose)
  rwa [reproduce] at e

lemma swap_iff {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ} :
    Eligible M.transpose r l ↔ Eligible M r l :=
  ⟨fun h => h.swap,fun h => h.swap⟩

def outcome (X : Matrix A B ℝ) (a b d : ℕ) :=
  ((count X = a ∧ count X.transpose = b) ∨ (count X = b ∧ count X.transpose = a)) ∧
  ∀ u, Qualifies X 6 u ↔ u ≤ d

theorem alternatives [Nonempty A] [Nonempty B] (p : Qualifies X 6 l) :
    outcome X 17 10 1 ∨ outcome X 24 7 8 ∨ count X * count X.transpose ≤ 162 := by
  rcases le_total (count X.transpose) (count X) with h|h
  · rcases p.eligible.six h with ⟨a,b,e⟩|⟨a,b,e⟩|low
    · exact Or.inl ⟨Or.inl ⟨a,b⟩,fun u => eligible_iff.trans (e u)⟩
    · exact Or.inr (Or.inl ⟨Or.inl ⟨a,b⟩,fun u => eligible_iff.trans (e u)⟩)
    · exact Or.inr (Or.inr low)
  · rcases p.eligible.swap.six h with ⟨a,b,e⟩|⟨a,b,e⟩|low
    · exact Or.inl ⟨Or.inr ⟨b,a⟩,fun u => eligible_iff.trans (swap_iff.symm.trans (e u))⟩
    · exact Or.inr (Or.inl ⟨Or.inr ⟨b,a⟩,fun u => eligible_iff.trans (swap_iff.symm.trans (e u))⟩)
    · exact Or.inr (Or.inr ((Nat.mul_comm _ _).le.trans low))

end Observations
end SignProjection.Labels
