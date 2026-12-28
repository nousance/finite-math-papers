module

public import Review.CubeSectionLanguageProof.LangFrame

@[expose] public section

/-! # Lemma 11.2: a restriction that is not full has at most three quarters

The induction of the paper, on the number of free variables, for a constraint on a cylinder: fixing one
more variable splits the cylinder into two halves. If one half lies in the constraint, the constraint is
affine on the other half by (CA), and it fills at most half of it. Otherwise both halves are not full. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

variable {k : ℕ} {L : Set Relation}

/-- If one cylinder of `E` lies in the constraint and another does not, the constraint fills at most half
of the other. -/
theorem half_of_full (hL : CA L) {R : Relation} (hR : R ∈ L) (v : Fin R.arity → Fin k)
    (E : Finset (Fin k)) {γ γ' : Fin k → ZMod 2} (hfull : cyl E γ ⊆ cons R v)
    (hnot : ¬ cyl E γ' ⊆ cons R v) : 2 * (cons R v ∩ cyl E γ').ncard ≤ (cyl E γ').ncard :=
  closed3_half (closed3_of_full hL hR v E hfull γ') (closed3_cyl E γ') Set.inter_subset_right
    (fun h => hnot (by rw [← h]; exact Set.inter_subset_left))

/-- Lemma 11.2 for a constraint on a cylinder. -/
theorem ratio_local (hL : CA L) {R : Relation} (hR : R ∈ L) (v : Fin R.arity → Fin k) :
    ∀ n (E : Finset (Fin k)) (γ : Fin k → ZMod 2), #(vars R v \ E) = n → ¬ cyl E γ ⊆ cons R v →
      4 * (cons R v ∩ cyl E γ).ncard ≤ 3 * (cyl E γ).ncard := by
  intro n
  induction n with
  | zero =>
    intro E γ hn hnot
    have h := closed3_half (closed3_small (cons_depends R v) (by omega) γ) (closed3_cyl E γ)
      Set.inter_subset_right (fun h => hnot (by rw [← h]; exact Set.inter_subset_left))
    omega
  | succ n ih =>
    intro E γ hn hnot
    obtain ⟨i, hi⟩ : (vars R v \ E).Nonempty := card_pos.1 (by omega)
    have hiE := (mem_sdiff.1 hi).2
    have hn' : #(vars R v \ insert i E) = n := by
      rw [sdiff_insert, card_erase_of_mem hi, hn]; rfl
    rw [ncard_split _ hiE γ]
    have c0 := ncard_cyl_insert hiE γ 0
    have c1 := ncard_cyl_insert hiE γ 1
    have l0 : (cons R v ∩ cyl (insert i E) (Function.update γ i 0)).ncard ≤
        (cyl (insert i E) (Function.update γ i 0)).ncard := Set.ncard_le_ncard Set.inter_subset_right
    have l1 : (cons R v ∩ cyl (insert i E) (Function.update γ i 1)).ncard ≤
        (cyl (insert i E) (Function.update γ i 1)).ncard := Set.ncard_le_ncard Set.inter_subset_right
    rw [cyl_sub_iff hiE γ] at hnot
    by_cases h0 : cyl (insert i E) (Function.update γ i 0) ⊆ cons R v
    · have h1 : ¬ cyl (insert i E) (Function.update γ i 1) ⊆ cons R v := fun h1 => hnot ⟨h0, h1⟩
      have := half_of_full hL hR v _ h0 h1
      omega
    · by_cases h1 : cyl (insert i E) (Function.update γ i 1) ⊆ cons R v
      · have := half_of_full hL hR v _ h1 h0
        omega
      · have a0 := ih _ _ hn' h0
        have a1 := ih _ _ hn' h1
        omega

/-- Lemma 11.2 in the form of the statement: a restriction of a minor that is not full has at most
three quarters of the assignments of its free coordinates. Surjectivity of `p` is not needed. -/
theorem ratio_minor (hL : CA L) {R : Relation} (hR : R ∈ L) {s : ℕ} (p : Fin R.arity → Fin s)
    (B : Finset (Fin s)) (β : B → ZMod 2) (h : restrict (minor R p) B β ≠ Set.univ) :
    ((restrict (minor R p) B β).ncard : ℝ) ≤ 3/4 * 2^(s - #B) := by
  have hm : minor R p = cons R p := rfl
  rw [Ne, restrict_full, hm] at h
  have key : 4 * (restrict (minor R p) B β).ncard ≤ 3 * 2^(s - #B) := by
    rw [ncard_restrict, hm]
    have := ratio_local hL hR p _ B (ext B β) rfl h
    rwa [ncard_cyl, Fintype.card_fin] at this
  have : (4 : ℝ) * (restrict (minor R p) B β).ncard ≤ 3 * 2^(s - #B) := by exact_mod_cast key
  linarith

end FiniteMath.Verification.CubeSectionLanguages.Lang
