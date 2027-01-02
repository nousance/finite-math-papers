module

public import Review.BallsTiltProof.DisjointTilt
public import Review.BallsAbsenceProof.Main

@[expose] public section

/-! # The local estimate for events of an environment -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsRows
open Finset BallsTilt
open scoped Classical

variable {n d : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {X₀ : Table n}

/-- The conditional probability in the environment. -/
def given (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) (E : Table n → Prop) : ℝ := (#{X ∈ env ρ d X₀ | E X} : ℝ) / #(env ρ d X₀)

lemma given_nonneg (E : Table n → Prop) : 0 ≤ given ρ d X₀ E := by unfold given; positivity

lemma given_mono {E F : Table n → Prop} (h : ∀ X, E X → F X) : given ρ d X₀ E ≤ given ρ d X₀ F := by
  unfold given
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (Nat.cast_nonneg _)
  exact mem_filter.2 ⟨(mem_filter.1 hX).1, h X (mem_filter.1 hX).2⟩

lemma given_unif (h₀ : X₀ ∈ tables n d) (E : Table n → Prop) :
    BallsAbs.pr (BallsAbs.prod (unif (size ρ) (total ρ X₀) d)) (fun x => E (ofTab ρ X₀ (tab x))) = given ρ d X₀ E := by
  have a1 := card_env (ρ := ρ) h₀ E
  have a2 := card_env (ρ := ρ) h₀ fun _ => True
  simp only [filter_true] at a2
  unfold given
  rw [a1, a2, card_univ, Fintype.card_pi]
  unfold BallsAbs.pr BallsAbs.prod unif
  rw [sum_const, nsmul_eq_mul, prod_div_distrib, prod_const_one, mul_one_div]
  push_cast; congr!

lemma only_tab {F : Finset G} {E : Table n → Prop} (hE : Only ρ F E) :
    BallsAbs.Only F fun x : (∀ g, Filling (size ρ) (total ρ X₀) d g) => E (ofTab ρ X₀ (tab x)) := by
  intro x y hxy
  refine hE _ _ fun i g hg hi => funext fun j => ?_
  rw [ofTab_some _ hi, ofTab_some _ hi]; unfold tab; rw [hxy g hg]

/-- Admissible laws on the tables of the environment give admissible laws on the fillings. -/
theorem admissible_to (h₀ : X₀ ∈ tables n d) {W : Table n → ℝ} {l : ℕ} {α β : ℝ} (h : Admissible ρ d X₀ W l α β) :
    BallsAbs.Admissible (unif (size ρ) (total ρ X₀) d) (fun x => W (ofTab ρ X₀ (tab x))) l α β := by
  refine ⟨fun x => h.full _ (of_mem h₀ x), ?_, fun F hF x₀ E hE => ?_⟩
  · have := sum_env (ρ := ρ) h₀ (fun _ => True) W
    simp only [filter_true] at this
    rw [← this]; exact h.one
  · obtain ⟨E', dE⟩ : ∃ E' : Table n → Prop, ∀ X, E' X ↔ ∃ x : (∀ g, Filling (size ρ) (total ρ X₀) d g), (∀ g ∈ F, toTab ρ X g = tab x g) ∧ E x := ⟨_, fun _ => Iff.rfl⟩
    have hE' : Only ρ F E' := by
      intro X Y hXY
      rw [dE, dE]
      have e : ∀ g ∈ F, toTab ρ X g = toTab ρ Y g := fun g hg => by
        funext a; unfold toTab; exact hXY _ g hg ((num ρ g).symm a).2
      exact exists_congr fun x => and_congr_left fun _ => forall₂_congr fun g hg => by rw [e g hg]
    have eE : ∀ x : (∀ g, Filling (size ρ) (total ρ X₀) d g), E' (ofTab ρ X₀ (tab x)) ↔ E x := by
      intro x
      rw [dE]
      constructor
      · rintro ⟨y, h1, h2⟩
        refine (hE x y fun g hg => ?_).2 h2
        have := h1 g hg; rw [to_of] at this; exact Subtype.ext this
      · intro h; exact ⟨x, fun g _ => by rw [to_of], h⟩
    have c := h.close F hF (ofTab ρ X₀ (tab x₀)) (of_mem h₀ x₀) E' hE'
    have e1 : BallsAbs.pr (BallsAbs.prod (unif (size ρ) (total ρ X₀) d)) E = (#{X ∈ env ρ d X₀ | E' X} : ℝ) / #(env ρ d X₀) := by
      have := given_unif (ρ := ρ) h₀ E'
      rw [BallsAbs.pr_congr eE] at this; exact this
    rw [← e1] at c
    have s1 := sum_env (ρ := ρ) h₀ (fun X => Off ρ F (ofTab ρ X₀ (tab x₀)) X ∧ E' X) W
    have s2 := sum_env (ρ := ρ) h₀ (fun X => Off ρ F (ofTab ρ X₀ (tab x₀)) X) W
    simp only [off_iff, eE] at s1 s2
    unfold BallsAbs.cprob BallsAbs.pr
    unfold BallsAbs.pr at c
    convert c using 4
    · convert s1.symm
    · convert s2.symm

/-- The local estimate of Section 8.1 on tables. -/
theorem absence_env (h a : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ D n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (d : ℕ) (G ι : Type) [Fintype G] [Fintype ι] (ρ : Fin n → Option G) (X₀ : Table n) (W : Table n → ℝ) (S : ι → Finset G) (A : ι → Table n → Prop),
      X₀ ∈ tables n d → Admissible ρ d X₀ W (2 * h) δ (1 / (n : ℝ) ^ D) →
      (∀ i, #(S i) ≤ h) → (∀ i, Only ρ (S i) (A i)) → Fintype.card ι ≤ n ^ h → (∀ i, 1 / (n : ℝ) ^ a ≤ given ρ d X₀ (A i)) →
      (∀ i, ∑ j with j = i ∨ ¬ Disjoint (S i) (S j), given ρ d X₀ (A j) ≤ δ) →
        Real.exp (-((1 + ε) * ∑ i, given ρ d X₀ (A i))) ≤ ∑ X ∈ env ρ d X₀ with (∀ i, ¬ A i X), W X ∧
          ∑ X ∈ env ρ d X₀ with (∀ i, ¬ A i X), W X ≤ Real.exp (-((1 - ε) * ∑ i, given ρ d X₀ (A i)) +
            (∑ i, ∑ j with (j = i ∨ ¬ Disjoint (S i) (S j)) ∧ j ≠ i, given ρ d X₀ (fun X => A i X ∧ A j X)) + ε) := by
  obtain ⟨δ, d0, D, n₀, H⟩ := BallsAbs.absence h a hε
  refine ⟨δ, d0, D, n₀, fun n hn d G ι _ _ ρ X₀ W S A h₀ hW hS hA hι hp hq => ?_⟩
  have g1 : ∀ i, BallsAbs.pr (BallsAbs.prod (unif (size ρ) (total ρ X₀) d)) (fun x => A i (ofTab ρ X₀ (tab x))) = given ρ d X₀ (A i) := fun i => given_unif h₀ (A i)
  have g2 : ∀ i j, BallsAbs.pr (BallsAbs.prod (unif (size ρ) (total ρ X₀) d)) (fun x => A i (ofTab ρ X₀ (tab x)) ∧ A j (ofTab ρ X₀ (tab x))) = given ρ d X₀ (fun X => A i X ∧ A j X) :=
    fun i j => given_unif h₀ fun X => A i X ∧ A j X
  have := H n hn G ι _ (unif (size ρ) (total ρ X₀) d) (fun x => W (ofTab ρ X₀ (tab x))) S (fun i x => A i (ofTab ρ X₀ (tab x)))
    (fun g x => by unfold unif; positivity) (admissible_to h₀ hW) hS (fun i => only_tab (hA i)) hι (fun i => by rw [g1]; exact hp i) (fun i => by
      simp only [g1]; unfold BallsAbs.Nb; exact hq i)
  simp only [g1] at this
  have s := sum_env (ρ := ρ) h₀ (fun X => ∀ i, ¬ A i X) W
  have s' : BallsAbs.pr (fun x : (∀ g, Filling (size ρ) (total ρ X₀) d g) => W (ofTab ρ X₀ (tab x))) (BallsAbs.None (fun i x => A i (ofTab ρ X₀ (tab x))) univ) = ∑ X ∈ env ρ d X₀ with (∀ i, ¬ A i X), W X := by
    refine Eq.trans ?_ (s.symm.trans (by congr!))
    unfold BallsAbs.pr BallsAbs.None
    refine sum_congr ?_ fun _ _ => rfl
    ext x; simp
  rw [s'] at this
  refine ⟨this.1, this.2.trans (Real.exp_le_exp.2 (le_of_eq ?_))⟩
  congr 2
  unfold BallsAbs.pairs
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  refine sum_congr rfl fun i _ => ?_
  simp only [g2]
  refine sum_congr (filter_congr fun j _ => ?_) fun _ _ => rfl
  unfold BallsAbs.Nb; simp

end BallsRows
