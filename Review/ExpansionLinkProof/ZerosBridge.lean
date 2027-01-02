module

public import Review.ExpansionLinkProof.ZerosDefs
public import Review.ExpansionProof.LinkCrossover
public import Review.ExpansionProof.LinkMotif

@[expose] public section

/-! # The events of the statement and the events of the library -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkZeros

def meets (x y a b : Fin 4) : Bool := (x == a && y == b) || (x == b && y == a)

theorem meets_iff {x y a b : Fin 4} : meets x y a b = true ↔ x = a ∧ y = b ∨ x = b ∧ y = a := by
  simp [meets]

/-- Every division into two pairs is one of the three. -/
theorem split_cases (σ : Equiv.Perm (Fin 4)) : ∃ i : Fin 3,
    ((meets (split i 0) (split i 1) (σ 0) (σ 1) && meets (split i 2) (split i 3) (σ 2) (σ 3)) ||
      (meets (split i 0) (split i 1) (σ 2) (σ 3) && meets (split i 2) (split i 3) (σ 0) (σ 1)))
        = true := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  generalize σ 0 = a at *
  generalize σ 1 = b at *
  generalize σ 2 = c at *
  generalize σ 3 = d at *
  revert a b c d
  decide

open Finset Filter Topology
open scoped Classical Matrix
open FiniteMath.Boundary (Sample realMat pos neg prob weight colMass)
open FiniteMath.Boundary.Links (agree agree_iff rankEvent tripleTerm pairsTerm)

variable {n : ℕ} {ρ δ : ℝ}

theorem agree_copy {A : Board n} {i j : Fin n} : agree A i j ↔ ∃ s, Copy A i j s := agree_iff

theorem agree_symm {A : Board n} {i j : Fin n} (h : agree A i j) : agree A j i := by
  rcases h with h | h
  · exact Or.inl fun l => (h l).symm
  · exact Or.inr fun l => by rw [h l, neg_neg]

theorem agree_trans {A : Board n} {i j k : Fin n} (h : agree A i j) (h' : agree A j k) :
    agree A i k := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl fun l => by rw [h l, h' l]
  · exact Or.inr fun l => by rw [h l, h' l]
  · exact Or.inr fun l => by rw [h l, h' l]
  · exact Or.inl fun l => by rw [h l, h' l, neg_neg]

/-- An injective list of labels is an increasing list in another order. -/
theorem sorted {k : ℕ} (e : Fin k ↪ Fin n) :
    ∃ (f : Fin k ↪o Fin n) (σ : Equiv.Perm (Fin k)), ∀ a, e a = f (σ a) := by
  have hc : (univ.map e).card = k := by simp
  let f := (univ.map e).orderEmbOfFin hc
  have hr (a) : ∃ b, f b = e a := by
    have : e a ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      simp
    exact this
  choose g hg using hr
  have hi : Function.Injective g := fun a b h => e.injective (by rw [← hg, ← hg, h])
  exact ⟨f, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi), fun a => (hg a).symm⟩

theorem triple_iff (A : Board n) : (∃ e s t, TripleAt e s t A) ↔ FiniteMath.Boundary.Links.triple A := by
  constructor
  · rintro ⟨e, s, t, h, h'⟩
    exact ⟨e.toEmbedding, agree_copy.mpr ⟨s, h⟩, agree_copy.mpr ⟨t, h'⟩⟩
  · rintro ⟨e, h, h'⟩
    obtain ⟨f, σ, hf⟩ := sorted e
    have h0 (a) : agree A (e 0) (e a) := by
      fin_cases a
      · exact Or.inl fun _ => rfl
      · exact h
      · exact h'
    have hall (a b) : agree A (f a) (f b) := by
      have ha := h0 (σ.symm a)
      have hb := h0 (σ.symm b)
      rw [hf (σ.symm a), σ.apply_symm_apply] at ha
      rw [hf (σ.symm b), σ.apply_symm_apply] at hb
      exact agree_trans (agree_symm ha) hb
    obtain ⟨s, hs⟩ := agree_copy.mp (hall 0 1)
    obtain ⟨t, ht⟩ := agree_copy.mp (hall 0 2)
    exact ⟨f, s, t, hs, ht⟩

theorem pairs_iff (A : Board n) : (∃ e i s t, PairsAt e i s t A) ↔ FiniteMath.Boundary.Links.pairs A := by
  constructor
  · rintro ⟨e, i, s, t, h, h'⟩
    refine ⟨⟨fun a => e (split i a), fun a b hab => ?_⟩, agree_copy.mpr ⟨s, h⟩, agree_copy.mpr ⟨t, h'⟩⟩
    have := e.injective hab
    clear hab h h'
    revert a b i
    decide
  · rintro ⟨e, h, h'⟩
    obtain ⟨f, σ, hf⟩ := sorted e
    rw [hf, hf] at h h'
    obtain ⟨i, hi⟩ := split_cases σ
    simp only [Bool.or_eq_true, Bool.and_eq_true, meets_iff] at hi
    have key : agree A (f (split i 0)) (f (split i 1)) ∧ agree A (f (split i 2)) (f (split i 3)) := by
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases h2 with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [a, b, c, d] <;>
        exact ⟨by first | assumption | exact agree_symm (by assumption),
          by first | assumption | exact agree_symm (by assumption)⟩
    obtain ⟨s, hs⟩ := agree_copy.mp key.1
    obtain ⟨t, ht⟩ := agree_copy.mp key.2
    exact ⟨f, i, s, t, hs, ht⟩

theorem real_board (x : Sample n n) : realMat x = board fun i j => x j i := by
  ext i j
  change ((![0,1,-1] (x j i) : ℤ) : ℝ) = ![0,1,-1] (x j i)
  generalize x j i = a
  fin_cases a <;> simp

theorem seen_triple (x : Sample n n) :
    FiniteMath.Boundary.Links.Crossover.support 3 x ↔ HasTriple (realMat x) := by
  rw [HasTriple, triple_iff, triple_iff]
  exact FiniteMath.Boundary.Links.seen_three_iff x

theorem seen_pairs (x : Sample n n) :
    FiniteMath.Boundary.Links.Crossover.support 4 x ↔ HasPairs (realMat x) := by
  rw [HasPairs, pairs_iff, pairs_iff]
  exact FiniteMath.Boundary.Links.seen_four_iff x

theorem probability_eq (E : Board n → Prop) :
    probability ρ δ E = prob ρ (pos ρ δ) (neg ρ δ) fun x : Sample n n => E (realMat x) := by
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Fin 3) _ _ fun x => ?_
  refine if_congr (iff_of_eq (congrArg E ?_)) ?_ rfl
  · exact (real_board _).symm
  · rw [Finset.prod_comm]
    rfl

theorem total_eq (point : Bool) (n : ℕ) (ρ δ : ℝ) :
    probability ρ δ (Deficient (n := n) point) =
      FiniteMath.Boundary.Links.Crossover.total point n ρ δ := probability_eq _

theorem joint_eq (point : Bool) (E : Board n → Prop) (F : Sample n n → Prop)
    (h : ∀ x, F x ↔ E (realMat x)) :
    probability ρ δ (fun A => Deficient point A ∧ E A) =
      FiniteMath.Boundary.Links.Crossover.joint point ρ δ F := by
  rw [probability_eq, FiniteMath.Boundary.Links.Crossover.joint]
  congr 1
  funext x
  rw [h x]
  rfl

theorem triple_term (n : ℕ) (ρ δ : ℝ) : T n ρ δ = tripleTerm n ρ δ := rfl
theorem pairs_term (n : ℕ) (ρ δ : ℝ) : P n ρ δ = pairsTerm n ρ δ := rfl

end FiniteMath.Verification.ExpansionLinkZeros
end
