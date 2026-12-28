module

public import Review.NearFair.Analytic.Restriction
public import Review.NearFair.Analytic.Dimension
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Choosing the canonical unfrozen subfamily

Two disjoint groups with sufficient cardinalities have an injective
selection, with the first group listed first. The specialization removes a
frozen coordinate set from an initial segment and its complement. The
final theorem supplies an actually admissible reduced box, not a premise
asserting that one exists.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Finset

noncomputable section

theorem exists_select_disjoint {n a b : ℕ} (S T : Finset (Fin n))
    (hST : Disjoint S T) (ha : a ≤ S.card) (hb : b ≤ T.card) :
    ∃ e : Fin (a + b) ↪ Fin n,
      (∀ i : Fin a, e (Fin.castAdd b i) ∈ S) ∧
      (∀ j : Fin b, e (Fin.natAdd a j) ∈ T) := by
  classical
  obtain ⟨eS, hS⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin a) (s := S) (by simpa using ha)
  obtain ⟨eT, hT⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin b) (s := T) (by simpa using hb)
  have heS (i : Fin a) : eS i ∈ S := hS ⟨i, rfl⟩
  have heT (j : Fin b) : eT j ∈ T := hT ⟨j, rfl⟩
  let f : Fin (a + b) → Fin n := Fin.addCases eS eT
  have hf : Function.Injective f := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        have h := eS.injective (by simpa [f] using hij)
        exact congrArg (Fin.castAdd b) h
      | right j =>
        have h : eS i = eT j := by simpa [f] using hij
        exact False.elim ((Finset.disjoint_left.mp hST) (heS i) (h ▸ heT j))
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have h : eT i = eS j := by simpa [f] using hij
        exact False.elim ((Finset.disjoint_left.mp hST) (h ▸ heS j) (heT i))
      | right j =>
        have h := eT.injective (by simpa [f] using hij)
        exact congrArg (Fin.natAdd a) h
  exact ⟨⟨f, hf⟩, fun i => by simpa [f] using heS i,
    fun j => by simpa [f] using heT j⟩

/-- Select `a` indices below `d` and `b` indices at least `d`, all outside
`F`. Each group has been budgeted for the full size `r` of `F`, so the
selection is uniform in how the frozen coordinates are distributed. -/
theorem exists_select_unfrozen {n d a b r : ℕ} (hd : d ≤ n)
    (ha : a + r ≤ d) (hb : b + r ≤ n - d) (F : Finset (Fin n)) (hF : F.card ≤ r) :
    ∃ e : Fin (a + b) ↪ Fin n,
      (∀ i : Fin (a + b), e i ∉ F) ∧
      (∀ i : Fin a, (e (Fin.castAdd b i) : ℕ) < d) ∧
      (∀ j : Fin b, d ≤ (e (Fin.natAdd a j) : ℕ)) := by
  classical
  let S : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hd)
  have hScard : S.card = d := by simp [S]
  have hSmem (i : Fin n) : i ∈ S ↔ (i : ℕ) < d := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.2
    · intro hi
      refine ⟨⟨i, hi⟩, ?_⟩
      apply Fin.ext
      rfl
  have hScard' : Sᶜ.card = n - d := by rw [Finset.card_compl, Fintype.card_fin, hScard]
  have hSa : a ≤ (S \ F).card := by
    have h := Finset.le_card_sdiff F S
    omega
  have hTb : b ≤ (Sᶜ \ F).card := by
    have h := Finset.le_card_sdiff F Sᶜ
    omega
  have hdis : Disjoint (S \ F) (Sᶜ \ F) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hj).1) (Finset.mem_sdiff.mp hi).1
  obtain ⟨e, heS, heT⟩ := exists_select_disjoint (S \ F) (Sᶜ \ F) hdis hSa hTb
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => exact (Finset.mem_sdiff.mp (heS i)).2
    | right j => exact (Finset.mem_sdiff.mp (heT j)).2
  · intro i
    exact (hSmem _).1 (Finset.mem_sdiff.mp (heS i)).1
  · intro j
    have hj := Finset.mem_compl.mp (Finset.mem_sdiff.mp (heT j)).1
    exact Nat.le_of_not_gt (fun h => hj ((hSmem _).2 h))

/-- The selector has the exact split/interval type pattern prescribed by
the new floor count and therefore gives a Tikhomirov-admissible box. -/
theorem exists_admissible_selection {N n a b r : ℕ} {K δ d : ℝ}
    {A : Fin n → Finset ℤ} (hA : Admissible N n K δ A)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd0 : 0 ≤ d) (hfloor : ⌊d * (a + b)⌋₊ = a)
    (ha : a + r ≤ ⌊δ * n⌋₊) (hb : b + r ≤ n - ⌊δ * n⌋₊)
    (hnm : n < 2 * (a + b))
    (hmax : ∀ i : Fin n, ∀ z ∈ A i, (z : ℝ) ≤ (n : ℝ) * N / 2)
    (F : Finset (Fin n)) (hF : F.card ≤ r) :
    ∃ e : Fin (a + b) ↪ Fin n,
      (∀ i, e i ∉ F) ∧ Admissible N (a + b) (K ^ 2) d (fun i => A (e i)) := by
  have hδn : 0 ≤ δ * n := mul_nonneg hδ0 (Nat.cast_nonneg _)
  have hdn : ⌊δ * n⌋₊ ≤ n :=
    Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨e, havoid, heS, heT⟩ := exists_select_unfrozen hdn ha hb F hF
  refine ⟨e, havoid, admissible_restrict hA hN hK e hnm ?_ ?_ hmax⟩
  · intro i hi
    induction i using Fin.addCases with
    | left i =>
      have hlo := Nat.floor_le (mul_nonneg hd0 (Nat.cast_nonneg (a + b)))
      push_cast at hlo
      rw [hfloor] at hlo
      have hi' : ((i : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast i.2
      simp only [Fin.val_castAdd] at hi
      push_cast at hi
      linarith
    | right j =>
      have hupper := Nat.lt_floor_add_one (δ * n)
      have hj : (⌊δ * n⌋₊ : ℝ) ≤ (e (Fin.natAdd a j) : ℝ) := by
        exact_mod_cast heT j
      linarith
  · intro i hi
    induction i using Fin.addCases with
    | left i =>
      have hlo := Nat.floor_le hδn
      have hj : (e (Fin.castAdd b i) : ℝ) + 1 ≤ ⌊δ * n⌋₊ := by
        exact_mod_cast heS i
      linarith
    | right j =>
      have hupper := Nat.lt_floor_add_one (d * (a + b))
      rw [hfloor] at hupper
      simp only [Fin.val_natAdd] at hi
      push_cast at hi
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith

end

end FiniteMath.NearFair.Analytic
