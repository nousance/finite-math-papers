module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Filling a small set of positions to recover rank

Paper 11, prescribed counts companion, §3. The positions, their alphabets
and the matrix entries are separate. An entry can be fixed or depend on
one position, and one position can affect many matrix entries. -/

noncomputable section

namespace FiniteMath.Verification.SymmetricRepair
open Matrix Finset
open scoped Classical

variable {ι : Type} {B : ι → Type} {I J : Type}

/-- The positions and the two options on each are fixed before the other
positions are filled. For every input we may change only those positions. -/
def Repair (d : ℕ) (P : ((i : ι) → B i) → Prop) : Prop :=
  ∃ (s : Finset ι) (a b : (i : ι) → B i), s.card ≤ d ∧
    ∀ y : (i : ι) → B i, ∃ z : (i : ι) → B i, (∀ i ∉ s, z i = y i) ∧ (∀ i ∈ s, z i = a i ∨ z i = b i) ∧ P z

open Function

/-- If no one-coordinate change is seen, all outputs are equal. -/
private theorem unchanged [Fintype ι] {G : Type} (f : ((i : ι) → B i) → G)
    (h : ∀ y i a, f (update y i a) = f y) (x y) : f x = f y := by
  have aux (s : Finset ι) : f (s.piecewise x y) = f y := by
    induction s using Finset.induction_on with
    | empty => rw [piecewise_empty]
    | @insert i s _ ih => rw [piecewise_insert, h, ih]
  simpa only [piecewise_univ] using aux univ

/-- A nonzero difference uses the tested coordinate. All surviving pieces
therefore depend on at most one fewer coordinate than before. -/
private theorem drop_coordinate {G : Type} [AddCommGroup G] {d : ℕ}
    (f : ((i : ι) → B i) → G) {s : Finset ι} (hc : s.card ≤ d+1)
    (hf : DependsOn f (s : Set ι)) (i : ι) (a b : B i) :
    ∃ t : Finset ι, t.card ≤ d ∧
      DependsOn (fun y => f (update y i a) - f (update y i b)) (t : Set ι) := by
  by_cases hi : i ∈ s
  · refine ⟨s.erase i, Nat.le_of_lt_succ ((card_erase_lt_of_mem hi).trans_le hc), ?_⟩
    intro x y hxy
    have step (c : B i) : f (update x i c) = f (update y i c) := by
      apply hf
      intro j hj
      by_cases he : j = i
      · subst j
        simp
      rw [update_of_ne he, update_of_ne he]
      exact hxy j (Finset.mem_erase.mpr ⟨he, hj⟩)
    exact congrArg₂ (· - ·) (step a) (step b)
  · have zero (x) : f (update x i a) = f (update x i b) := by
      apply hf
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi hj
      rw [update_of_ne ne, update_of_ne ne]
    refine ⟨∅, by simp, ?_⟩
    intro x y _
    simp only [zero, sub_self]

/-- Choose as many columns as the rank, keeping that rank. -/
private theorem select_columns {K : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) :
    ∃ c : Fin A.rank → J, (A.submatrix id c).rank = A.rank := by
  obtain ⟨T, f, inj, hs, hl⟩ := exists_linearIndependent' K A.col
  let _ : Fintype T := Fintype.ofInjective f inj
  have e : Fintype.card T = A.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hl, Set.finrank, hs,
      Matrix.finrank_span_range_col]
  let u := (Fintype.equivFinOfCardEq e).symm
  refine ⟨f ∘ u, ?_⟩
  rw [← Matrix.finrank_span_range_col]
  change Module.finrank K ↥(Submodule.span K (Set.range ((A.col ∘ f) ∘ u))) = A.rank
  rw [u.surjective.range_comp, hs, Matrix.finrank_span_range_col]

/-- Extract a nonsingular maximal minor, including rank zero. -/
private theorem full_minor {K : Type} [Field K] [Fintype I] [Fintype J] (A : Matrix I J K) :
    ∃ (r : Fin A.rank → I) (c : Fin A.rank → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := select_columns A
  have cols : ∀ (B : Matrix (Fin A.rank) I K), B.rank = A.rank →
      ∃ r : Fin A.rank → I, (B.submatrix id r).rank = A.rank := by
    intro B hb
    obtain ⟨r, hr⟩ := select_columns B
    generalize B.rank = n at r hr hb
    subst n
    exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := cols (A.submatrix id c)ᵀ (by rw [rank_transpose, hc])
  refine ⟨r, c, ?_⟩
  change (A.submatrix r c)ᵀ.rank = A.rank at hr
  rw [rank_transpose] at hr
  have onto : Surjective (A.submatrix r c).mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [hr, Fintype.card_fin])
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp onto)).ne_zero


/-- Each summand sees at most d positions. No bound on the number of summands. -/
theorem repair_sum [Fintype ι] {T G : Type} [Fintype T] [AddCommGroup G] {d : ℕ}
    (g : T → ((i : ι) → B i) → G)
    (locality : ∀ t, ∃ s : Finset ι, s.card ≤ d ∧ DependsOn (g t) (s : Set ι))
    (x : (i : ι) → B i) (hx : ∑ t, g t x ≠ 0) :
    Repair d (fun z => ∑ t, g t z ≠ 0) := by
  induction d generalizing g x with
  | zero =>
    refine ⟨∅, x, x, by simp, fun y => ⟨y, by simp, by simp, ?_⟩⟩
    have same : ∑ t, g t y = ∑ t, g t x := by
      refine sum_congr rfl fun t _ => ?_
      obtain ⟨s, hc, h⟩ := locality t
      rw [Nat.le_zero, Finset.card_eq_zero] at hc
      subst s
      exact h (by simp)
    exact same.trans_ne hx
  | succ d ih =>
    let f := fun y => ∑ t, g t y
    by_cases constant : ∀ y i a, f (update y i a) = f y
    · refine ⟨∅, x, x, by simp, fun y => ⟨y, by simp, by simp, ?_⟩⟩
      exact (unchanged f constant y x).trans_ne hx
    push Not at constant
    obtain ⟨w, i, u, diff⟩ := constant
    let h := fun t y => g t (update y i u) - g t (update y i (w i))
    have local' (t) : ∃ s : Finset ι, s.card ≤ d ∧ DependsOn (h t) (s : Set ι) := by
      obtain ⟨s, hs, hg⟩ := locality t
      exact drop_coordinate (g t) hs hg i u (w i)
    have nz : ∑ t, h t w ≠ 0 := by
      simpa only [h, sum_sub_distrib, update_eq_self, sub_ne_zero, f] using diff
    obtain ⟨s, a, b, hs, ok⟩ := ih h local' w nz
    refine ⟨insert i s, update a i u, update b i (w i),
      (card_insert_le i s).trans (Nat.add_le_add_right hs 1), ?_⟩
    intro y
    obtain ⟨z, out, inside, good⟩ := ok y
    have choose (c : B i) (hc : c = u ∨ c = w i) (suc : f (update z i c) ≠ 0) :
        ∃ z', (∀ j ∉ insert i s, z' j = y j) ∧
          (∀ j ∈ insert i s, z' j = update a i u j ∨ z' j = update b i (w i) j) ∧
          f z' ≠ 0 := by
      refine ⟨update z i c, ?_, ?_, suc⟩
      · intro j hj
        simp only [mem_insert, not_or] at hj
        rw [update_of_ne hj.1, out j hj.2]
      intro j hj
      by_cases he : j = i
      · subst j; simpa using hc
      rw [update_of_ne he, update_of_ne he, update_of_ne he]
      exact inside j ((mem_insert.mp hj).resolve_left he)
    by_cases ha : f (update z i u) = 0
    · apply choose (w i) (Or.inr rfl)
      intro hb
      apply good
      dsimp only [h]
      rw [sum_sub_distrib, show ∑ t, g t (update z i u) = 0 from ha,
        show ∑ t, g t (update z i (w i)) = 0 from hb, sub_zero]
    exact choose u (Or.inl rfl) ha

#print axioms repair_sum

/-- A square determinant on any pattern of repeated positions. -/
theorem repair_det [Fintype ι] [Fintype I] [DecidableEq I] {K : Type} [CommRing K]
    (A : ((i : ι) → B i) → Matrix I I K)
    (entry : ∀ i j, ∃ s : Finset ι, s.card ≤ 1 ∧
      DependsOn (fun x => A x i j) (s : Set ι))
    (x : (i : ι) → B i) (hx : (A x).det ≠ 0) :
    Repair (Fintype.card I) (fun z => (A z).det ≠ 0) := by
  let g := fun (σ : Equiv.Perm I) (y : (i : ι) → B i) =>
    Equiv.Perm.sign σ • ∏ j, A y (σ j) j
  have local' (σ : Equiv.Perm I) :
      ∃ s : Finset ι, s.card ≤ Fintype.card I ∧ DependsOn (g σ) (s : Set ι) := by
    choose s hs he using fun j => entry (σ j) j
    refine ⟨univ.biUnion s, ?_, ?_⟩
    · apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _ : I, 1 := sum_le_sum fun j _ => hs j
        _ = _ := by simp
    intro y z h
    apply congrArg (Equiv.Perm.sign σ • ·)
    exact prod_congr rfl fun j _ => he j fun i hi =>
      h i (mem_biUnion.mpr ⟨j, mem_univ _, hi⟩)
  simpa only [Matrix.det_apply, g] using repair_sum g local' x (by
    simpa only [Matrix.det_apply, g] using hx)

#print axioms repair_det

/-- Restore at least the rank of the witness, hence exactly the maximum
when the witness maximizes the rank. Rectangular matrices are allowed. -/
theorem repair_rank [Fintype ι] [Fintype I] [Fintype J] {K : Type} [Field K]
    (A : ((i : ι) → B i) → Matrix I J K)
    (entry : ∀ i j, ∃ s : Finset ι, s.card ≤ 1 ∧
      DependsOn (fun x => A x i j) (s : Set ι))
    (x : (i : ι) → B i) :
    Repair (A x).rank (fun z => (A x).rank ≤ (A z).rank) := by
  obtain ⟨r, c, hx⟩ := full_minor (A x)
  obtain ⟨s, a, b, hs, ok⟩ := repair_det (fun y => (A y).submatrix r c)
    (fun i j => entry (r i) (c j)) x hx
  refine ⟨s, a, b, by simpa using hs, ?_⟩
  intro y
  obtain ⟨z, ho, hi, hz⟩ := ok y
  refine ⟨z, ho, hi, ?_⟩
  simpa only [Matrix.rank_of_det_ne_zero hz, Fintype.card_fin] using
    (A z).rank_submatrix_le r c

#print axioms repair_rank

/-- Adjoin a hub and its private leaf. The old indices are doubly wrapped;
`some none` is the hub and `none` the leaf. -/
def attach {K : Type} [Field K] (A : Matrix I J K) (u : I → K) (v : J → K) (c : K) :
    Matrix (Option (Option I)) (Option (Option J)) K :=
  Matrix.of fun i j => match i, j with
    | some (some i), some (some j) => A i j
    | some (some i), some none => u i
    | some none, some (some j) => v j
    | some none, some none => c
    | some none, none | none, some none => 1
    | _, _ => 0

/-- The rank increase is two for every choice of the hub's incident entries. -/
theorem attach_rank [Fintype I] [Fintype J] {K : Type} [Field K]
    (A : Matrix I J K) (u : I → K) (v : J → K) (c : K) :
    (attach A u v c).rank = A.rank + 2 := by
  let P := attach A u v c
  let ker := LinearMap.ker P.mulVecLin
  have eq (z : Option (Option J) → K) :
      z ∈ ker ↔ z (some none) = 0 ∧
        (fun j => z (some (some j))) ∈ LinearMap.ker A.mulVecLin ∧
        z none = -∑ j, v j * z (some (some j)) := by
    simp only [ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Matrix.mulVec,
      dotProduct, Pi.zero_apply]
    simp [P, attach, Fintype.sum_option, Option.forall, Matrix.of_apply]
    intro hz
    simp [hz, add_eq_zero_iff_eq_neg, and_comm]
  let proj : ker →ₗ[K] LinearMap.ker A.mulVecLin :=
    { toFun := fun z => ⟨fun j => z.val (some (some j)), ((eq _).mp z.property).2.1⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro k a; rfl }
  have bij : Bijective proj := by
    constructor
    · intro x y he
      have same (j : J) : x.val (some (some j)) = y.val (some (some j)) :=
        congrFun (congrArg Subtype.val he) j
      have hx := (eq _).mp x.property
      have hy := (eq _).mp y.property
      apply Subtype.ext
      funext i
      match i with
      | none => simp only [hx.2.2, hy.2.2, same]
      | some none => exact hx.1.trans hy.1.symm
      | some (some j) => exact same j
    · intro z
      let w : Option (Option J) → K
        | none => -∑ j, v j * z.val j
        | some none => 0
        | some (some j) => z.val j
      exact ⟨⟨w, (eq w).mpr ⟨rfl, z.property, rfl⟩⟩, rfl⟩
  have card := (LinearEquiv.ofBijective proj bij).finrank_eq
  have left := P.mulVecLin.finrank_range_add_finrank_ker
  have right := A.mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_option] at left right
  change Module.finrank K ↥(LinearMap.ker P.mulVecLin) = _ at card
  rw [card] at left
  change P.rank = A.rank + 2
  omega

#print axioms attach_rank

end FiniteMath.Verification.SymmetricRepair
