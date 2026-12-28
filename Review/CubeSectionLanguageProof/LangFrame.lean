module

public import Review.CubeSectionLanguageProof.LangAffine

@[expose] public section

/-! # Constraints on `k` variables and the local form of (CA)

A constraint `R(x_{v 0}, x_{v 1}, …)` on the variables `Fin k` is the set `cons R v` of the assignments
that satisfy it. It depends only on its variables, the image of `v`. The paper writes such a constraint
with distinct variables and a minor of `R`. Here (CA) is moved to the constraint itself (`ca_local`): if
fixing the variables in `E` to some values `γ` satisfies the constraint whatever the other variables are,
and at least two of its variables lie outside `E`, then the constraint is affine on every cylinder of `E`.
With at most one variable outside `E` this holds without (CA) (`closed3_small`). Cylinders split into two
halves by one more coordinate. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

theorem three_cases (a b c : ZMod 2) : a + b + c = a ∨ a + b + c = b ∨ a + b + c = c := by
  revert a b c; decide

/-! ## Sets that depend on some coordinates -/

section Depends

variable {Y : Type} [DecidableEq Y]

/-- `S` depends only on the coordinates in `V`. -/
def DependsOn (S : Set (Y → ZMod 2)) (V : Finset Y) : Prop :=
  ∀ x y : Y → ZMod 2, (∀ i ∈ V, x i = y i) → x ∈ S → y ∈ S

/-- With at most one coordinate of `V` outside `E`, a set that depends on `V` is affine on every
cylinder of `E`. -/
theorem closed3_small {S : Set (Y → ZMod 2)} {V E : Finset Y} (hS : DependsOn S V)
    (h1 : #(V \ E) ≤ 1) (γ : Y → ZMod 2) : Closed3 (S ∩ cyl E γ) := by
  intro x hx y hy z hz
  refine ⟨?_, closed3_cyl E γ x hx.2 y hy.2 z hz.2⟩
  -- `x + y + z` agrees on `V` with one of `x`, `y`, `z`
  have hw : ∃ w ∈ S ∩ cyl E γ, ∀ i ∈ V \ E, w i = (x + y + z) i := by
    rcases (V \ E).eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
    · exact ⟨x, hx, by simp [he]⟩
    · have hone : ∀ i ∈ V \ E, i = i₀ := fun i hi => card_le_one.1 h1 i hi i₀ hi₀
      rcases three_cases (x i₀) (y i₀) (z i₀) with h | h | h
      · exact ⟨x, hx, fun i hi => by rw [hone i hi]; exact h.symm⟩
      · exact ⟨y, hy, fun i hi => by rw [hone i hi]; exact h.symm⟩
      · exact ⟨z, hz, fun i hi => by rw [hone i hi]; exact h.symm⟩
  obtain ⟨w, hwS, hwV⟩ := hw
  refine hS w _ (fun i hi => ?_) hwS.1
  by_cases hiE : i ∈ E
  · show w i = x i + y i + z i
    rw [hwS.2 i hiE, hx.2 i hiE, hy.2 i hiE, hz.2 i hiE, add_three]
  · exact hwV i (mem_sdiff.2 ⟨hi, hiE⟩)

theorem cyl_insert_sub {E : Finset Y} {i : Y} (hi : i ∉ E) (γ : Y → ZMod 2) (u : ZMod 2) :
    cyl (insert i E) (Function.update γ i u) ⊆ cyl E γ := by
  intro x hx j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [hx j (mem_insert_of_mem hj), Function.update_of_ne hji]

theorem mem_cyl_insert {E : Finset Y} {i : Y} {γ x : Y → ZMod 2} (hx : x ∈ cyl E γ) :
    x ∈ cyl (insert i E) (Function.update γ i (x i)) := by
  intro j hj
  by_cases hji : j = i
  · subst hji; rw [Function.update_self]
  · rw [Function.update_of_ne hji]
    exact hx j ((mem_insert.1 hj).resolve_left hji)

theorem cyl_split {E : Finset Y} {i : Y} (hi : i ∉ E) (γ : Y → ZMod 2) :
    cyl E γ = cyl (insert i E) (Function.update γ i 0) ∪ cyl (insert i E) (Function.update γ i 1) := by
  apply Set.Subset.antisymm
  · intro x hx
    have := mem_cyl_insert (i := i) hx
    rcases zmod2_cases (x i) with h | h
    · rw [h] at this; exact Or.inl this
    · rw [h] at this; exact Or.inr this
  · exact Set.union_subset (cyl_insert_sub hi γ 0) (cyl_insert_sub hi γ 1)

theorem cyl_disjoint (E : Finset Y) (i : Y) (γ : Y → ZMod 2) :
    Disjoint (cyl (insert i E) (Function.update γ i 0)) (cyl (insert i E) (Function.update γ i 1)) := by
  rw [Set.disjoint_left]
  intro x h0 h1
  have a := h0 i (mem_insert_self i E)
  have b := h1 i (mem_insert_self i E)
  rw [Function.update_self] at a b
  rw [a] at b
  exact absurd b (by decide)

theorem ncard_split [Fintype Y] (S : Set (Y → ZMod 2)) {E : Finset Y} {i : Y} (hi : i ∉ E)
    (γ : Y → ZMod 2) :
    (S ∩ cyl E γ).ncard = (S ∩ cyl (insert i E) (Function.update γ i 0)).ncard +
      (S ∩ cyl (insert i E) (Function.update γ i 1)).ncard := by
  rw [cyl_split hi γ, Set.inter_union_distrib_left]
  exact Set.ncard_union_eq ((cyl_disjoint E i γ).mono Set.inter_subset_right Set.inter_subset_right)

theorem ncard_cyl_insert [Fintype Y] {E : Finset Y} {i : Y} (hi : i ∉ E) (γ : Y → ZMod 2)
    (u : ZMod 2) : (cyl E γ).ncard = 2 * (cyl (insert i E) (Function.update γ i u)).ncard := by
  rw [ncard_cyl, ncard_cyl, card_insert_of_notMem hi]
  have : #(insert i E) ≤ Fintype.card Y := card_le_univ _
  rw [card_insert_of_notMem hi] at this
  rw [show Fintype.card Y - #E = Fintype.card Y - (#E + 1) + 1 by omega, pow_succ, mul_comm]

theorem cyl_sub_iff {S : Set (Y → ZMod 2)} {E : Finset Y} {i : Y} (hi : i ∉ E) (γ : Y → ZMod 2) :
    cyl E γ ⊆ S ↔ cyl (insert i E) (Function.update γ i 0) ⊆ S ∧
      cyl (insert i E) (Function.update γ i 1) ⊆ S := by
  rw [cyl_split hi γ, Set.union_subset_iff]

end Depends

/-! ## Constraints -/

variable {k : ℕ}

/-- The assignments that satisfy the constraint `R(x_{v 0}, x_{v 1}, …)`. -/
def cons (R : Relation) (v : Fin R.arity → Fin k) : Set (Fin k → ZMod 2) :=
  {x | (fun i => x (v i)) ∈ R.tuples}

/-- The variables of the constraint. -/
def vars (R : Relation) (v : Fin R.arity → Fin k) : Finset (Fin k) := univ.image v

theorem mem_vars (R : Relation) (v : Fin R.arity → Fin k) (a : Fin R.arity) : v a ∈ vars R v :=
  mem_image_of_mem v (mem_univ a)

theorem card_vars (R : Relation) (v : Fin R.arity → Fin k) : #(vars R v) ≤ R.arity := by
  calc #(vars R v) ≤ #(univ : Finset (Fin R.arity)) := card_image_le
    _ = R.arity := by simp

theorem cons_depends (R : Relation) (v : Fin R.arity → Fin k) : DependsOn (cons R v) (vars R v) := by
  intro x y h hx
  have : (fun i => y (v i)) = (fun i => x (v i)) := funext fun a => (h _ (mem_vars R v a)).symm
  show (fun i => y (v i)) ∈ R.tuples
  rw [this]; exact hx

/-- A constraint with an affine relation is affine. -/
theorem closed3_cons {R : Relation} (hR : IsAffine R.tuples) (v : Fin R.arity → Fin k) :
    Closed3 (cons R v) := by
  have h := closed3_of_isAffine hR
  let f : (Fin k → ZMod 2) →+ (Fin R.arity → ZMod 2) :=
    { toFun := fun x i => x (v i), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact h.preimage f

/-- The local form of (CA). -/
theorem ca_local {L : Set Relation} (hL : CA L) {R : Relation} (hR : R ∈ L)
    (v : Fin R.arity → Fin k) (E : Finset (Fin k)) (h2 : 2 ≤ #(vars R v \ E))
    {γ : Fin k → ZMod 2} (hfull : cyl E γ ⊆ cons R v) (γ' : Fin k → ZMod 2) :
    Closed3 (cons R v ∩ cyl E γ') := by
  set V := vars R v with hV
  set s := Fintype.card V
  let e : V ≃ Fin s := Fintype.equivFin V
  let p : Fin R.arity → Fin s := fun a => e ⟨v a, mem_vars R v a⟩
  have hp : Function.Surjective p := by
    intro b
    obtain ⟨a, -, ha⟩ := mem_image.1 (e.symm b).2
    refine ⟨a, ?_⟩
    show e ⟨v a, _⟩ = b
    rw [show (⟨v a, mem_vars R v a⟩ : V) = e.symm b from Subtype.ext ha, Equiv.apply_symm_apply]
  let π : (Fin k → ZMod 2) → (Fin s → ZMod 2) := fun x b => x (e.symm b).1
  have hπ : ∀ x, x ∈ cons R v ↔ π x ∈ minor R p := by
    intro x
    show (fun i => x (v i)) ∈ R.tuples ↔ (fun i => x (e.symm (e ⟨v i, _⟩)).1) ∈ R.tuples
    simp only [Equiv.symm_apply_apply]
  let B : Finset (Fin s) := univ.filter fun b => (e.symm b).1 ∈ E
  have hB : 2 ≤ s - #B := by
    refine h2.trans ?_
    have hc : #Bᶜ = s - #B := by rw [card_compl, Fintype.card_fin]
    rw [← hc]
    obtain ⟨i₀, hi₀⟩ : (V \ E).Nonempty := card_pos.1 (by omega)
    refine card_le_card_of_injOn
      (fun i => if h : i ∈ V then e ⟨i, h⟩ else e ⟨i₀, (mem_sdiff.1 hi₀).1⟩) ?_ ?_
    · intro i hi
      obtain ⟨hiV, hiE⟩ := mem_sdiff.1 hi
      simp only [B, coe_compl, coe_filter, Set.mem_compl_iff, Set.mem_ofPred_eq, mem_univ,
        true_and, dite_eq_left hiV, Equiv.symm_apply_apply]
      exact hiE
    · intro i hi j hj hij
      have hiV := (mem_sdiff.1 hi).1
      have hjV := (mem_sdiff.1 hj).1
      simp only [dite_eq_left hiV, dite_eq_left hjV] at hij
      exact congrArg Subtype.val (e.injective hij)
  have hBE : ∀ b ∈ B, (e.symm b).1 ∈ E := fun b hb => (mem_filter.1 hb).2
  -- the full restriction
  let β : B → ZMod 2 := fun b => γ (e.symm b.1).1
  have hfull' : restrict (minor R p) B β = Set.univ := by
    rw [restrict_full]
    intro z hz
    let x : Fin k → ZMod 2 := fun i => if h : i ∈ V then z (e ⟨i, h⟩) else γ i
    have hxz : π x = z := by
      funext b
      show (if h : (e.symm b).1 ∈ V then z (e ⟨(e.symm b).1, h⟩) else γ (e.symm b).1) = z b
      rw [dite_eq_left (e.symm b).2]
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    have hx : x ∈ cyl E γ := by
      intro i hi
      show (if h : i ∈ V then z (e ⟨i, h⟩) else γ i) = γ i
      split_ifs with h
      · have hb : e ⟨i, h⟩ ∈ B := by
          simp only [B, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]; exact hi
        rw [hz _ hb]
        simp only [ext, dite_eq_left hb, β, Equiv.symm_apply_apply]
      · rfl
    rw [← hxz, ← hπ]
    exact hfull hx
  have hca := hL R hR s p hp B hB ⟨β, hfull'⟩ (fun b => γ' (e.symm b.1).1)
  rw [restrict_affine] at hca
  have hcyl : ∀ x ∈ cyl E γ', π x ∈ cyl B (ext B (fun b => γ' (e.symm b.1).1)) := by
    intro x hx b hb
    show x (e.symm b).1 = _
    simp only [ext, dite_eq_left hb]
    exact hx _ (hBE b hb)
  intro x hx y hy z hz
  refine ⟨?_, closed3_cyl E γ' x hx.2 y hy.2 z hz.2⟩
  rw [hπ]
  exact (hca _ ⟨(hπ x).1 hx.1, hcyl x hx.2⟩ _ ⟨(hπ y).1 hy.1, hcyl y hy.2⟩
    _ ⟨(hπ z).1 hz.1, hcyl z hz.2⟩).1

/-- If one cylinder of `E` lies in the constraint, the constraint is affine on every cylinder of `E`. -/
theorem closed3_of_full {L : Set Relation} (hL : CA L) {R : Relation} (hR : R ∈ L)
    (v : Fin R.arity → Fin k) (E : Finset (Fin k)) {γ : Fin k → ZMod 2}
    (hfull : cyl E γ ⊆ cons R v) (γ' : Fin k → ZMod 2) : Closed3 (cons R v ∩ cyl E γ') := by
  rcases le_or_gt 2 #(vars R v \ E) with h | h
  · exact ca_local hL hR v E h hfull γ'
  · exact closed3_small (cons_depends R v) (by omega) γ'

end FiniteMath.Verification.CubeSectionLanguages.Lang
