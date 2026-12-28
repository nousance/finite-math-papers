module

public import FiniteMath.LostPrinciple.Free
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Types up to a group of permutations of the slots, and what reports show of them
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostTypes

variable {ι : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

/-- The vectors of slot probabilities. -/
def Simplex (ι : Type*) [Fintype ι] : Type _ :=
  {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

instance : TopologicalSpace (Simplex ι) :=
  inferInstanceAs (TopologicalSpace {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})

def renamed (G : Subgroup (Equiv.Perm ι)) : Setoid (Simplex ι) where
  r p q := ∃ σ ∈ G, ∀ i, p.1 (σ i) = q.1 i
  iseqv :=
    { refl := fun _ => ⟨1, G.one_mem, fun _ => rfl⟩
      symm := fun ⟨σ, hσ, h⟩ => ⟨σ⁻¹, G.inv_mem hσ, fun i => by rw [← h]; simp⟩
      trans := fun ⟨σ, hσ, h⟩ ⟨τ, hτ, k⟩ =>
        ⟨σ * τ, G.mul_mem hσ hτ, fun i => by rw [Equiv.Perm.mul_apply, h, k]⟩ }

/-- The types: vectors of slot probabilities up to the renamings in G. -/
def Types (G : Subgroup (Equiv.Perm ι)) : Type _ := Quotient (renamed G)

instance (G : Subgroup (Equiv.Perm ι)) : TopologicalSpace (Types G) :=
  inferInstanceAs (TopologicalSpace (Quotient (renamed G)))
instance (G : Subgroup (Equiv.Perm ι)) : MeasurableSpace (Types G) := borel _
instance (G : Subgroup (Equiv.Perm ι)) : BorelSpace (Types G) := ⟨rfl⟩

/-- The type of a vector. -/
def typeOf (G : Subgroup (Equiv.Perm ι)) (p : Simplex ι) : Types G := Quotient.mk (renamed G) p

def count {n : ℕ} (x : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

def alike (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x y : Fin n → ι) : Prop :=
  ∃ σ ∈ G, ∀ i, count x (σ i) = count y i

theorem prod_count {n : ℕ} (y : Fin n → ι) (p : ι → ℝ) :
    ∏ j, p (y j) = ∏ i, p i ^ count y i := by
  rw [← Finset.prod_fiberwise (s := univ) (g := y)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => p i) (by simp +contextual), Finset.prod_const, count]

theorem count_rename {n : ℕ} (σ : Equiv.Perm ι) (x : Fin n → ι) (i : ι) :
    count (fun j => σ (x j)) (σ i) = count x i := by
  simp [count]

theorem alike_refl (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) : alike G x x :=
  ⟨1, G.one_mem, fun _ => rfl⟩

theorem alike_rename (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x y : Fin n → ι) {σ : Equiv.Perm ι}
    (hσ : σ ∈ G) : alike G x (fun j => σ (y j)) ↔ alike G x y := by
  constructor
  · rintro ⟨τ, hc, hn⟩
    exact ⟨τ * σ, G.mul_mem hc hσ, fun i => by rw [Equiv.Perm.mul_apply, hn, count_rename]⟩
  · rintro ⟨τ, hc, hn⟩
    refine ⟨τ * σ⁻¹, G.mul_mem hc (G.inv_mem hσ), fun i => ?_⟩
    rw [Equiv.Perm.mul_apply, hn, ← count_rename σ]
    simp

/-- Renaming the results with the report of x permutes them. -/
theorem sum_alike (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) {σ : Equiv.Perm ι}
    (hσ : σ ∈ G) {M : Type*} [AddCommMonoid M] (f : (Fin n → ι) → M) :
    ∑ y : Fin n → ι with alike G x y, f (fun j => σ (y j)) =
      ∑ y : Fin n → ι with alike G x y, f y := by
  refine Finset.sum_nbij' (fun y j => σ (y j)) (fun y j => σ⁻¹ (y j)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simpa [alike_rename G x y hσ] using hy
  · intro y hy
    have := alike_rename G x y (G.inv_mem hσ)
    simpa [← this] using hy
  · intro y _
    simp
  · intro y _
    simp
  · intro y _
    rfl

/-- Probability of the report of x for a type. -/
def chance (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) : Types G → ℝ :=
  Quotient.lift (fun p : Simplex ι => ∑ y : Fin n → ι with alike G x y, ∏ j, p.1 (y j)) (by
    rintro p q ⟨σ, hσ, h⟩
    simp only [← h]
    exact (sum_alike G x hσ fun y => ∏ j, p.1 (y j)).symm)

/-- The functions on types given by invariant polynomials of degree at most n. -/
def shown (G : Subgroup (Equiv.Perm ι)) (n : ℕ) : Submodule ℝ C(Types G, ℝ) where
  carrier := {f | ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ n ∧
    (∀ σ ∈ G, MvPolynomial.rename σ P = P) ∧ ∀ p, f (typeOf G p) = MvPolynomial.eval p.1 P}
  add_mem' := by
    rintro f g ⟨P, dP, iP, eP⟩ ⟨Q, dQ, iQ, eQ⟩
    exact ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le dP dQ),
      fun σ hσ => by rw [map_add, iP σ hσ, iQ σ hσ], fun p => by simp [eP, eQ]⟩
  zero_mem' := ⟨0, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro c f ⟨P, dP, iP, eP⟩
    exact ⟨c • P, (MvPolynomial.totalDegree_smul_le _ _).trans dP,
      fun σ hσ => by rw [map_smul, iP σ hσ], fun p => by simp [eP]⟩

/-! ## Topology of the set of types -/

theorem simplex_compact : IsCompact {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have h : {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} =
        (⋂ i, {p : ι → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p
      simp
    rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro p hp
    exact ⟨hp.1, fun i => (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans hp.2.le⟩

instance : CompactSpace (Simplex ι) := isCompact_iff_compactSpace.mp simplex_compact

instance (G : Subgroup (Equiv.Perm ι)) : CompactSpace (Types G) :=
  inferInstanceAs (CompactSpace (Quotient (renamed G)))

theorem coe_continuous : Continuous (fun p : Simplex ι => p.1) := continuous_subtypeVal

theorem typeOf_surjective (G : Subgroup (Equiv.Perm ι)) : Function.Surjective (typeOf G) :=
  Quotient.mk_surjective

/-- A continuous function of vectors that is invariant under renaming, as a function of types. -/
def onTypes (G : Subgroup (Equiv.Perm ι)) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (inv : ∀ σ ∈ G, ∀ p, f (fun i => p (σ i)) = f p) : C(Types G, ℝ) where
  toFun := Quotient.lift (fun p : Simplex ι => f p.1) (by
    rintro p q ⟨σ, hσ, h⟩
    have : q.1 = fun i => p.1 (σ i) := funext fun i => (h i).symm
    simp only [this, inv σ hσ])
  continuous_toFun := (hf.comp coe_continuous).quotient_lift _

@[simp] theorem onTypes_apply (G : Subgroup (Equiv.Perm ι)) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (inv : ∀ σ ∈ G, ∀ p, f (fun i => p (σ i)) = f p) (p : Simplex ι) :
    onTypes G f hf inv (typeOf G p) = f p.1 := rfl

theorem eval_continuous (P : MvPolynomial ι ℝ) : Continuous fun p : ι → ℝ => MvPolynomial.eval p P := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

/-- An invariant polynomial as a function of types. -/
theorem poly_shown (G : Subgroup (Equiv.Perm ι)) (P : MvPolynomial ι ℝ)
    (inv : ∀ σ ∈ G, MvPolynomial.rename σ P = P) :
    ∃ f ∈ shown G P.totalDegree, ∀ p, f (typeOf G p) = MvPolynomial.eval p.1 P := by
  refine ⟨onTypes G (fun p => MvPolynomial.eval p P) (eval_continuous P) fun σ hσ p => ?_,
    ⟨P, le_rfl, inv, fun p => rfl⟩, fun p => rfl⟩
  conv_rhs => rw [← inv σ hσ, MvPolynomial.eval_rename]
  rfl

theorem shown_report (G : Subgroup (Equiv.Perm ι)) : LostPrinciple.Report (shown G) where
  finite n := by
    let L : C(Types G, ℝ) →ₗ[ℝ] (Simplex ι → ℝ) :=
      { toFun := fun f p => f (typeOf G p)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hL : Function.Injective L := fun f g h => by
      ext t
      obtain ⟨p, rfl⟩ := typeOf_surjective G t
      exact congrFun h p
    let E : MvPolynomial ι ℝ →ₗ[ℝ] (Simplex ι → ℝ) :=
      { toFun := fun P p => MvPolynomial.eval p.1 P
        map_add' := fun _ _ => by funext p; simp
        map_smul' := fun _ _ => by funext p; simp }
    have le : (shown G n).map L ≤ (MvPolynomial.restrictTotalDegree ι ℝ n).map E := by
      rintro _ ⟨f, ⟨P, dP, _, eP⟩, rfl⟩
      exact ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr dP, funext fun p => (eP p).symm⟩
    have : FiniteDimensional ℝ ((shown G n).map L) := Submodule.finiteDimensional_of_le le
    exact LinearEquiv.finiteDimensional ((shown G n).equivMapOfInjective L hL).symm
  mono := fun m n h f ⟨P, dP, r⟩ => ⟨P, dP.trans h, r⟩
  one := ⟨1, by simp, by simp, by simp⟩
  mul := by
    rintro i j f g ⟨P, dP, iP, eP⟩ ⟨Q, dQ, iQ, eQ⟩
    exact ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add dP dQ),
      fun σ hσ => by rw [map_mul, iP σ hσ, iQ σ hσ], fun p => by simp [eP, eQ]⟩

end LostTypes
