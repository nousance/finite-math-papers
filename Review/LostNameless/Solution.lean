module

public import Review.LostTypesProof.Blocks
public import Review.LostTypesProof.Cycle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Blocks without names, and a cycle without starting point and direction

The slots are the elements of a finite type. Reports show the counts of the slots only up
to a group G of permutations of the slots. A type is a vector of slot probabilities up to
the renamings in G, and a mixture is a Borel probability law on the types.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.LostNameless

variable {ι : Type*} [Fintype ι]

/-- The vectors of slot probabilities. -/
def Simplex (ι : Type*) [Fintype ι] : Type _ :=
  {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

instance : TopologicalSpace (Simplex ι) :=
  inferInstanceAs (TopologicalSpace {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})

/-- Two vectors agree after a renaming of the slots in G. -/
def renamed (G : Subgroup (Equiv.Perm ι)) : Setoid (Simplex ι) where
  r p q := ∃ σ ∈ G, ∀ i, p.1 (σ i) = q.1 i
  iseqv :=
    { refl := fun _ => ⟨1, G.one_mem, fun _ => rfl⟩
      symm := fun ⟨σ, hσ, h⟩ => ⟨σ⁻¹, G.inv_mem hσ, fun i => by rw [← h]; simp⟩
      trans := fun ⟨σ, hσ, h⟩ ⟨τ, hτ, k⟩ =>
        ⟨σ * τ, G.mul_mem hσ hτ, fun i => by rw [Equiv.Perm.mul_apply, h, k]⟩ }

/-- The types: vectors of slot probabilities up to the renamings in G,
with the quotient topology and its Borel sets. -/
def Types (G : Subgroup (Equiv.Perm ι)) : Type _ := Quotient (renamed G)

instance (G : Subgroup (Equiv.Perm ι)) : TopologicalSpace (Types G) :=
  inferInstanceAs (TopologicalSpace (Quotient (renamed G)))
instance (G : Subgroup (Equiv.Perm ι)) : MeasurableSpace (Types G) := borel _

/-- The type of a vector. -/
def typeOf (G : Subgroup (Equiv.Perm ι)) (p : Simplex ι) : Types G := Quotient.mk (renamed G) p

/-- How many of the trials x landed in slot i. -/
def count {n : ℕ} (x : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

/-- Two results of the trials give the same report when their counts agree
after a renaming of the slots in G. -/
def alike (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x y : Fin n → ι) : Prop :=
  ∃ σ ∈ G, ∀ i, count x (σ i) = count y i

omit [Fintype ι] in
theorem count_rename {n : ℕ} (σ : Equiv.Perm ι) (x : Fin n → ι) (i : ι) :
    count (fun j => σ (x j)) (σ i) = count x i := by
  simp [count]

omit [Fintype ι] in
theorem alike_rename (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x y : Fin n → ι) {σ : Equiv.Perm ι}
    (hσ : σ ∈ G) : alike G x (fun j => σ (y j)) ↔ alike G x y := by
  constructor
  · rintro ⟨τ, hc, hn⟩
    exact ⟨τ * σ, G.mul_mem hc hσ, fun i => by rw [Equiv.Perm.mul_apply, hn, count_rename]⟩
  · rintro ⟨τ, hc, hn⟩
    refine ⟨τ * σ⁻¹, G.mul_mem hc (G.inv_mem hσ), fun i => ?_⟩
    rw [Equiv.Perm.mul_apply, hn, ← count_rename σ]
    simp

/-- Renaming the slots permutes the results with the report of x. -/
theorem sum_alike (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) {σ : Equiv.Perm ι}
    (hσ : σ ∈ G) (f : (Fin n → ι) → ℝ) :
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

/-- Probability of the report of x for a group with the type of the vector p: the total
probability of all results of the trials with that report. It is the same for all vectors
of the type. -/
def chance (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) : Types G → ℝ :=
  Quotient.lift (fun p : Simplex ι => ∑ y : Fin n → ι with alike G x y, ∏ j, p.1 (y j)) (by
    rintro p q ⟨σ, hσ, h⟩
    simp only [← h]
    exact (sum_alike G x hσ fun y => ∏ j, p.1 (y j)).symm)

/-- Probability of the report of x for a group from the mixture μ. -/
def report (G : Subgroup (Equiv.Perm ι)) (μ : Measure (Types G)) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∫ t, chance G x t ∂μ

/-- The mixture is carried by at most h types. -/
def atMost {G : Subgroup (Equiv.Perm ι)} (h : ℕ) (μ : Measure (Types G)) : Prop :=
  ∃ s : Finset (Types G), s.card ≤ h ∧ ∀ᵐ t ∂μ, t ∈ s

/-- Groups of size n tell any two mixtures with at most h types apart. -/
def tellsBounded (G : Subgroup (Equiv.Perm ι)) (h n : ℕ) : Prop :=
  ∀ μ ν : Measure (Types G), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    atMost h μ → atMost h ν → (∀ x : Fin n → ι, report G μ x = report G ν x) → μ = ν

/-- Groups of size n tell every mixture with at most h types apart from every other mixture. -/
def tellsAny (G : Subgroup (Equiv.Perm ι)) (h n : ℕ) : Prop :=
  ∀ μ ν : Measure (Types G), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    atMost h μ → (∀ x : Fin n → ι, report G μ x = report G ν x) → μ = ν

/-- The slot `(j, i)` is slot i of block j. The labels inside the blocks and the names of
the blocks are lost: G consists of all permutations that map blocks to blocks. -/
def blockRenamings (k b : ℕ) : Subgroup (Equiv.Perm (Fin k × Fin b)) where
  carrier := {σ | ∃ τ : Equiv.Perm (Fin k), ∀ i, (σ i).1 = τ i.1}
  mul_mem' := by
    rintro σ σ' ⟨τ, h⟩ ⟨τ', h'⟩
    exact ⟨τ * τ', fun i => by rw [Equiv.Perm.mul_apply, h, h', Equiv.Perm.mul_apply]⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨τ, h⟩
    refine ⟨τ⁻¹, fun i => ?_⟩
    have := h (σ⁻¹ i)
    have e : σ (σ⁻¹ i) = i := by simp
    rw [e] at this
    rw [this]
    simp

/-- The slots form a cycle, the integers modulo m, whose starting point and direction are
lost: G consists of the rotations i ↦ a+i and the reflections i ↦ a−i. -/
def cycleRenamings (m : ℕ) : Subgroup (Equiv.Perm (ZMod m)) where
  carrier := {σ | ∃ a, (∀ i, σ i = a + i) ∨ ∀ i, σ i = a - i}
  mul_mem' := by
    rintro σ σ' ⟨a, h | h⟩ ⟨a', h' | h'⟩
    · exact ⟨a + a', .inl fun i => by rw [Equiv.Perm.mul_apply, h, h']; ring⟩
    · exact ⟨a + a', .inr fun i => by rw [Equiv.Perm.mul_apply, h, h']; ring⟩
    · exact ⟨a - a', .inr fun i => by rw [Equiv.Perm.mul_apply, h, h']; ring⟩
    · exact ⟨a - a', .inl fun i => by rw [Equiv.Perm.mul_apply, h, h']; ring⟩
  one_mem' := ⟨0, .inl fun i => by simp⟩
  inv_mem' := by
    rintro σ ⟨a, h | h⟩
    · refine ⟨-a, .inl fun i => σ.injective ?_⟩
      rw [h (-a + i)]
      simp
    · refine ⟨a, .inr fun i => σ.injective ?_⟩
      rw [h (a - i)]
      simp

/-- For k blocks of b slots without labels and names the sizes are bk(2h−1) and 2bkh. -/
theorem nameless_blocks (k b : ℕ) (hbk : 2 ≤ b*k) (h : ℕ) (hh : 1 ≤ h)
    (n : ℕ) :
    (tellsBounded (blockRenamings k b) h n ↔ b*k*(2*h-1) ≤ n) ∧
    (tellsAny (blockRenamings k b) h n ↔ 2*(b*k)*h ≤ n) :=
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; omega)
  have s := (LostTypes.nameless_sizes hk hbk h hh n).2
  ⟨(LostTypes.tells_bounded_iff _ h n).trans s.1, (LostTypes.tells_any_iff _ h n).trans s.2⟩

/-- For a cycle of m ≥ 3 slots without starting point and direction the sizes are
m(2h−1) and 2mh. -/
theorem undirected_cycle (m : ℕ) [NeZero m] (hm : 3 ≤ m) (h : ℕ) (hh : 1 ≤ h) (n : ℕ) :
    (tellsBounded (cycleRenamings m) h n ↔ m*(2*h-1) ≤ n) ∧
    (tellsAny (cycleRenamings m) h n ↔ 2*m*h ≤ n) :=
  have s := (LostTypes.cycle_sizes (by omega) h hh n).2
  ⟨(LostTypes.tells_bounded_iff _ h n).trans s.1, (LostTypes.tells_any_iff _ h n).trans s.2⟩

end FiniteMath.Verification.LostNameless
