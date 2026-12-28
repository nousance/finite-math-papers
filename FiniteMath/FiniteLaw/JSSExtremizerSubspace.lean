module

public import FiniteMath.FiniteLaw.JSSExtremizerGraph
public import FiniteMath.FiniteLaw.JSSExtremizerPivot

@[expose] public section

/-!
# A dimension-independent gap for every nonexceptional subspace

The exceptional predicates assert coordinate implications. For codimension
exactly d they describe precisely the two exceptional subspaces; for larger
codimension the implications are the form needed to exclude the associated
full-matrix dominant events.
-/

noncomputable section
namespace JSS.Extremizer
open Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime]
variable {J : Type} [Fintype J] [DecidableEq J]

def HasZeroBlock (S : Submodule (ZMod q) (J → ZMod q)) (d : ℕ) : Prop :=
  ∃ p : J → Prop, Fintype.card {j // p j} = d ∧
    ∀ x ∈ S, ∀ i : {j // p j}, x i = 0

def HasCopyBlock (μ : ZMod q → ℝ) (S : Submodule (ZMod q) (J → ZMod q)) (d : ℕ) : Prop :=
  ∃ p : J → Prop, Fintype.card {j // p j} = d ∧
    ∃ s : {j // ¬p j}, ∀ i : {j // p j}, ∃ a : (ZMod q)ˣ,
      Preserves μ (affine a 0) ∧ ∀ x ∈ S, x i = (a : ZMod q) * x s

/-- The same positive margin applies to every ambient dimension. Only
the fixed law, prime and requested codimension are chosen before it. -/
theorem subspace_uniform_gap (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hnu : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    (d : ℕ) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ (J : Type) [Fintype J] [DecidableEq J]
      (S : Submodule (ZMod q) (J → ZMod q)),
      d ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) →
      ¬ HasZeroBlock S d → ¬ HasCopyBlock μ S d →
      (∑ x : J → ZMod q, if x ∈ S then JSS.maskMass μ x else 0) ≤
        max (μ 0 ^ d) (collision μ d) - η := by
  obtain ⟨η, hη, hgraph⟩ := graph_uniform_gap μ hμ hs hnu d hd
  refine ⟨η, hη, ?_⟩
  intro J _ _ S hcod hzS hbS
  obtain ⟨p, hc, V, hV⟩ := JSS.sparse_pivots S hcod
  let L : {j // p j} → ({j // ¬p j} → ZMod q) →ₗ[ZMod q] ZMod q :=
    fun i => (LinearMap.proj i).comp V
  have hzero : ¬ IsZeroGraph L := by
    intro hz
    apply hzS
    refine ⟨p, hc, ?_⟩
    intro x hx i
    calc
      x i = L i (fun j => x j) := hV x hx i
      _ = 0 := by rw [hz i]; rfl
  have hblock : ¬ IsBlockGraph μ L := by
    rintro ⟨s, hs⟩
    apply hbS
    refine ⟨p, hc, s, ?_⟩
    intro i
    obtain ⟨a, ha, he⟩ := hs i
    refine ⟨a, ha, ?_⟩
    intro x hx
    exact (hV x hx i).trans (he _)
  have hm := pivot_mass_le_graph μ hμ p V (fun x => x ∈ S) hV
  exact hm.trans (hgraph {j // ¬p j} {j // p j} hc L hzero hblock)

end JSS.Extremizer
