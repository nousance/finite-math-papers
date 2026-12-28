module

public import Review.BinaryProductProof.FrontParityFrame

@[expose] public section

/-! # A universal coordinate splits the rows into two bases -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {M : Matrix X Y ℝ}

namespace Frame

variable (f : Frame M m) (i : Fin m)

abbrev rest := Finset.univ.erase i
abbrev Half := {x : X // f.p i x = 0}

def slice (A : X → Prop) (t : cliqueSets f.G (rest i)) (x : Subtype A) :=
  monomial f.p t.val x.val

theorem slice_top (A : X → Prop) {b : K} (h : ∀ x, A x → f.p i x = b) :
    ⊤ ≤ Submodule.span K (range (f.slice i A)) := by
  let B := Submodule.span K (range (f.slice i A))
  have restrict (g : X → K) : (fun x : Subtype A => g x.val) ∈ B := by
    have mem := clique_top f.sep_p (colex m) (show g ∈ ⊤ from trivial)
    induction mem using Submodule.span_induction with
    | zero => exact B.zero_mem
    | add _ _ _ _ a c => exact B.add_mem a c
    | smul a _ _ c => exact B.smul_mem a c
    | mem g hg =>
      obtain ⟨t,rfl⟩ := hg
      have hold (s : Finset (Fin m)) (sub : s ⊆ t.val) (no : i ∉ s) :
          (fun x : Subtype A => monomial f.p s x.val) ∈ B := by
        refine Submodule.subset_span ⟨⟨s,mem_cliqueSets.2 ⟨?_,?_⟩⟩,rfl⟩
        · intro j hj
          exact Finset.mem_erase.2 ⟨by rintro rfl; exact no hj, Finset.mem_univ _⟩
        · exact fun _ hj _ hk => t.property (sub hj) (sub hk)
      by_cases hi : i ∈ t.val
      · have small := hold _ (Finset.erase_subset i t.val) (Finset.notMem_erase _ _)
        have eq : (fun x : Subtype A => monomial f.p t.val x.val) =
            b • (fun x : Subtype A => monomial f.p (t.val.erase i) x.val) := by
          funext x
          have e := monomial_insert (z := f.p) (fun j => idem _) i (t.val.erase i)
          have dec := Subsingleton.elim (show DecidableEq (Fin m) from
            fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Fin m))
          rw [dec, Finset.insert_erase hi] at e
          rw [← e]
          simp only [Pi.mul_apply, h _ x.property, Pi.smul_apply, smul_eq_mul]
        exact eq.symm ▸ B.smul_mem b small
      · exact hold t.val (Finset.Subset.refl _) hi
  intro g _
  have hg := restrict (fun x => if hx : A x then g ⟨x,hx⟩ else 0)
  simpa only [dite_eq_left (Subtype.property _)] using hg

theorem slice_card (A : X → Prop) [Fintype (Subtype A)] {b : K}
    (h : ∀ x, A x → f.p i x = b) : Fintype.card (Subtype A) ≤ cl f.G (rest i) := by
  have le := Submodule.finrank_mono (f.slice_top i A h)
  rw [finrank_top, finrank_fintype_fun_eq_card] at le
  have bound := finrank_range_le_card (R := K) (f.slice i A)
  rw [Fintype.card_coe] at bound
  exact le.trans bound

theorem half_card (iso : ∀ j, ¬ f.H.Adj i j) :
    Fintype.card (f.Half i) = cl f.G (rest i) ∧ Fintype.card X = 2 * cl f.G (rest i) := by
  obtain ⟨a, -, e, -⟩ := f.tight
  rw [e] at iso
  have adj (j) (hj : j ∈ rest i) : f.G.Adj i j := by
    by_contra c
    exact iso j ⟨(Finset.mem_erase.1 hj).1.symm,c⟩
  have card := cl_join f.G (Finset.notMem_erase i Finset.univ) adj
  have dec := Subsingleton.elim (show DecidableEq (Fin m) from
    fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Fin m))
  rw [dec, Finset.insert_erase (Finset.mem_univ i), ← a] at card
  refine ⟨?_, card⟩
  have le := f.slice_card i (fun x => f.p i x = 0) (b := 0) fun _ h => h
  have le' := f.slice_card i (fun x => ¬ f.p i x = 0) (b := 1)
    fun x h => (bit _).resolve_left h
  rw [Fintype.card_subtype_compl (fun x => f.p i x = 0)] at le'
  change Fintype.card X = 2 * cl f.G (rest i) at card
  unfold Half
  omega

theorem half_indep (iso : ∀ j, ¬ f.H.Adj i j) :
    LinearIndependent K (fun j : {j // j ≠ i} => fun x : f.Half i => f.p j.val x.val) := by
  have all := linearIndependent_of_top_le_span_of_card_eq_finrank
    (f.slice_top i (fun x => f.p i x = 0) (b := 0) fun x h => h) (by
      rw [finrank_fintype_fun_eq_card, Fintype.card_coe]
      exact (f.half_card i iso).1.symm)
  let u : {j // j ≠ i} → cliqueSets f.G (rest i) := fun j =>
    ⟨{j.val},mem_cliqueSets.2 ⟨Finset.singleton_subset_iff.2
      (Finset.mem_erase.2 ⟨j.property, Finset.mem_univ _⟩),by simp⟩⟩
  have inj : Function.Injective u := by
    intro j k h
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  convert all.comp u inj using 1
  funext j x
  change _ = monomial f.p {j.val} x.val
  rw [monomial_single]

end Frame

end SignProjection.Front.Parity
