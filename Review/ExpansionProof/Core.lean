module
public import Review.ExpansionProof.Model
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Review.ExpansionGeometry.Solution

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

/-!
# Pivot coordinates and sign spans at the endpoint

The subspace here is the allowed column space (H-perp in the paper).
The coordinate chart is constructed for every real subspace, independently
of any assumption on the number or span of its sign vectors.
-/

variable {m k : ℕ}

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)
abbrev sign := FiniteMath.Review.ExpansionGeometry.sign

def signs (x : Fin m → Bool) : Fin m → ℝ := sign ∘ x

def accepted (V : Space m) : Finset (Fin m → Bool) :=
  univ.filter (fun x => signs x ∈ V)

def signSpan (V : Space m) : Space m :=
  Submodule.span ℝ (signs '' (accepted V : Set (Fin m → Bool)))

@[simp] theorem mem_accepted {V : Space m} {x : Fin m → Bool} :
    x ∈ accepted V ↔ signs x ∈ V := by simp [accepted]

theorem signSpan_le (V : Space m) : signSpan V ≤ V := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_accepted.mp hx

@[simp] theorem accepted_signSpan (V : Space m) : accepted (signSpan V) = accepted V := by
  ext x
  constructor
  · exact fun h => mem_accepted.mpr (signSpan_le V (mem_accepted.mp h))
  · exact fun h => mem_accepted.mpr (Submodule.subset_span ⟨x, h, rfl⟩)

theorem accepted_mono {U V : Space m} (h : U ≤ V) : accepted U ⊆ accepted V :=
  fun _ hx => mem_accepted.mpr (h (mem_accepted.mp hx))

theorem signSpan_mono {U V : Space m} (h : U ≤ V) : signSpan U ≤ signSpan V :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (accepted_mono h)))

/-- Selection of free coordinates which parametrizes every allowed real word. -/
structure Chart (V : Space m) (k : ℕ) where
  idx : Fin k ↪ Fin m
  read : V ≃ₗ[ℝ] (Fin k → ℝ)
  read_apply : ∀ (x : V) (j : Fin k), read x j = x.val (idx j)

theorem exists_chart (V : Space m) : Nonempty (Chart V (finrank ℝ V)) := by
  let φ : Fin m → Dual ℝ V := fun i => (LinearMap.proj i).domRestrict V
  have ht : Submodule.span ℝ (Set.range φ) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    exact hx (Subtype.ext (funext fun i => h (φ i) ⟨i, rfl⟩))
  obtain ⟨ι,g,hg,hs,hi⟩ := exists_linearIndependent' ℝ φ
  let : Fintype ι := Fintype.ofInjective g hg
  let b : Basis ι ℝ (Dual ℝ V) := Basis.mk hi (hs.trans ht).ge
  let e := (evalEquiv ℝ V).trans b.dualBasis.equivFun
  have he : finrank ℝ V = Fintype.card ι := e.finrank_eq.trans (finrank_pi ℝ)
  let p := (Fintype.equivFinOfCardEq he.symm).symm
  refine ⟨⟨⟨g ∘ p,hg.comp p.injective⟩, e.trans (LinearEquiv.funCongrLeft ℝ ℝ p), ?_⟩⟩
  intro x j
  change b.dualBasis.equivFun (evalEquiv ℝ V x) (p j) = x.val (g (p j))
  rw [Basis.equivFun_apply, Basis.dualBasis_repr]
  change (b (p j)) x = _
  rw [show b (p j) = φ (g (p j)) from Basis.mk_apply ..]
  rfl

namespace Chart

variable {V : Space m} (P : Chart V k)

include P in
theorem dim : finrank ℝ V = k := by
  rw [P.read.finrank_eq, finrank_pi, Fintype.card_fin]

def project (x : Fin m → Bool) : Fin k → Bool := x ∘ P.idx

theorem read_signs (x : Fin m → Bool) (h : signs x ∈ V) :
    P.read ⟨signs x,h⟩ = signs (P.project x) := by
  funext j
  exact P.read_apply _ j

theorem project_inj : Set.InjOn P.project (↑(accepted V)) := by
  intro x hx y hy h
  have he : (⟨signs x, mem_accepted.mp hx⟩ : V) = ⟨signs y, mem_accepted.mp hy⟩ := by
    apply P.read.injective
    rw [P.read_signs, P.read_signs,h]
  funext i
  exact FiniteMath.Review.ExpansionGeometry.sign_injective
    (congrArg (fun z : V => z.val i) he)

theorem card_project :
    ((accepted V).image P.project).card = (accepted V).card :=
  card_image_iff.mpr P.project_inj

end Chart

theorem card_le (V : Space m) : (accepted V).card ≤ 2 ^ finrank ℝ V := by
  obtain ⟨P⟩ := exists_chart V
  simpa only [P.card_project, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    (card_le_univ ((accepted V).image P.project))

theorem span_eq_of_strict {V : Space m}
    (h : 2 ^ finrank ℝ V < 2 * (accepted V).card) : signSpan V = V := by
  apply Submodule.eq_of_le_of_finrank_le (signSpan_le V)
  have hc := card_le (signSpan V)
  rw [accepted_signSpan] at hc
  have hd : 2 ^ finrank ℝ V < 2 ^ (finrank ℝ (signSpan V) + 1) := by
    rw [pow_succ]
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hd
  omega

theorem maximal_span_of_half {V : Space m}
    (h : 2 * (accepted V).card = 2 ^ finrank ℝ V) (hne : signSpan V ≠ V) :
    finrank ℝ (signSpan V) + 1 = finrank ℝ V ∧
      (accepted (signSpan V)).card = 2 ^ finrank ℝ (signSpan V) := by
  have hc := card_le (signSpan V)
  rw [accepted_signSpan] at hc
  have hd : 2 ^ finrank ℝ V ≤ 2 ^ (finrank ℝ (signSpan V) + 1) := by
    rw [pow_succ]
    omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  have hl : ¬ finrank ℝ V ≤ finrank ℝ (signSpan V) :=
    fun he => hne (Submodule.eq_of_le_of_finrank_le (signSpan_le V) he)
  have he : finrank ℝ (signSpan V) + 1 = finrank ℝ V := by omega
  refine ⟨he, ?_⟩
  rw [accepted_signSpan]
  rw [← he,pow_succ] at h
  omega

end FiniteMath.Boundary.Core
end
