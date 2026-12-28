module

public import Review.SymmNameHostsProof.Rows
public import Review.SymmBlockProof.Signed
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-! # An affine host for a cube set of small deficiency, from few bits -/

noncomputable section
namespace FiniteMath.SymmName
open Finset Module FiniteMath.SymmBlock

variable {t : ℕ}

/-- A word of bits as a rational vector. -/
def bit (x : Fin t → Bool) : Fin t → ℚ := fun i => if x i then 1 else 0

theorem exists_bit {z : Fin t → ℚ} (h : ∀ i, z i = 0 ∨ z i = 1) : ∃ x, bit x = z :=
  ⟨fun i => decide (z i = 1), by funext i; rcases h i with h | h <;> simp [bit, h]⟩

theorem span_points {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : (Fin t → ℚ) → V) (P : Set (Fin t → ℚ)) (hne : P.Nonempty)
    (hP : ∀ x ∈ P, ∀ i, x i = 0 ∨ x i = 1) (N : ℕ)
    (hN : finrank ℚ (vectorSpan ℚ (f '' P)) + 1 ≤ N) :
    ∃ pts : Fin N → Fin t → Bool, affineSpan ℚ (Set.range fun k => f (bit (pts k))) = affineSpan ℚ (f '' P) := by
  classical
  have hfin : P.Finite := isCube_finite.subset hP
  obtain ⟨s, hs, hspan, hind⟩ := exists_affineIndependent ℚ V (f '' P)
  have hsf : s.Finite := (hfin.image f).subset hs
  have := hsf.fintype
  have hsn : s.Nonempty := by
    rw [← affineSpan_nonempty ℚ, hspan, affineSpan_nonempty]; exact hne.image f
  have := hsn.to_subtype
  have hc : Fintype.card s ≤ N := by
    have h1 := hind.finrank_vectorSpan_add_one
    rw [Subtype.range_coe, ← direction_affineSpan, hspan, direction_affineSpan] at h1
    have e : Fintype.card s = _ := (Fintype.card_congr (Equiv.refl _)).trans h1.symm
    omega
  obtain ⟨e⟩ : Nonempty (s ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have hsur := Function.invFun_surjective e.injective
  have hch : ∀ u : s, ∃ x : Fin t → Bool, f (bit x) = u := by
    intro u
    obtain ⟨z, hz, hu⟩ := hs u.2
    obtain ⟨x, hx⟩ := exists_bit (hP z hz)
    exact ⟨x, by rw [hx, hu]⟩
  choose x hx using hch
  refine ⟨fun k => x (Function.invFun e k), ?_⟩
  rw [← hspan]
  congr 1
  ext u
  constructor
  · rintro ⟨k, rfl⟩; simp only [hx]; exact Subtype.prop _
  · intro hu
    obtain ⟨k, hk⟩ := hsur ⟨u, hu⟩
    exact ⟨k, by simp only [hx, hk]⟩

theorem finrank_comap {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] (f : V →ₗ[ℚ] W) (A : AffineSubspace ℚ W) :
    finrank ℚ (A.comap f.toAffineMap).direction ≤ finrank ℚ A.direction + finrank ℚ (LinearMap.ker f) := by
  have h1 : (A.comap f.toAffineMap).direction ≤ A.direction.comap f := by
    rw [AffineSubspace.direction_eq_vectorSpan, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have := A.vsub_mem_direction hx hy
    simpa using this
  have h2 := map_ker f (A.comap f.toAffineMap).direction
  have h3 : finrank ℚ ((A.comap f.toAffineMap).direction.map f) ≤ finrank ℚ A.direction :=
    Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 h1)
  have h4 : finrank ℚ ((A.comap f.toAffineMap).direction ⊓ LinearMap.ker f : Submodule ℚ V) ≤
      finrank ℚ (LinearMap.ker f) := Submodule.finrank_mono inf_le_right
  omega

/-- The signed coordinate that a column names. -/
def jt : Option (Fin t × Bool) → (Fin t → ℚ) →ₗ[ℚ] ℚ
  | none => 0
  | some (i, b) => (if b then (1:ℚ) else -1) • LinearMap.proj i

/-- The map `z ↦ (z on D, z - x J)`. -/
def psi (D : Finset (Fin t)) (J : Fin t → Option (Fin t × Bool)) :
    (Fin t → ℚ) →ₗ[ℚ] (Fin t → ℚ) × (Fin t → ℚ) :=
  LinearMap.prod (LinearMap.pi fun i => if i ∈ D then LinearMap.proj i else 0)
    (LinearMap.pi fun j => LinearMap.proj j - jt (J j))

theorem psi_fst (D : Finset (Fin t)) (J : Fin t → Option (Fin t × Bool)) (z : Fin t → ℚ) (i : Fin t) :
    (psi D J z).1 i = if i ∈ D then z i else 0 := by
  change (if i ∈ D then (LinearMap.proj i : (Fin t → ℚ) →ₗ[ℚ] ℚ) else 0) z = _
  split_ifs <;> rfl

theorem psi_snd (D : Finset (Fin t)) (J : Fin t → Option (Fin t × Bool)) (z : Fin t → ℚ) (j : Fin t) :
    (psi D J z).2 j = z j - jt (J j) z := rfl

/-- The decoded host. -/
def hostSpace {N : ℕ} (D : Finset (Fin t)) (J : Fin t → Option (Fin t × Bool)) (pts : Fin N → Fin t → Bool) :
    AffineSubspace ℚ (Fin t → ℚ) :=
  (affineSpan ℚ (Set.range fun k => psi D J (bit (pts k)))).comap (psi D J).toAffineMap

/-- Independent coordinates on the affine span of `P`, and the coefficients of the others. -/
theorem parametrize (E : Submodule ℚ (Fin t → ℚ)) :
    ∃ (a : Fin (finrank ℚ E) → Fin t) (B : Fin (finrank ℚ E) → Fin t → ℚ), Function.Injective a ∧
      (∀ i, B i ∈ E) ∧ (∀ i, pick a (B i) = Pi.single i 1) ∧
      ∀ z ∈ E, z = ∑ i, z (a i) • B i := by
  classical
  obtain ⟨J, hJ, hinj⟩ := coord_select E
  let f : E →ₗ[ℚ] ({i // i ∈ J} → ℚ) := (res J).domRestrict E
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (hinj z z.2 fun i hi => congrFun hz ⟨i, hi⟩)
  have hc : J.card = finrank ℚ E := by
    refine le_antisymm hJ ?_
    have := LinearMap.finrank_le_finrank_of_injective hf
    simpa using this
  let a : Fin (finrank ℚ E) → Fin t := J.orderEmbOfFin hc
  let L : E →ₗ[ℚ] (Fin (finrank ℚ E) → ℚ) := (pick a).domRestrict E
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    refine Subtype.ext (hinj z z.2 fun i hi => ?_)
    have : i ∈ Set.range (J.orderEmbOfFin hc) := by rw [range_orderEmbOfFin]; exact hi
    obtain ⟨k, rfl⟩ := this
    exact congrFun hz k
  let e := LinearEquiv.ofInjectiveOfFinrankEq L hL (by simp)
  have he : ∀ z : E, e z = L z := fun z => rfl
  refine ⟨a, fun i => e.symm (Pi.single i 1), (J.orderEmbOfFin hc).injective, fun i => Subtype.prop _,
    fun i => ?_, fun z hz => ?_⟩
  · have := e.apply_symm_apply (Pi.single i 1)
    rw [he] at this; exact this
  · have h1 : (⟨z, hz⟩ : E) = ∑ i, z (a i) • e.symm (Pi.single i 1) := by
      apply e.injective
      rw [map_sum, he]
      funext j
      simp only [map_smul, e.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      simp [L, LinearMap.funLeft_apply]
    have h2 := congrArg (E.subtype) h1
    rw [map_sum] at h2
    exact h2

end FiniteMath.SymmName
