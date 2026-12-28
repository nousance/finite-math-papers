module

public import Review.SymmSharpProof.Level
public import Review.SymmNamingProof.Short

@[expose] public section

/-! # Projecting intrinsic spread

A coordinate projection can identify points. Its push-forward law
counts every original point and is spread in the intrinsic quotient
of the image. The growth bound needs only support inside the image.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Module FiniteMath.SymmCount FiniteMath.SymmNaming
open scoped Classical Pointwise

variable {s k d p : ℕ}

theorem lattice_image (X : Finset (Fin s → ℤ)) (f : (Fin s → ℤ) →ₗ[ℤ] (Fin k → ℤ)) :
    (diffLattice X).map f = diffLattice (X.image f) := by
  unfold diffLattice
  rw [Submodule.map_span, Set.image_sub, coe_image]

theorem lattice_surj (X : Finset (Fin s → ℤ)) (f : (Fin s → ℤ) →ₗ[ℤ] (Fin k → ℤ)) :
    ∃ g : diffLattice X →+ diffLattice (X.image f), Function.Surjective g ∧ ∀ x,
      (g x : Fin k → ℤ) = f x := by
  have h : ∀ x : diffLattice X, f x ∈ diffLattice (X.image f) := by
    intro x
    rw [← lattice_image]
    exact ⟨x,x.2,rfl⟩
  let g := LinearMap.codRestrict _ (f.comp (diffLattice X).subtype) h
  refine ⟨g.toAddMonoidHom, fun y => ?_, fun x => rfl⟩
  have hy : y.val ∈ (diffLattice X).map f := (lattice_image X f).ge y.property
  obtain ⟨x,hx,e⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

theorem projected_law [Fact p.Prime] {X : Finset (Fin s → ℤ)} {x₀ : Fin s → ℤ}
    (f : (Fin s → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice (X.image f))
    {z : (Fin k → ℤ) → (Fin d → ℤ)} (hz : Coords e (f x₀) z)
    {K : ℝ} (hx : x₀ ∈ X) (h : LatSpread p K X x₀) :
    FiniteMath.SymmCount.Spread p K (coordLaw p X (z ∘ f)) := by
  obtain ⟨g,gs,ge⟩ := lattice_surj X f
  let φ : diffLattice X →+ (Fin d → ZMod p) :=
    (red p d).comp (e.symm.toAddEquiv.toAddMonoidHom.comp g)
  have sur : Function.Surjective φ := (red_surjective p d).comp (e.symm.surjective.comp gs)
  intro H w
  obtain ⟨x',rfl⟩ := sur w
  have key := h (H.toAddSubgroup.comap φ) (fun v => by
    change φ (p • v) ∈ H
    rw [map_nsmul]
    have : p • φ v = 0 := by funext i; simp
    rw [this]; exact H.zero_mem) x'
  rw [AddSubgroup.index_comap_of_surjective _ sur] at key
  have hi : (H.toAddSubgroup.index : ℝ) = (p:ℝ) ^ finrank (ZMod p) ((Fin d → ZMod p) ⧸ H) := by
    have h₁ : H.toAddSubgroup.index = Nat.card ((Fin d → ZMod p) ⧸ H) := rfl
    rw [h₁, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; push_cast; rfl
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [hi, Real.logb_pow, Real.logb_self_eq_one hp1, mul_one] at key
  refine (le_of_eq ?_).trans key
  unfold coordLaw
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have E : (X.filter fun y => ∃ v ∈ H.toAddSubgroup.comap φ,
      (v : Fin s → ℤ) = y - x₀ - (x' : Fin s → ℤ)) =
      X.filter fun y => red p d ((z ∘ f) y) - φ x' ∈ H := by
    refine filter_congr fun y hy => ?_
    let v : diffLattice X := ⟨y-x₀, Submodule.subset_span ⟨y, hy, x₀, hx, rfl⟩⟩
    have eq : g v = e (z (f y)) := by
      apply Subtype.ext
      rw [ge, hz.eq _ (mem_image_of_mem _ hy), ← map_sub]
    have ev : φ v = red p d ((z ∘ f) y) := by
      change red p d (e.symm (g v)) = _
      rw [eq, LinearEquiv.symm_apply_apply]; rfl
    rw [← ev, ← map_sub]
    exact ⟨fun ⟨t,ht,te⟩ => by rwa [← show t = v - x' from Subtype.ext te],
      fun h' => ⟨v - x', h', rfl⟩⟩
  rw [E, card_eq_sum_card_fiberwise (f := fun y => red p d ((z ∘ f) y))
    (t := univ.filter fun a => a - φ x' ∈ H) (fun y hy => by
      have := (mem_filter.mp (mem_coe.mp hy)).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, this⟩))]
  refine sum_congr rfl fun w hw => ?_
  rw [filter_filter]
  congr 1
  refine filter_congr fun y _ => ?_
  constructor
  · rintro rfl; exact ⟨(mem_filter.mp hw).2, rfl⟩
  · exact fun h' => h'.2

def project (F : Fin k → Fin s) := LinearMap.funLeft ℚ ℚ F

theorem cast_project (F : Fin k → Fin s) (X : Finset (Fin s → ℤ)) :
    toRat (X.image (LinearMap.funLeft ℤ ℤ F)) = (toRat X).image (project F) := by
  unfold toRat
  rw [image_image, image_image]
  rfl

theorem project_diffs (F : Fin k → Fin s) (X : Finset (Cube s)) :
    (diffs X).map (project F) =
      diffSpan (toRat ((X.image intPt).image (LinearMap.funLeft ℤ ℤ F))) := by
  rw [diffs_eq, cast_project, diffSpan, diffSpan, Submodule.map_span, Set.image_sub, coe_image]

end FiniteMath.SymmWeight.Sharp
