module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Review.ExpansionCramer.Solution

@[expose] public section

/-!
# A set of exposed columns for all extensions of a fixed complementary row

Cramer's rule chooses a minor for the prime dividing t. Its absolute
determinant and the annihilation constraints depend only on the set of
columns. This allows a fixed ordering of each possible trial set.
-/

namespace FiniteMath.Review.ExpansionIndex.Pivot

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma projection_kills {q d : ℕ} (φ : ZMod q →+* ZMod d)
    (C : Matrix ι κ ℤ) (g : ι → ZMod q)
    (hg : g ᵥ* C.map (Int.castRingHom (ZMod q)) = 0) :
    (φ ∘ g) ᵥ* C.map (Int.castRingHom (ZMod d)) = 0 := by
  funext j
  have h := congrArg φ (congrFun hg j)
  simpa only [vecMul, dotProduct, Matrix.map_apply, map_sum, map_mul, Int.coe_castRingHom,
    map_intCast, Function.comp_apply, Pi.zero_apply, map_zero] using h

private lemma det_ne_zero_of_range (C : Matrix ι κ ℤ) (I : ι ↪ κ) (J : ι → κ)
    (hI : (C.submatrix id I).det ≠ 0) (hinj : Function.Injective J)
    (hrange : Set.range J = Set.range I) : (C.submatrix id J).det ≠ 0 := by
  have hpre (i : ι) : ∃ j, I j = J i := by
    change J i ∈ Set.range I
    rw [← hrange]
    exact ⟨i, rfl⟩
  choose f hf using hpre
  have hf' : Function.Injective f := by
    intro i j h
    exact hinj ((hf i).symm.trans ((congrArg I h).trans (hf j)))
  let σ : Equiv.Perm ι := Equiv.ofBijective f hf'.bijective_of_finite
  have hmat : C.submatrix id J = (C.submatrix id I).submatrix (Equiv.refl ι) σ := by
    ext i j
    change C i (J j) = C i (I (f j))
    rw [hf]
  have hab : |(C.submatrix id J).det| = |(C.submatrix id I).det| := by
    rw [hmat, Matrix.abs_det_submatrix_equiv_equiv]
  intro hzero
  rw [hzero, abs_zero] at hab
  exact hI (abs_eq_zero.mp hab.symm)

/-- There is an injective choice of columns whose every reordering is a
valid trial. The original row kills the chosen minor, its reduction kills
the whole matrix, and every extension killing that minor kills the whole
matrix as well. The extension need not be primitive. -/
theorem exists_trial_cover (C : Matrix ι κ ℤ)
    (hex : ∃ I : ι → κ, (C.submatrix id I).det ≠ 0)
    {d t : ℕ} (hcop : d.Coprime t) (ht : IsPrimePow t)
    (g : ι → ZMod (d * t)) (hprim : ∃ x, g ⬝ᵥ x = 1)
    (hg : g ᵥ* C.map (Int.castRingHom (ZMod (d * t))) = 0) :
    let g₀ : ι → ZMod d := fun i => (ZMod.chineseRemainder hcop (g i)).1
    ∃ I : ι ↪ κ, ∀ J : ι → κ, Function.Injective J → Set.range J = Set.range I →
      (C.submatrix id J).det ≠ 0 ∧
      t ∣ (C.submatrix id J).det.natAbs ∧
      g₀ ᵥ* C.map (Int.castRingHom (ZMod d)) = 0 ∧
      g ᵥ* (C.submatrix id J).map (Int.castRingHom (ZMod (d * t))) = 0 ∧
      ∀ g' : ι → ZMod (d * t), (∀ i, (ZMod.chineseRemainder hcop (g' i)).1 = g₀ i) →
        g' ᵥ* (C.submatrix id J).map (Int.castRingHom (ZMod (d * t))) = 0 →
        g' ᵥ* C.map (Int.castRingHom (ZMod (d * t))) = 0 := by
  obtain ⟨p, e, hp, _, rfl⟩ := (isPrimePow_nat_iff t).mp ht
  intro g₀
  obtain ⟨I, hI, htransfer⟩ := Cramer.exists_minor_for_crt_extensions hp C hex
  let φ := (RingHom.fst (ZMod d) (ZMod (p ^ e))).comp (ZMod.chineseRemainder hcop).toRingHom
  have h₀ : g₀ ᵥ* C.map (Int.castRingHom (ZMod d)) = 0 := projection_kills φ C g hg
  refine ⟨I, ?_⟩
  intro J hinj hrange
  have hJ : g ᵥ* (C.submatrix id J).map (Int.castRingHom (ZMod (d * p ^ e))) = 0 := by
    funext i
    exact congrFun hg (J i)
  have hdiv := Cramer.modulus_dvd_det_of_primitive _ _ _ hJ hprim
  refine ⟨det_ne_zero_of_range C I J hI hinj hrange,
    (dvd_mul_left (p ^ e) d).trans (Int.natCast_dvd.mp hdiv), h₀, hJ, ?_⟩
  intro g' hext hkill
  refine htransfer d e hcop g' g₀ ?_ hext h₀
  funext i
  have hmem : I i ∈ Set.range J := by rw [hrange]; exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  change (g' ᵥ* C.map (Int.castRingHom (ZMod (d * p ^ e)))) (I i) = 0
  rw [← hj]
  exact congrFun hkill j

#print axioms exists_trial_cover

end FiniteMath.Review.ExpansionIndex.Pivot
