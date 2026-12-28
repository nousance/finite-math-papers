module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Cramer's rule at a minor of minimal prime valuation

The determinant replacement hypothesis includes zero replacement minors.
It uses only divisibility of integers, so it is unaffected by the convention
that the natural-number-valued valuation of zero is zero.
-/

@[expose] public section

namespace FiniteMath.Review.ExpansionIndex.Cramer

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cancelling the full prime part of the determinant clears the extra column
with an integer denominator prime to the specified prime. -/
theorem exists_cleared_solution {p : ℕ} (hp : p.Prime)
    (M : Matrix ι ι ℤ) (b : ι → ℤ) (hne : M.det ≠ 0)
    (hmin : ∀ i, (p : ℤ) ^ padicValInt p M.det ∣ (M.updateCol i b).det) :
    ∃ d : ℤ, ¬(p : ℤ) ∣ d ∧ ∃ x : ι → ℤ, M *ᵥ x = d • b := by
  let a := (p : ℤ) ^ padicValInt p M.det
  have ha : a ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  obtain ⟨d, hd⟩ := padicValInt_dvd (p := p) M.det
  have hprime : ¬ (p : ℤ) ∣ d := by
    intro h
    have hmore : (p : ℤ) ^ (padicValInt p M.det + 1) ∣ M.det := by
      rw [pow_succ]
      calc
        _ ∣ a * d := mul_dvd_mul (dvd_refl a) h
        _ = M.det := hd.symm
    have hle := ((padicValInt_dvd_iff_of_ne_one hp.ne_one _ _).mp hmore).resolve_left hne
    exact (Nat.not_succ_le_self _) hle
  have parts : ∀ i, ∃ x : ℤ, M.cramer b i = a * x := by
    intro i
    rw [cramer_apply]
    exact hmin i
  let x := fun i => (parts i).choose
  have hvec : M.cramer b = a • x := funext fun i => (parts i).choose_spec
  have heq : a • (M *ᵥ x) = a • (d • b) := by
    rw [← mulVec_smul, ← hvec, mulVec_cramer, ← mul_smul]
    exact congrArg (fun z : ℤ => z • b) hd
  refine ⟨d, hprime, x, ?_⟩
  funext i
  exact mul_left_cancel₀ ha (congrFun heq i)

/-- Every extra column is in the column span of the selected square
modulo any power of the prime, even when the determinant is a nonunit. -/
theorem exists_solution_mod_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ)
    (M : Matrix ι ι ℤ) (b : ι → ℤ) (hne : M.det ≠ 0)
    (hmin : ∀ i, (p : ℤ) ^ padicValInt p M.det ∣ (M.updateCol i b).det) :
    ∃ x : ι → ZMod (p ^ e),
      M.map (Int.castRingHom (ZMod (p ^ e))) *ᵥ x = fun i => (b i : ZMod (p ^ e)) := by
  obtain ⟨d, hd, x, hx⟩ := exists_cleared_solution hp M b hne hmin
  let f := Int.castRingHom (ZMod (p ^ e))
  have hc : IsCoprime (p : ℤ) d := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hd
  have hu : IsUnit (d : ZMod (p ^ e)) := by
    apply (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
    rw [Int.natCast_pow]
    exact hc.pow_left
  have hcast : M.map f *ᵥ (f ∘ x) = (d : ZMod (p ^ e)) • (f ∘ b) := by
    funext i
    rw [← f.map_mulVec, hx]
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]
    rfl
  obtain ⟨u, hu⟩ := hu
  refine ⟨(↑u⁻¹ : ZMod (p ^ e)) • (f ∘ x), ?_⟩
  rw [mulVec_smul, hcast, ← hu, ← mul_smul, Units.inv_mul, one_smul]
  rfl

/-- The prime-power implication needed to test an arbitrary selected row. -/
theorem annihilates_extra_column {p : ℕ} (hp : p.Prime) (e : ℕ)
    (M : Matrix ι ι ℤ) (b : ι → ℤ) (hne : M.det ≠ 0)
    (hmin : ∀ i, (p : ℤ) ^ padicValInt p M.det ∣ (M.updateCol i b).det)
    (v : ι → ZMod (p ^ e))
    (hv : v ᵥ* M.map (Int.castRingHom (ZMod (p ^ e))) = 0) :
    v ⬝ᵥ (fun i => (b i : ZMod (p ^ e))) = 0 := by
  obtain ⟨x, hx⟩ := exists_solution_mod_prime_pow hp e M b hne hmin
  rw [← hx, dotProduct_mulVec, hv, zero_dotProduct]

/-- A primitive row generates the whole residue ring, even over a composite
modulus where it need not have an individual unit entry. -/
theorem modulus_dvd_det_of_primitive (q : ℕ)
    (M : Matrix ι ι ℤ) (v : ι → ZMod q)
    (hv : v ᵥ* M.map (Int.castRingHom (ZMod q)) = 0)
    (hprim : ∃ w : ι → ZMod q, v ⬝ᵥ w = 1) : (q : ℤ) ∣ M.det := by
  let f := Int.castRingHom (ZMod q)
  let N := M.map f
  obtain ⟨w, hw⟩ := hprim
  have hz : v ⬝ᵥ (N *ᵥ N.cramer w) = 0 := by
    rw [dotProduct_mulVec, show v ᵥ* N = 0 from hv, zero_dotProduct]
  rw [mulVec_cramer, dotProduct_smul, hw, smul_eq_mul, mul_one] at hz
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd M.det q).mp
  change f M.det = 0
  rw [f.map_det]
  exact hz

/-- Over a prime power a primitive row has a unit coordinate. The following
determinant divisibility needs just that coordinate, for any modulus. -/
theorem modulus_dvd_det_of_unit_coordinate (q : ℕ)
    (M : Matrix ι ι ℤ) (v : ι → ZMod q)
    (hv : v ᵥ* M.map (Int.castRingHom (ZMod q)) = 0)
    (hunit : ∃ i, IsUnit (v i)) : (q : ℤ) ∣ M.det := by
  obtain ⟨i, u, hu⟩ := hunit
  apply modulus_dvd_det_of_primitive q M v hv
  refine ⟨Pi.single i (↑u⁻¹ : ZMod q), ?_⟩
  rw [dotProduct_single, ← hu, Units.mul_inv]

/-- The two necessary tests on a fresh column suffice for every selected
extension of the complementary row that kills the exposed square. -/
theorem annihilates_extra_column_crt {p q : ℕ} (hp : p.Prime) (e : ℕ)
    (hcop : Nat.Coprime q (p ^ e))
    (M : Matrix ι ι ℤ) (b : ι → ℤ) (hne : M.det ≠ 0)
    (hmin : ∀ i, (p : ℤ) ^ padicValInt p M.det ∣ (M.updateCol i b).det)
    (v : ι → ZMod (q * p ^ e)) (w : ι → ZMod q)
    (hv : v ᵥ* M.map (Int.castRingHom (ZMod (q * p ^ e))) = 0)
    (hext : ∀ i, (ZMod.chineseRemainder hcop (v i)).1 = w i)
    (hw : w ⬝ᵥ (fun i => (b i : ZMod q)) = 0) :
    v ⬝ᵥ (fun i => (b i : ZMod (q * p ^ e))) = 0 := by
  let f := (RingHom.fst (ZMod q) (ZMod (p ^ e))).comp (ZMod.chineseRemainder hcop).toRingHom
  let g := (RingHom.snd (ZMod q) (ZMod (p ^ e))).comp (ZMod.chineseRemainder hcop).toRingHom
  have heq : f ∘ v = w := funext hext
  have hg : (g ∘ v) ᵥ* M.map (Int.castRingHom (ZMod (p ^ e))) = 0 := by
    funext i
    have h := congrArg g (congrFun hv i)
    simpa only [vecMul, dotProduct, Matrix.map_apply, map_sum, map_mul, Int.coe_castRingHom,
      map_intCast, Function.comp_apply, Pi.zero_apply, map_zero] using h
  have hb := annihilates_extra_column hp e M b hne hmin (g ∘ v) hg
  apply (ZMod.chineseRemainder hcop).injective
  rw [map_zero]
  apply Prod.ext
  · change f (v ⬝ᵥ _) = 0
    rw [f.map_dotProduct, heq]
    simpa only [Function.comp_def, map_intCast] using hw
  · change g (v ⬝ᵥ _) = 0
    rw [g.map_dotProduct]
    simpa only [Function.comp_def, map_intCast] using hb

/-- Among the nonzero maximal minors there is one whose full prime part
divides every determinant obtained by replacing a column. No ordering of
the columns, or finite index for the unselected columns, is required. -/
theorem exists_minimal_minor {κ : Type*} {p : ℕ} (hp : p.Prime)
    (C : Matrix ι κ ℤ) (hex : ∃ I : ι → κ, (C.submatrix id I).det ≠ 0) :
    ∃ I : ι ↪ κ, (C.submatrix id I).det ≠ 0 ∧
      ∀ j i, (p : ℤ) ^ padicValInt p (C.submatrix id I).det ∣
        ((C.submatrix id I).updateCol i (fun a => C a j)).det := by
  classical
  let attained := fun n : ℕ => ∃ I : ι → κ, (C.submatrix id I).det ≠ 0 ∧
    padicValInt p (C.submatrix id I).det = n
  have hexVal : ∃ n, attained n := by
    obtain ⟨I, hI⟩ := hex
    exact ⟨_, I, hI, rfl⟩
  obtain ⟨I, hI, heq⟩ := Nat.find_spec hexVal
  have hinj : Function.Injective I := by
    intro i j hij
    by_contra h
    apply hI
    exact det_zero_of_column_eq h (fun k => by simp [hij])
  refine ⟨⟨I, hinj⟩, hI, ?_⟩
  intro j i
  change (p : ℤ) ^ padicValInt p (C.submatrix id I).det ∣
    ((C.submatrix id I).updateCol i (fun a => C a j)).det
  have replace : (C.submatrix id I).updateCol i (fun a => C a j) =
      C.submatrix id (Function.update I i j) := by
    ext a k
    by_cases h : k = i
    · subst k
      simp
    · simp [updateCol_ne h, Function.update_of_ne h]
  rw [replace, padicValInt_dvd_iff_of_ne_one hp.ne_one, heq]
  by_cases h : (C.submatrix id (Function.update I i j)).det = 0
  · exact Or.inl h
  · exact Or.inr (Nat.find_min' hexVal ⟨Function.update I i j, h, rfl⟩)

/-- The same injective choice of columns works at every prime-power height.
Its modular left annihilator also annihilates the original rectangular matrix. -/
theorem exists_minor_transferring_annihilators {κ : Type*} {p : ℕ} (hp : p.Prime)
    (C : Matrix ι κ ℤ) (hex : ∃ I : ι → κ, (C.submatrix id I).det ≠ 0) :
    ∃ I : ι ↪ κ, (C.submatrix id I).det ≠ 0 ∧
      ∀ (e : ℕ) (v : ι → ZMod (p ^ e)),
        v ᵥ* (C.submatrix id I).map (Int.castRingHom (ZMod (p ^ e))) = 0 →
        v ᵥ* C.map (Int.castRingHom (ZMod (p ^ e))) = 0 := by
  obtain ⟨I, hI, hmin⟩ := exists_minimal_minor hp C hex
  refine ⟨I, hI, ?_⟩
  intro e v hv
  funext j
  exact annihilates_extra_column hp e (C.submatrix id I) (fun a => C a j) hI (hmin j) v hv

/-- The chosen minor can be used to test the full matrix for every extension
of a prescribed annihilator on the coprime component. -/
theorem exists_minor_for_crt_extensions {κ : Type*} {p : ℕ} (hp : p.Prime)
    (C : Matrix ι κ ℤ) (hex : ∃ I : ι → κ, (C.submatrix id I).det ≠ 0) :
    ∃ I : ι ↪ κ, (C.submatrix id I).det ≠ 0 ∧
      ∀ (q e : ℕ) (hcop : Nat.Coprime q (p ^ e))
        (v : ι → ZMod (q * p ^ e)) (w : ι → ZMod q),
        v ᵥ* (C.submatrix id I).map (Int.castRingHom (ZMod (q * p ^ e))) = 0 →
        (∀ i, (ZMod.chineseRemainder hcop (v i)).1 = w i) →
        w ᵥ* C.map (Int.castRingHom (ZMod q)) = 0 →
        v ᵥ* C.map (Int.castRingHom (ZMod (q * p ^ e))) = 0 := by
  obtain ⟨I, hI, hmin⟩ := exists_minimal_minor hp C hex
  refine ⟨I, hI, ?_⟩
  intro q e hcop v w hv hext hw
  funext j
  exact annihilates_extra_column_crt hp e hcop (C.submatrix id I) (fun a => C a j)
    hI (hmin j) v w hv hext (congrFun hw j)

#print axioms exists_cleared_solution
#print axioms exists_solution_mod_prime_pow
#print axioms annihilates_extra_column
#print axioms modulus_dvd_det_of_primitive
#print axioms modulus_dvd_det_of_unit_coordinate
#print axioms annihilates_extra_column_crt
#print axioms exists_minimal_minor
#print axioms exists_minor_transferring_annihilators
#print axioms exists_minor_for_crt_extensions

end FiniteMath.Review.ExpansionIndex.Cramer
