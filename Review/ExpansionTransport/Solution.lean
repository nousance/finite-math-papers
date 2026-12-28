module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace FiniteMath.Review.ExpansionIndex.Transport

open Matrix

variable {m q r d t : ℕ} {ι κ : Type*} [Fintype ι]
  {v : Fin m → ℤ} {Z : Matrix (Fin m) ι ℤ}

/-- Integer pairing with a column, after compression of both the row and the column. -/
theorem intCast_pairing {g : ι → ZMod q}
    (hrep : (fun i => (v i : ZMod q)) = g ᵥ* (Z.map (Int.castRingHom (ZMod q)))ᵀ)
    (y : Fin m → ℤ) :
    ((∑ i, v i * y i : ℤ) : ZMod q) = g ⬝ᵥ (fun i => ((Zᵀ *ᵥ y) i : ZMod q)) := by
  have hv : ((∑ i, v i * y i : ℤ) : ZMod q) =
      (fun i => (v i : ZMod q)) ⬝ᵥ (fun i => (y i : ZMod q)) :=
    (Int.castRingHom (ZMod q)).map_dotProduct v y
  have hy : (fun i => ((Zᵀ *ᵥ y) i : ZMod q)) =
      (Z.map (Int.castRingHom (ZMod q)))ᵀ *ᵥ (fun i => (y i : ZMod q)) :=
    funext fun i => (Int.castRingHom (ZMod q)).map_mulVec Zᵀ y i
  rw [hv, hrep, hy, Matrix.dotProduct_mulVec]

/-- Divisibility of the original integer pairing is exactly the projected column test. -/
theorem dvd_pairing_iff {g : ι → ZMod q}
    (hrep : (fun i => (v i : ZMod q)) = g ᵥ* (Z.map (Int.castRingHom (ZMod q)))ᵀ)
    (y : Fin m → ℤ) :
    (q : ℤ) ∣ (∑ i, v i * y i) ↔ g ⬝ᵥ (fun i => ((Zᵀ *ᵥ y) i : ZMod q)) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_pairing hrep]

/-- Transport the row representation through any residue ring homomorphism. -/
theorem map_representation {g : ι → ZMod q}
    (hrep : (fun i => (v i : ZMod q)) = g ᵥ* (Z.map (Int.castRingHom (ZMod q)))ᵀ)
    (f : ZMod q →+* ZMod r) :
    (fun i => (v i : ZMod r)) = (f ∘ g) ᵥ* (Z.map (Int.castRingHom (ZMod r)))ᵀ := by
  have hZ : (Z.map (Int.castRingHom (ZMod q)))ᵀ.map f = (Z.map (Int.castRingHom (ZMod r)))ᵀ := by
    ext i j
    exact map_intCast f (Z j i)
  funext i
  have hi := congrArg f (congrFun hrep i)
  rw [map_intCast, RingHom.map_vecMul, hZ] at hi
  exact hi

/-- The first CRT coordinate tests divisibility by the complementary modulus. -/
theorem dvd_pairing_iff_fst (hd : d.Coprime t) {g : ι → ZMod (d * t)}
    (hrep : (fun i => (v i : ZMod (d * t))) =
      g ᵥ* (Z.map (Int.castRingHom (ZMod (d * t))))ᵀ)
    (y : Fin m → ℤ) :
    (d : ℤ) ∣ (∑ i, v i * y i) ↔
      (fun i => (ZMod.chineseRemainder hd (g i)).1) ⬝ᵥ
        (fun i => ((Zᵀ *ᵥ y) i : ZMod d)) = 0 := by
  let f := (RingHom.fst (ZMod d) (ZMod t)).comp (ZMod.chineseRemainder hd).toRingHom
  exact dvd_pairing_iff (map_representation hrep f) y

/-- The second CRT coordinate tests divisibility by the selected prime power
or any other coprime second factor. -/
theorem dvd_pairing_iff_snd (hd : d.Coprime t) {g : ι → ZMod (d * t)}
    (hrep : (fun i => (v i : ZMod (d * t))) =
      g ᵥ* (Z.map (Int.castRingHom (ZMod (d * t))))ᵀ)
    (y : Fin m → ℤ) :
    (t : ℤ) ∣ (∑ i, v i * y i) ↔
      (fun i => (ZMod.chineseRemainder hd (g i)).2) ⬝ᵥ
        (fun i => ((Zᵀ *ᵥ y) i : ZMod t)) = 0 := by
  let f := (RingHom.snd (ZMod d) (ZMod t)).comp (ZMod.chineseRemainder hd).toRingHom
  exact dvd_pairing_iff (map_representation hrep f) y

/-- All column tests together amount to one row-matrix equation. -/
theorem annihilates_iff {g : ι → ZMod q}
    (hrep : (fun i => (v i : ZMod q)) = g ᵥ* (Z.map (Int.castRingHom (ZMod q)))ᵀ)
    (A : Matrix (Fin m) κ ℤ) :
    (∀ j, (q : ℤ) ∣ (∑ i, v i * A i j)) ↔
      g ᵥ* (Zᵀ * A).map (Int.castRingHom (ZMod q)) = 0 := by
  constructor
  · intro hA
    funext j
    exact (dvd_pairing_iff hrep (fun i => A i j)).mp (hA j)
  · intro hA j
    exact (dvd_pairing_iff hrep (fun i => A i j)).mpr (congrFun hA j)

/-- Integer coefficients generating one modulo q and a residue-vector witness
for the same identity are equivalent, for any modulus. -/
theorem primitive_iff (q : ℕ) (v : ι → ℤ) :
    (∃ c : ι → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) ↔
    (∃ c : ι → ZMod q, (fun i => (v i : ZMod q)) ⬝ᵥ c = 1) := by
  have htest (c : ι → ℤ) :
      (q : ℤ) ∣ (∑ i, v i * c i) - 1 ↔
        (fun i => (v i : ZMod q)) ⬝ᵥ (fun i => (c i : ZMod q)) = 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero]
    have hcast : ((∑ i, v i * c i : ℤ) : ZMod q) =
        (fun i => (v i : ZMod q)) ⬝ᵥ (fun i => (c i : ZMod q)) :=
      (Int.castRingHom (ZMod q)).map_dotProduct v c
    rw [hcast]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (htest c).mp hc⟩
  · rintro ⟨w, hw⟩
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice (fun i => ZMod.intCast_surjective (w i))
    refine ⟨c, (htest c).mpr ?_⟩
    have hcw : (fun i => (c i : ZMod q)) = w := funext hc
    rw [hcw, hw]

/-- The same compressed row that tests columns is primitive. This only needs
the representation and an integer witness for the original row. -/
theorem primitive_compressed {g : ι → ZMod q}
    (hrep : (fun i => (v i : ZMod q)) = g ᵥ* (Z.map (Int.castRingHom (ZMod q)))ᵀ)
    (hv : ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) :
    ∃ w : ι → ZMod q, g ⬝ᵥ w = 1 := by
  obtain ⟨c, hc⟩ := hv
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
    sub_eq_zero, intCast_pairing hrep] at hc
  exact ⟨_, hc⟩

variable {Y R : Type*} [Fintype Y] [AddCommMonoid R]

/-- Compression preserves the exact weighted mass of the zero test. -/
theorem modularAtom_eq {g : ι → ZMod q}
    (hrep : (fun i => (v i : ZMod q)) = g ᵥ* (Z.map (Int.castRingHom (ZMod q)))ᵀ)
    (μ : Y → R) (x : Y → Fin m → ℤ) :
    (∑ y, if (q : ℤ) ∣ (∑ i, v i * x y i) then μ y else 0) =
      ∑ y, if g ⬝ᵥ (fun i => ((Zᵀ *ᵥ x y) i : ZMod q)) = 0 then μ y else 0 := by
  apply Finset.sum_congr rfl
  intro y _
  simp only [dvd_pairing_iff hrep]

/-- At the complementary modulus, the original zero atom is the weighted
probability of the projected column test against the first CRT coordinates. -/
theorem modularAtom_eq_fst (hd : d.Coprime t) {g : ι → ZMod (d * t)}
    (hrep : (fun i => (v i : ZMod (d * t))) =
      g ᵥ* (Z.map (Int.castRingHom (ZMod (d * t))))ᵀ)
    (μ : Y → R) (x : Y → Fin m → ℤ) :
    (∑ y, if (d : ℤ) ∣ (∑ i, v i * x y i) then μ y else 0) =
      ∑ y, if (fun i => (ZMod.chineseRemainder hd (g i)).1) ⬝ᵥ
        (fun i => ((Zᵀ *ᵥ x y) i : ZMod d)) = 0 then μ y else 0 := by
  let f := (RingHom.fst (ZMod d) (ZMod t)).comp (ZMod.chineseRemainder hd).toRingHom
  exact modularAtom_eq (map_representation hrep f) μ x

#print axioms intCast_pairing
#print axioms dvd_pairing_iff
#print axioms map_representation
#print axioms dvd_pairing_iff_fst
#print axioms dvd_pairing_iff_snd
#print axioms annihilates_iff
#print axioms primitive_iff
#print axioms primitive_compressed
#print axioms modularAtom_eq
#print axioms modularAtom_eq_fst

end FiniteMath.Review.ExpansionIndex.Transport
